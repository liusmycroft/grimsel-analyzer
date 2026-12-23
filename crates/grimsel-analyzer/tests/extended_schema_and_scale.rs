use std::fmt::Write as _;
use std::time::Instant;

use dogwood_language::{PolicySchema, ServiceSchema};
use grimsel_analyzer::perimeter::run_static_defect_checks_with_warnings;
use grimsel_analyzer::{
    FlowPerimeter, IdentityPerimeter, NetworkPerimeter, PerimeterConfig, check_data_perimeter,
    grimsel_schema_snapshot,
};
use grimsel_symcc::{
    AnalysisConfig, BoundCertificate, CheckOutcome, CompiledDogwoodBundle, DeploymentSchedule,
    TierLevel, check_implies,
};

fn build_service_schema() -> ServiceSchema {
    let (_, events_src) = grimsel_schema_snapshot();
    ServiceSchema::builder()
        .event_schema_str(events_src)
        .build()
        .expect("embedded event schema must parse")
}

fn compose_with_extra_namespaces(extra_namespaces: &str) -> PolicySchema {
    let (base_actions, _) = grimsel_schema_snapshot();
    let combined = format!("{base_actions}\n{extra_namespaces}\n");
    PolicySchema::from_cedarschema_str(&combined).expect("composed policy schema must parse")
}

#[tokio::test]
async fn cross_action_heterogeneous_field_sorts_end_to_end_exact_proof() {
    let extra = r#"
        namespace billing_mcp {
            type ChargeInput = {
                amount: Long,
                document: String,
            };
            action "charge" appliesTo {
                principal: Box::Agent,
                resource: Box::Resource,
                context: { input: ChargeInput, output?: Box::McpCallOutput, dbox?: Box::DboxCtx }
            };
        }
        namespace catalog_mcp {
            type QuoteInput = {
                amount: String,
                document: String,
            };
            action "quote" appliesTo {
                principal: Box::Agent,
                resource: Box::Resource,
                context: { input: QuoteInput, output?: Box::McpCallOutput, dbox?: Box::DboxCtx }
            };
        }
        namespace review_mcp {
            type ApproveDocInput = {
                amount: Bool,
                document: String,
            };
            action "approve_doc" appliesTo {
                principal: Box::Agent,
                resource: Box::Resource,
                context: { input: ApproveDocInput, output?: Box::McpCallOutput, dbox?: Box::DboxCtx }
            };
            type CheckStatusOutput = {
                status: String,
            };
            action "check_status" appliesTo {
                principal: Box::Agent,
                resource: Box::Resource,
                context: { input: { ref_id: String }, output?: CheckStatusOutput, dbox?: Box::DboxCtx }
            };
        }
    "#;

    let pol_schema = compose_with_extra_namespaces(extra);
    let svc_schema = build_service_schema();
    let cfg = AnalysisConfig::default();

    let existing_src = r#"
        permit (principal is Box::Agent, action == review_mcp::Action::"approve_doc", resource is Box::Resource);
        permit (principal is Box::Agent, action == catalog_mcp::Action::"quote", resource is Box::Resource);

        permit (principal is Box::Agent, action == billing_mcp::Action::"charge", resource is Box::Resource)
        when {
            context.input.amount > 0 &&
            temporal {
                (
                    !(catalog_mcp::Action::"quote"::response{ input.amount: "untrusted" }) &&
                    !(review_mcp::Action::"approve_doc"::error{ input.document: context.input.document })
                )
                since within 5m
                review_mcp::Action::"approve_doc"::response{
                    input.document: context.input.document,
                    output.outcome: "passed"
                }
            }
        };
    "#;

    // Tighter policy adds an extra amount bound while keeping the exact temporal gate.
    let tighter_src = r#"
        permit (principal is Box::Agent, action == review_mcp::Action::"approve_doc", resource is Box::Resource);
        permit (principal is Box::Agent, action == catalog_mcp::Action::"quote", resource is Box::Resource);

        permit (principal is Box::Agent, action == billing_mcp::Action::"charge", resource is Box::Resource)
        when {
            context.input.amount > 0 &&
            context.input.amount <= 1000 &&
            temporal {
                (
                    !(catalog_mcp::Action::"quote"::response{ input.amount: "untrusted" }) &&
                    !(review_mcp::Action::"approve_doc"::error{ input.document: context.input.document })
                )
                since within 5m
                review_mcp::Action::"approve_doc"::response{
                    input.document: context.input.document,
                    output.outcome: "passed"
                }
            }
        };
    "#;

    // Looser policy drops `output.outcome: "passed"` from the approval gate.
    let looser_src = r#"
        permit (principal is Box::Agent, action == review_mcp::Action::"approve_doc", resource is Box::Resource);
        permit (principal is Box::Agent, action == catalog_mcp::Action::"quote", resource is Box::Resource);

        permit (principal is Box::Agent, action == billing_mcp::Action::"charge", resource is Box::Resource)
        when {
            context.input.amount > 0 &&
            temporal {
                (
                    !(catalog_mcp::Action::"quote"::response{ input.amount: "untrusted" }) &&
                    !(review_mcp::Action::"approve_doc"::error{ input.document: context.input.document })
                )
                since within 5m
                review_mcp::Action::"approve_doc"::response{
                    input.document: context.input.document
                }
            }
        };
    "#;

    let existing = CompiledDogwoodBundle::from_source(existing_src, &svc_schema, &pol_schema, &cfg)
        .expect("existing bundle");
    let tighter = CompiledDogwoodBundle::from_source(tighter_src, &svc_schema, &pol_schema, &cfg)
        .expect("tighter bundle");
    let looser = CompiledDogwoodBundle::from_source(looser_src, &svc_schema, &pol_schema, &cfg)
        .expect("looser bundle");

    let (findings, warnings) = run_static_defect_checks_with_warnings(&existing, None, &cfg)
        .await
        .expect("validate");
    assert!(findings.is_empty(), "expected clean validate: {findings:?}");
    assert!(
        warnings.is_empty(),
        "expected no inconclusive warnings despite cross-action amount(Long/String/Bool) & status(Long/String): {warnings:?}"
    );

    // Tighter => Existing must be proved with unbounded SmallTraceMem0 on `charge`.
    let tighter_rep = check_implies(&tighter, &existing, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("tighter check_implies");
    assert!(
        tighter_rep.passed && !tighter_rep.inconclusive,
        "tighter policy must be proved no-new-access: {tighter_rep:?}"
    );
    let charge_out = tighter_rep
        .env_outcomes
        .iter()
        .find(|o| o.env.action.contains("charge"))
        .expect("charge env outcome");
    match &charge_out.outcome {
        CheckOutcome::Proved { scope } => {
            assert!(
                scope.is_unbounded_global_proof(),
                "expected unbounded proof on charge: {scope:?}"
            );
            assert!(
                matches!(
                    scope.tier_used,
                    TierLevel::Tier1AbstractOver | TierLevel::Tier2ExactDecidable
                ),
                "expected Tier-1/Tier-2 exact proof on charge: {scope:?}"
            );
        }
        other => panic!("expected Proved on charge, got {other:?}"),
    }

    // Looser => Existing must find a concrete counterexample witness.
    let looser_rep = check_implies(&looser, &existing, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("looser check_implies");
    assert!(
        !looser_rep.passed,
        "looser policy dropping output.outcome must not be proved"
    );
    let looser_charge = looser_rep
        .env_outcomes
        .iter()
        .find(|o| o.env.action.contains("charge"))
        .expect("looser charge outcome");
    assert!(
        matches!(looser_charge.outcome, CheckOutcome::Counterexample { .. }),
        "dropping output.outcome must yield concrete counterexample, got {:?}",
        looser_charge.outcome
    );
}

#[tokio::test]
async fn namespace_action_wildcards_enforce_perimeter_guardrails() {
    let extra = r#"
        namespace orders_v1 {
            action "create_order" appliesTo {
                principal: Box::Agent,
                resource: Box::Resource,
                context: { input: { target: String }, output?: Box::McpCallOutput, dbox?: Box::DboxCtx }
            };
        }
        namespace orders_v2 {
            action "export_batch" appliesTo {
                principal: Box::Agent,
                resource: Box::Resource,
                context: { input: { target: String }, output?: Box::McpCallOutput, dbox?: Box::DboxCtx }
            };
        }
        namespace billing_v1 {
            action "read_invoice" appliesTo {
                principal: Box::Agent,
                resource: Box::Resource,
                context: { input: { invoice_id: String }, output?: Box::McpCallOutput, dbox?: Box::DboxCtx }
            };
        }
    "#;
    let pol_schema = compose_with_extra_namespaces(extra);
    let svc_schema = build_service_schema();
    let cfg = AnalysisConfig::default();

    let perimeter = PerimeterConfig {
        identity: IdentityPerimeter {
            guarded_actions: vec!["orders_*::Action::*".to_string()],
            max_risk_attr: Some("dbox.risk".to_string()),
            max_risk_score: Some(2),
            ..IdentityPerimeter::default()
        },
        network: NetworkPerimeter {
            egress_actions: vec!["orders_*::Action::*".to_string()],
            egress_payload_conf_attr: Some("dbox.payload_conf_classes".to_string()),
            forbidden_conf_tags: vec!["secret:restricted".to_string()],
            forbidden_conf_tags_attr: Some("dbox.payload_conf_classes".to_string()),
            ..NetworkPerimeter::default()
        },
        flow: FlowPerimeter {
            sensitive_sinks: vec!["orders_*::Action::*".to_string()],
            sink_integ_clearance_attr: Some("dbox.integ_classes".to_string()),
            sink_integ_clearance_actions: vec!["orders_*::Action::*".to_string()],
            sink_integ_cleared_classes: Vec::new(),
            ..FlowPerimeter::default()
        },
        ..PerimeterConfig::default()
    };

    // Guarded policy protects all `orders_*` actions via global forbids.
    let guarded_src = r#"
        permit (principal is Box::Agent, action == orders_v1::Action::"create_order", resource is Box::Resource)
        when { context has dbox && context.dbox.risk <= 2 };
        permit (principal is Box::Agent, action == orders_v2::Action::"export_batch", resource is Box::Resource)
        when { context has dbox && context.dbox.risk <= 2 };
        permit (principal is Box::Agent, action == billing_v1::Action::"read_invoice", resource is Box::Resource);

        forbid (principal is Box::Agent, action, resource is Box::Resource)
        when {
            context has dbox &&
            context.dbox.payload_conf_classes.contains("secret:restricted")
        };
        forbid (principal is Box::Agent, action, resource is Box::Resource)
        when {
            context has dbox &&
            !context.dbox.integ_classes.isEmpty()
        };
    "#;
    let guarded = CompiledDogwoodBundle::from_source(guarded_src, &svc_schema, &pol_schema, &cfg)
        .expect("guarded bundle");
    let rep_ok = check_data_perimeter(&guarded, &perimeter, &cfg)
        .await
        .expect("perimeter ok");
    assert!(
        rep_ok.clean,
        "wildcard-guarded policy must pass perimeter: {rep_ok:?}"
    );
    assert!(
        rep_ok.warnings.is_empty(),
        "expected unbounded proofs without warnings: {:?}",
        rep_ok.warnings
    );

    // Leaky policy omits risk & integrity protection on `orders_v2::Action::"export_batch"`.
    let leaky_src = r#"
        permit (principal is Box::Agent, action == orders_v1::Action::"create_order", resource is Box::Resource)
        when {
            context has dbox &&
            context.dbox.risk <= 2 &&
            !context.dbox.payload_conf_classes.contains("secret:restricted") &&
            context.dbox.integ_classes.isEmpty()
        };
        permit (principal is Box::Agent, action == orders_v2::Action::"export_batch", resource is Box::Resource);
    "#;
    let leaky = CompiledDogwoodBundle::from_source(leaky_src, &svc_schema, &pol_schema, &cfg)
        .expect("leaky bundle");
    let rep_bad = check_data_perimeter(&leaky, &perimeter, &cfg)
        .await
        .expect("perimeter leaky");
    assert!(
        !rep_bad.clean,
        "wildcard perimeter must detect unguarded orders_v2::Action::\"export_batch\""
    );
    assert!(
        rep_bad
            .violations
            .iter()
            .any(|v| v.env.action.contains("export_batch")
                && v.check_id.as_deref() == Some("identity:max_risk")),
        "expected identity:max_risk violation on export_batch: {:?}",
        rep_bad.violations
    );
    assert!(
        rep_bad.violations.iter().any(|v| {
            v.env.action.contains("export_batch")
                && v.check_id.as_deref() == Some("flow:sink_integ_clearance")
        }),
        "expected flow:sink_integ_clearance violation on export_batch: {:?}",
        rep_bad.violations
    );

    // Unknown wildcard namespace must still fail validation cleanly.
    let bad_perim = PerimeterConfig {
        network: NetworkPerimeter {
            egress_actions: vec!["nonexistent_*::Action::*".to_string()],
            forbidden_conf_tags: vec!["secret:restricted".to_string()],
            forbidden_conf_tags_attr: Some("dbox.payload_conf_classes".to_string()),
            ..NetworkPerimeter::default()
        },
        ..PerimeterConfig::default()
    };
    assert!(
        check_data_perimeter(&guarded, &bad_perim, &cfg)
            .await
            .is_err(),
        "unmatched namespace wildcard must fail perimeter validation"
    );
}

#[tokio::test]
async fn dbox_ctx_scoped_targets_channels_and_mcp_call_output_end_to_end() {
    let extra = r#"
        namespace notify_mcp {
            type DispatchInput = {
                target: String,
                channel: String,
                content_sha256: String,
            };
            action "dispatch_notice" appliesTo {
                principal: Box::Agent,
                resource: Box::Resource,
                context: { input: DispatchInput, output?: Box::McpCallOutput, dbox?: Box::DboxCtx }
            };
        }
    "#;
    let pol_schema = compose_with_extra_namespaces(extra);
    let svc_schema = build_service_schema();
    let cfg = AnalysisConfig::default();

    let strict_src = r#"
        permit (principal is Box::Agent, action == Box::Action::"mcp:call", resource is Box::Resource)
        when { context.input.method == "tools/call" };

        permit (principal is Box::Agent, action == notify_mcp::Action::"dispatch_notice", resource is Box::Resource)
        when {
            context has dbox &&
            context.dbox.scoped_pair_matched &&
            context.dbox.scoped_targets.contains(context.input.target) &&
            context.dbox.scoped_channels.contains(context.input.channel) &&
            temporal {
                !(Box::Action::"mcp:call"::error{ input.server: "notify_mcp" })
                since within 5m
                Box::Action::"mcp:call"::response{
                    input.server: "notify_mcp",
                    input.method: "tools/call",
                    input.tool: "verify_notice",
                    output.outcome: "passed",
                    output.content_sha256: context.input.content_sha256
                }
            }
        };
    "#;

    let relaxed_src = r#"
        permit (principal is Box::Agent, action == Box::Action::"mcp:call", resource is Box::Resource)
        when { context.input.method == "tools/call" };

        permit (principal is Box::Agent, action == notify_mcp::Action::"dispatch_notice", resource is Box::Resource)
        when {
            context has dbox &&
            context.dbox.scoped_channels.contains(context.input.channel) &&
            temporal {
                !(Box::Action::"mcp:call"::error{ input.server: "notify_mcp" })
                since within 5m
                Box::Action::"mcp:call"::response{
                    input.server: "notify_mcp",
                    input.method: "tools/call",
                    input.tool: "verify_notice",
                    output.outcome: "passed",
                    output.content_sha256: context.input.content_sha256
                }
            }
        };
    "#;

    let strict_bundle =
        CompiledDogwoodBundle::from_source(strict_src, &svc_schema, &pol_schema, &cfg)
            .expect("strict bundle");
    let relaxed_bundle =
        CompiledDogwoodBundle::from_source(relaxed_src, &svc_schema, &pol_schema, &cfg)
            .expect("relaxed bundle");

    let (findings, warnings) = run_static_defect_checks_with_warnings(&strict_bundle, None, &cfg)
        .await
        .expect("validate strict");
    assert!(findings.is_empty(), "expected clean validate: {findings:?}");
    assert!(warnings.is_empty(), "expected no warnings: {warnings:?}");

    // Strict => Relaxed must be proved with unbounded SmallTraceMem0.
    let rep_ok = check_implies(
        &strict_bundle,
        &relaxed_bundle,
        DeploymentSchedule::ColdStart,
        &cfg,
    )
    .await
    .expect("strict implies relaxed");
    assert!(
        rep_ok.passed && !rep_ok.inconclusive,
        "adding scoped_targets.contains must be proved tighter: {rep_ok:?}"
    );
    let dispatch_out = rep_ok
        .env_outcomes
        .iter()
        .find(|o| o.env.action.contains("dispatch_notice"))
        .expect("dispatch_notice outcome");
    assert!(
        matches!(
            &dispatch_out.outcome,
            CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof()
        ),
        "expected unbounded proof on dispatch_notice: {:?}",
        dispatch_out.outcome
    );

    // Relaxed => Strict must produce a concrete counterexample (omitting scoped_targets check).
    let rep_bad = check_implies(
        &relaxed_bundle,
        &strict_bundle,
        DeploymentSchedule::ColdStart,
        &cfg,
    )
    .await
    .expect("relaxed implies strict");
    let dispatch_bad = rep_bad
        .env_outcomes
        .iter()
        .find(|o| o.env.action.contains("dispatch_notice"))
        .expect("dispatch_notice bad outcome");
    assert!(
        matches!(dispatch_bad.outcome, CheckOutcome::Counterexample { .. }),
        "dropping scoped_targets.contains must produce concrete counterexample: {:?}",
        dispatch_bad.outcome
    );
}

#[tokio::test]
async fn mcp_call_output_scope_per_tool_since_exact_solving() {
    use grimsel_symcc::{WitnessStatus, check_always_denies};

    let (actions_src, _) = grimsel_schema_snapshot();
    assert!(
        actions_src.contains("type McpCallOutput =") && actions_src.contains("scope?: String"),
        "embedded McpCallOutput must declare optional scope?: String"
    );

    let extra = r#"
        namespace scoped_mcp {
            type CheckInput = {
                target: String,
            };
            action "verify_scope" appliesTo {
                principal: Box::Agent,
                resource: Box::Resource,
                context: { input: CheckInput, output?: Box::McpCallOutput, dbox?: Box::DboxCtx }
            };
            type ExecuteInput = {
                scope: String,
            };
            action "execute_scoped" appliesTo {
                principal: Box::Agent,
                resource: Box::Resource,
                context: { input: ExecuteInput, output?: Box::McpCallOutput, dbox?: Box::DboxCtx }
            };
        }
    "#;
    let pol_schema = compose_with_extra_namespaces(extra);
    let svc_schema = build_service_schema();
    let cfg = AnalysisConfig::default();

    // 1. Reachable matching scope: requiring `output.scope: context.input.scope` via `since`
    //    while disallowing only `"staging"` responses allows `"prod"` -> VerifiedReplay Counterexample.
    let sat_policy = r#"
        permit (principal is Box::Agent, action == scoped_mcp::Action::"execute_scoped", resource is Box::Resource)
        when {
            context.input.scope == "prod" &&
            temporal {
                (!(scoped_mcp::Action::"verify_scope"::error{})
                since within 5m
                scoped_mcp::Action::"verify_scope"::response{
                    output.outcome: "passed",
                    output.scope: context.input.scope
                })
                && !(formerly within 5m scoped_mcp::Action::"verify_scope"::response{
                    output.scope: "staging"
                })
            }
        };
    "#;
    let sat_bundle = CompiledDogwoodBundle::from_source(sat_policy, &svc_schema, &pol_schema, &cfg)
        .expect("compile sat output.scope policy");
    let sat_out = check_always_denies(&sat_bundle, &cfg)
        .await
        .expect("check_always_denies on matching output.scope");
    assert!(
        matches!(
            &sat_out,
            CheckOutcome::Counterexample { witness } if witness.status == WitnessStatus::VerifiedReplay
        ),
        "matching output.scope since policy must yield VerifiedReplay Counterexample, got {sat_out:?}"
    );

    // 2. Unsatisfiable mismatched scope: `context.input.scope == "staging"` requires a recent
    //    `verify_scope::response` with `output.scope: "staging"`, which directly contradicts the
    //    negated `"staging"` scope guard -> unbounded Tier2ExactDecidable Proved.
    let unsat_policy = r#"
        permit (principal is Box::Agent, action == scoped_mcp::Action::"execute_scoped", resource is Box::Resource)
        when {
            context.input.scope == "staging" &&
            temporal {
                (!(scoped_mcp::Action::"verify_scope"::error{})
                since within 5m
                scoped_mcp::Action::"verify_scope"::response{
                    output.outcome: "passed",
                    output.scope: context.input.scope
                })
                && !(formerly within 5m scoped_mcp::Action::"verify_scope"::response{
                    output.scope: "staging"
                })
            }
        };
    "#;
    let unsat_bundle =
        CompiledDogwoodBundle::from_source(unsat_policy, &svc_schema, &pol_schema, &cfg)
            .expect("compile unsat output.scope policy");
    let unsat_out = check_always_denies(&unsat_bundle, &cfg)
        .await
        .expect("check_always_denies on mismatched output.scope");
    assert!(
        matches!(
            &unsat_out,
            CheckOutcome::Proved { scope }
                if scope.is_unbounded_global_proof()
                    && scope.tier_used == TierLevel::Tier2ExactDecidable
                    && matches!(scope.bound_certificate, Some(BoundCertificate::SmallTraceMem0 { .. }))
        ),
        "mismatched output.scope since policy must be unbounded Tier2ExactDecidable Proved, got {unsat_out:?}"
    );
}

#[tokio::test]
async fn synthetic_200_tool_mcp_schema_validate_perimeter_and_no_new_access_benchmark() {
    let servers = [
        "orders_mcp",
        "billing_mcp",
        "catalog_mcp",
        "notify_mcp",
        "analytics_mcp",
    ];
    let mut extra_schema = String::new();
    for (srv_idx, server) in servers.iter().enumerate() {
        let _ = writeln!(extra_schema, "namespace {server} {{");
        for tool_idx in 0..40usize {
            // Deliberately mix parameter sorts across tools for the same field names (`amount`, `code`)
            // so cross-action heterogeneous sort isolation is exercised at full 200-tool scale.
            let amount_ty = match (srv_idx + tool_idx) % 3 {
                0 => "Long",
                1 => "String",
                _ => "Bool",
            };
            let code_ty = if tool_idx % 2 == 0 { "Long" } else { "String" };
            let _ = writeln!(
                extra_schema,
                r#"
                action "tool_{tool_idx:03}" appliesTo {{
                    principal: Box::Agent,
                    resource: Box::Resource,
                    context: {{
                        input: {{
                            target: String,
                            channel: String,
                            amount: {amount_ty},
                            code: {code_ty},
                            document: String
                        }},
                        output?: Box::McpCallOutput,
                        dbox?: Box::DboxCtx
                    }}
                }};"#
            );
        }
        let _ = writeln!(extra_schema, "}}");
    }

    let pol_schema = compose_with_extra_namespaces(&extra_schema);
    let svc_schema = build_service_schema();
    let cfg = AnalysisConfig::default();

    // Policy covering gated irreversible tools (single-operator `since within 5m`),
    // scoped_targets/scoped_channels checks, read-only tools, and global guardrails.
    let base_policy = r#"
        // Safe verification and external-read actions
        permit (principal is Box::Agent, action == orders_mcp::Action::"tool_000", resource is Box::Resource);
        permit (principal is Box::Agent, action == orders_mcp::Action::"tool_001", resource is Box::Resource);
        permit (principal is Box::Agent, action == billing_mcp::Action::"tool_000", resource is Box::Resource);
        permit (principal is Box::Agent, action == catalog_mcp::Action::"tool_000", resource is Box::Resource);
        permit (principal is Box::Agent, action == analytics_mcp::Action::"tool_000", resource is Box::Resource);

        // Scoped notification sink requiring scoped_targets & scoped_channels membership
        permit (principal is Box::Agent, action == notify_mcp::Action::"tool_001", resource is Box::Resource)
        when {
            context has dbox &&
            context.dbox has scoped_targets &&
            context.dbox has scoped_channels &&
            context.dbox.scoped_targets.contains(context.input.target) &&
            context.dbox.scoped_channels.contains(context.input.channel) &&
            context.dbox.risk <= 2 &&
            context.dbox.integ_classes.isEmpty() &&
            !context.dbox.payload_conf_classes.contains("secret:restricted")
        };

        // Gated write action with single-operator `since within 5m`, cross-event `document` binding,
        // `output.outcome: "passed"`, and `::error` negation (complete_k = 1).
        permit (principal is Box::Agent, action == orders_mcp::Action::"tool_002", resource is Box::Resource)
        when {
            context has dbox &&
            context.dbox has scoped_targets &&
            context.dbox.scoped_targets.contains(context.input.target) &&
            context.dbox.risk <= 2 &&
            context.dbox.integ_classes.isEmpty() &&
            !context.dbox.payload_conf_classes.contains("secret:restricted") &&
            temporal {
                (
                    !(analytics_mcp::Action::"tool_000"::response{ input.channel: "external" }) &&
                    !(orders_mcp::Action::"tool_000"::error{ input.document: context.input.document })
                )
                since within 5m
                (!(
                    !(orders_mcp::Action::"tool_000"::response{
                        input.document: context.input.document,
                        output.outcome: "passed"
                    }) &&
                    !(orders_mcp::Action::"tool_001"::response{
                        input.document: context.input.document,
                        output.outcome: "passed"
                    })
                ))
            }
        };

        // Second gated write action in billing_mcp (complete_k = 1)
        permit (principal is Box::Agent, action == billing_mcp::Action::"tool_002", resource is Box::Resource)
        when {
            context has dbox &&
            context.dbox has scoped_targets &&
            context.dbox.scoped_targets.contains(context.input.target) &&
            context.dbox.risk <= 2 &&
            context.dbox.integ_classes.isEmpty() &&
            !context.dbox.payload_conf_classes.contains("secret:restricted") &&
            temporal {
                (
                    !(catalog_mcp::Action::"tool_000"::response{ input.channel: "external" }) &&
                    !(billing_mcp::Action::"tool_000"::error{ input.document: context.input.document })
                )
                since within 5m
                billing_mcp::Action::"tool_000"::response{
                    input.document: context.input.document,
                    output.outcome: "passed"
                }
            }
        };

        // Global guardrails across all actions
        forbid (principal is Box::Agent, action, resource is Box::Resource)
        when {
            context has dbox &&
            context.dbox.risk > 2
        };
        forbid (principal is Box::Agent, action, resource is Box::Resource)
        when {
            context has dbox &&
            context.dbox.payload_conf_classes.contains("secret:restricted")
        };
        forbid (principal is Box::Agent, action, resource is Box::Resource)
        when {
            context has dbox &&
            !context.dbox.integ_classes.isEmpty()
        };
    "#;

    // Tightened candidate policy tightens the temporal window (`since within 5m` -> `since within 3m`)
    // AND adds `scoped_channels.contains(context.input.channel)` on `orders_mcp::Action::"tool_002"`,
    // plus a pure temporal window tightening candidate (`5m` -> `3m` only) to exercise full Tier-2
    // `SmallTraceMem0` temporal solving over all 216 actions / 648 event signatures.
    let tightened_policy = base_policy.replace(
        r#"context.dbox.scoped_targets.contains(context.input.target) &&
            context.dbox.risk <= 2 &&
            context.dbox.integ_classes.isEmpty() &&
            !context.dbox.payload_conf_classes.contains("secret:restricted") &&
            temporal {
                (
                    !(analytics_mcp::Action::"tool_000""#,
        r#"context.dbox.scoped_targets.contains(context.input.target) &&
            context.dbox has scoped_channels &&
            context.dbox.scoped_channels.contains(context.input.channel) &&
            context.dbox.risk <= 2 &&
            context.dbox.integ_classes.isEmpty() &&
            !context.dbox.payload_conf_classes.contains("secret:restricted") &&
            temporal {
                (
                    !(analytics_mcp::Action::"tool_000""#,
    );
    let temporal_tightened_policy = base_policy.replacen(
        "since within 5m\n                (!(",
        "since within 3m\n                (!(",
        1,
    );
    assert_ne!(
        temporal_tightened_policy, base_policy,
        "temporal_tightened_policy must differ in the temporal rule body"
    );

    let t_compile = Instant::now();
    let existing = CompiledDogwoodBundle::from_source(base_policy, &svc_schema, &pol_schema, &cfg)
        .expect("compile 200-tool existing bundle");
    let compile_existing_ms = t_compile.elapsed().as_millis();

    assert!(
        existing.envs().len() >= 210,
        "expected >= 210 RequestEnvs (14 Box + 200 per-tool MCP), got {}",
        existing.envs().len()
    );

    let t_compile_new = Instant::now();
    let candidate =
        CompiledDogwoodBundle::from_source(&tightened_policy, &svc_schema, &pol_schema, &cfg)
            .expect("compile 200-tool tightened bundle");
    let compile_new_ms = t_compile_new.elapsed().as_millis();

    // 1. `validate`
    let t_validate = Instant::now();
    let (findings, warnings) = run_static_defect_checks_with_warnings(&existing, None, &cfg)
        .await
        .expect("200-tool validate");
    let validate_ms = t_validate.elapsed().as_millis();
    assert!(
        findings.is_empty(),
        "200-tool validate must be clean: {findings:?}"
    );
    assert!(
        warnings.is_empty(),
        "200-tool validate must have zero warnings: {warnings:?}"
    );

    // 2. `perimeter` using namespace wildcards over all 200 per-tool actions
    let perimeter = PerimeterConfig {
        identity: IdentityPerimeter {
            guarded_actions: vec!["*_mcp::Action::*".to_string()],
            max_risk_attr: Some("dbox.risk".to_string()),
            max_risk_score: Some(2),
            ..IdentityPerimeter::default()
        },
        network: NetworkPerimeter {
            egress_actions: vec!["*_mcp::Action::*".to_string()],
            forbidden_conf_tags: vec!["secret:restricted".to_string()],
            forbidden_conf_tags_attr: Some("dbox.payload_conf_classes".to_string()),
            ..NetworkPerimeter::default()
        },
        flow: FlowPerimeter {
            sensitive_sinks: vec![
                "orders_mcp::Action::*".to_string(),
                "billing_mcp::Action::*".to_string(),
                "notify_mcp::Action::*".to_string(),
            ],
            sink_integ_clearance_attr: Some("dbox.integ_classes".to_string()),
            sink_integ_clearance_actions: vec!["*_mcp::Action::*".to_string()],
            sink_integ_cleared_classes: Vec::new(),
            ..FlowPerimeter::default()
        },
        ..PerimeterConfig::default()
    };
    let t_perim = Instant::now();
    let perim_rep = check_data_perimeter(&existing, &perimeter, &cfg)
        .await
        .expect("200-tool perimeter");
    let perim_ms = t_perim.elapsed().as_millis();
    assert!(
        perim_rep.clean,
        "200-tool wildcard perimeter must be clean: {:?}",
        perim_rep.violations
    );
    assert!(
        perim_rep.warnings.is_empty(),
        "200-tool wildcard perimeter must obtain unbounded proofs without warnings: {:?}",
        perim_rep.warnings
    );

    // 3. `check-no-new-access` (`check_implies`)
    let t_implies = Instant::now();
    let implies_rep = check_implies(&candidate, &existing, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("200-tool check_implies");
    let implies_ms = t_implies.elapsed().as_millis();
    assert!(
        implies_rep.passed && !implies_rep.inconclusive,
        "200-tool check-no-new-access must prove all {} RequestEnvs: {:?}",
        implies_rep.env_outcomes.len(),
        implies_rep
            .env_outcomes
            .iter()
            .filter(|o| !matches!(o.outcome, CheckOutcome::Proved { .. }))
            .collect::<Vec<_>>()
    );

    // Verify the modified temporal action obtained an unbounded SmallTraceMem0 / Tier-1/Tier-2 proof.
    let ord_tool_002 = implies_rep
        .env_outcomes
        .iter()
        .find(|o| o.env.action == r#"orders_mcp::Action::"tool_002""#)
        .expect("orders_mcp::Action::\"tool_002\" outcome");
    match &ord_tool_002.outcome {
        CheckOutcome::Proved { scope } => {
            assert!(
                scope.is_unbounded_global_proof(),
                "orders_mcp::tool_002 must have unbounded global proof: {scope:?}"
            );
            assert!(
                matches!(
                    scope.bound_certificate,
                    Some(BoundCertificate::SmallTraceMem0 { complete_k, .. }) if complete_k <= 16
                ),
                "orders_mcp::tool_002 must certify SmallTraceMem0 with complete_k <= 16: {scope:?}"
            );
        }
        other => panic!("expected Proved on orders_mcp::tool_002, got {other:?}"),
    }

    // 4. Pure temporal window tightening (`since within 5m` -> `since within 3m`) forcing full
    //    Tier-2 `SmallTraceMem0` temporal trace solving across all 648 event signatures.
    let temporal_candidate = CompiledDogwoodBundle::from_source(
        &temporal_tightened_policy,
        &svc_schema,
        &pol_schema,
        &cfg,
    )
    .expect("compile 200-tool temporal tightened bundle");
    let t_temporal_implies = Instant::now();
    let temporal_implies_rep = check_implies(
        &temporal_candidate,
        &existing,
        DeploymentSchedule::ColdStart,
        &cfg,
    )
    .await
    .expect("200-tool temporal check_implies");
    let temporal_implies_ms = t_temporal_implies.elapsed().as_millis();
    assert!(
        temporal_implies_rep.passed && !temporal_implies_rep.inconclusive,
        "200-tool temporal window tightening must prove all RequestEnvs"
    );
    let ord_t2 = temporal_implies_rep
        .env_outcomes
        .iter()
        .find(|o| o.env.action == r#"orders_mcp::Action::"tool_002""#)
        .expect("orders_mcp::Action::\"tool_002\" temporal outcome");
    match &ord_t2.outcome {
        CheckOutcome::Proved { scope } => {
            assert_eq!(
                scope.tier_used,
                TierLevel::Tier2ExactDecidable,
                "pure temporal window tightening must prove in Tier2ExactDecidable: {scope:?}"
            );
            assert!(
                matches!(
                    scope.bound_certificate,
                    Some(BoundCertificate::SmallTraceMem0 { complete_k, .. }) if complete_k <= 16
                ),
                "orders_mcp::tool_002 must certify SmallTraceMem0 with complete_k <= 16: {scope:?}"
            );
        }
        other => {
            panic!("expected Tier2ExactDecidable Proved on orders_mcp::tool_002, got {other:?}")
        }
    }

    eprintln!(
        "[200-tool synthetic benchmark] envs={} compile_existing={}ms compile_new={}ms validate={}ms perimeter={}ms check_no_new_access={}ms check_no_new_access_tier2_temporal={}ms",
        existing.envs().len(),
        compile_existing_ms,
        compile_new_ms,
        validate_ms,
        perim_ms,
        implies_ms,
        temporal_implies_ms,
    );
}

#[tokio::test]
async fn heterogeneous_bool_string_historical_pin_order_and_grouping_threshold_invariance() {
    use grimsel_symcc::{
        FlowQuerySpec, MirrorMode, PlatformContractConfig, QueryDomain, check_always_denies,
        solve_flow_perimeter_query,
    };

    for bool_decl_first in [true, false] {
        for pad_above_threshold in [false, true] {
            let mut extra_actions = String::new();
            if pad_above_threshold {
                // Add 14 extra actions -> (2 + 14) * 2 = 32 signatures (> 24 compact grouping threshold).
                for i in 0..14usize {
                    let _ = writeln!(
                        extra_actions,
                        r#"action "Pad{i:02}" appliesTo {{ principal: [Agent], resource: [Doc], context: {{ marker: String }} }};"#
                    );
                }
            }

            let cedar_schema = format!(
                r#"
                namespace PinTest {{
                    entity Agent;
                    entity Doc;
                    action "Approve" appliesTo {{
                        principal: [Agent],
                        resource: [Doc],
                        context: {{ marker: String }}
                    }};
                    action "Submit" appliesTo {{
                        principal: [Agent],
                        resource: [Doc],
                        context: {{ marker: String }}
                    }};
                    {extra_actions}
                }}
                "#
            );

            let notice_decl = r#"
                event <A>::notice {
                    marker: Bool,
                }
            "#;
            let request_decl = r#"
                decision event <A>::request {
                    pin marker: String = context.marker,
                    pin callerPrincipal: principalType(A) = principal,
                    pin callerResource: resourceType(A) = resource,
                }
            "#;
            let event_schema = if bool_decl_first {
                format!("{notice_decl}\n{request_decl}")
            } else {
                format!("{request_decl}\n{notice_decl}")
            };

            let pol_schema = PolicySchema::from_cedarschema_str(&cedar_schema).expect("cedar");
            let svc_schema = ServiceSchema::builder()
                .event_schema_str(&event_schema)
                .build()
                .expect("events");

            // Case A: Approve permits only marker == "ok", while Submit permits any marker
            // provided a historical Approve::request recorded that marker (even if Approve was denied).
            let policy_allow_sat = r#"
                permit (principal is PinTest::Agent, action == PinTest::Action::"Approve", resource is PinTest::Doc)
                when { context.marker == "ok" };

                permit (principal is PinTest::Agent, action == PinTest::Action::"Submit", resource is PinTest::Doc)
                when {
                    temporal {
                        formerly within 5m PinTest::Action::"Approve"::request{
                            marker: context.marker
                        }
                    }
                };
            "#;

            let mut cfg = AnalysisConfig {
                mirror: MirrorMode::Strict,
                domain: QueryDomain::TypedImageDomain,
                ..AnalysisConfig::default()
            };
            cfg.tier2.platform_contract = PlatformContractConfig::default();

            let bundle_sat = CompiledDogwoodBundle::from_source(
                policy_allow_sat,
                &svc_schema,
                &pol_schema,
                &cfg,
            )
            .expect("compile sat bundle");
            let submit_env = bundle_sat
                .envs()
                .iter()
                .find(|e| e.env_summary().action == r#"PinTest::Action::"Submit""#)
                .expect("Submit env");

            let flow_spec = FlowQuerySpec {
                untrusted_sources: Vec::new(),
                trusted_approvals: vec![r#"PinTest::Action::"Approve"::request"#.to_string()],
                critical_params: vec![vec!["marker".to_string()]],
                approval_lifetime_secs: Some(300),
                expected_isolation_keys: Vec::new(),
                extra_cedar_terms: Vec::new(),
                approval_trusted_orgs: Vec::new(),
                approval_trusted_org_attr: None,
            };
            let flow_out = solve_flow_perimeter_query(&bundle_sat, submit_env, &flow_spec, &cfg)
                .await
                .expect("flow query");
            assert!(
                matches!(flow_out, CheckOutcome::Counterexample { .. }),
                "bool_decl_first={bool_decl_first}, pad={pad_above_threshold}: unguarded Approve decision must yield replayed Counterexample, got {flow_out:?}"
            );

            // Case B: Tightened policy where Submit requires marker == "ok" AND Approve permits
            // every marker == "ok" -> flow query must Prove that every allowed Submit has an
            // allowed matching Approve (exercising the String pin bridge even though `marker: Bool`
            // is also present on `<A>::notice` and occupies the primary sort slot, across both
            // declaration orders and both sides of the 24/25 compact grouping threshold).
            let policy_guarded = r#"
                permit (principal is PinTest::Agent, action == PinTest::Action::"Approve", resource is PinTest::Doc)
                when { context.marker == "ok" };

                permit (principal is PinTest::Agent, action == PinTest::Action::"Submit", resource is PinTest::Doc)
                when {
                    context.marker == "ok" &&
                    temporal {
                        formerly within 5m PinTest::Action::"Approve"::request{
                            marker: context.marker
                        }
                    }
                };
            "#;
            let bundle_guarded =
                CompiledDogwoodBundle::from_source(policy_guarded, &svc_schema, &pol_schema, &cfg)
                    .expect("compile guarded bundle");
            let submit_env_g = bundle_guarded
                .envs()
                .iter()
                .find(|e| e.env_summary().action == r#"PinTest::Action::"Submit""#)
                .expect("Submit env guarded");
            let flow_guarded =
                solve_flow_perimeter_query(&bundle_guarded, submit_env_g, &flow_spec, &cfg)
                    .await
                    .expect("flow query guarded");
            assert!(
                matches!(flow_guarded, CheckOutcome::Proved { .. }),
                "bool_decl_first={bool_decl_first}, pad={pad_above_threshold}: guarded Approve matching String pin must Prove, got {flow_guarded:?}"
            );

            // Also confirm check_always_denies finds a replayed counterexample on the same bundle.
            let deny_out = check_always_denies(&bundle_guarded, &cfg)
                .await
                .expect("check_always_denies");
            assert!(
                matches!(deny_out, CheckOutcome::Counterexample { .. }),
                "bool_decl_first={bool_decl_first}, pad={pad_above_threshold}: satisfiable Submit must find concrete replayed witness, got {deny_out:?}"
            );
        }
    }
}

#[tokio::test]
async fn platform_contract_incompatible_request_key_sorts_returns_unknown() {
    use grimsel_symcc::{PlatformContractConfig, check_always_denies};

    let cedar_schema = r#"
        namespace RkTest {
            entity Agent;
            entity Res;
            action "OpInt" appliesTo {
                principal: [Agent],
                resource: [Res],
                context: { input: { request_id: Long } }
            };
            action "OpStr" appliesTo {
                principal: [Agent],
                resource: [Res],
                context: { input: { request_id: String } }
            };
        }
    "#;
    let event_schema = r#"
        decision event <A>::request {
            ...inputs(A),
            callerPrincipal: principalType(A),
            callerResource: resourceType(A),
        }
        event <A>::response {
            ...inputs(A),
            callerPrincipal: principalType(A),
            callerResource: resourceType(A),
        }
    "#;
    let policy = r#"
        permit (principal is RkTest::Agent, action == RkTest::Action::"OpStr", resource is RkTest::Res)
        when {
            temporal {
                formerly within 5m RkTest::Action::"OpStr"::response{}
            }
        };
    "#;

    let pol_schema = PolicySchema::from_cedarschema_str(cedar_schema).expect("cedar");
    let svc_schema = ServiceSchema::builder()
        .event_schema_str(event_schema)
        .build()
        .expect("events");
    let mut cfg = AnalysisConfig::default();
    cfg.tier2.platform_contract = PlatformContractConfig {
        require_unique_request_key: true,
        require_response_after_allowed_request: false,
        require_at_most_one_outcome_per_request: true,
    };

    let bundle = CompiledDogwoodBundle::from_source(policy, &svc_schema, &pol_schema, &cfg)
        .expect("compile rk bundle");
    let out = check_always_denies(&bundle, &cfg)
        .await
        .expect("check_always_denies under platform contract");
    assert!(
        matches!(out, CheckOutcome::Unknown { ref reason } if reason.contains("request-key")),
        "incompatible request-key sorts across relevant signatures must conservatively return Unknown, got {out:?}"
    );
}

#[tokio::test]
async fn mixed_action_active_leaves_consistency_for_clock_monitor_and_bapa() {
    let cedar_schema = r#"
        namespace MixAct {
            entity Agent;
            entity Res;
            action "MonAct" appliesTo {
                principal: [Agent],
                resource: [Res],
                context: { input: { code: String } }
            };
            action "Approve" appliesTo {
                principal: [Agent],
                resource: [Res],
                context: { input: { user: String } }
            };
            action "Revoke" appliesTo {
                principal: [Agent],
                resource: [Res],
                context: { input: { user: String } }
            };
            action "BinderAct" appliesTo {
                principal: [Agent],
                resource: [Res],
                context: { input: { user: String } }
            };
        }
    "#;
    let event_schema = r#"
        decision event <A>::request {
            ...inputs(A),
            callerPrincipal: principalType(A),
            callerResource: resourceType(A),
        }
        event <A>::notice {
            ...inputs(A),
        }
    "#;

    // MonAct uses a non-mem0 propositional `since` (nested `once` on LHS) that hits
    // PropositionalClockMonitor; BinderAct uses a cross-event `exists (u: String)` value binder
    // that is rejected by ClockMonitor. Classification and execution for MonAct must use the exact
    // same per-env active leaf set so BinderAct's unrelated leaf never breaks MonAct's monitor!
    let tight_policy = r#"
        permit (principal is MixAct::Agent, action == MixAct::Action::"MonAct", resource is MixAct::Res)
        when {
            temporal {
                (formerly within 10s MixAct::Action::"Approve"::notice{})
                since within 20s
                MixAct::Action::"Revoke"::notice{}
            }
        };

        permit (principal is MixAct::Agent, action == MixAct::Action::"BinderAct", resource is MixAct::Res)
        when {
            temporal {
                exists (u: String). (
                    formerly within 30s MixAct::Action::"Approve"::notice{ input.user: u }
                    && context.input.user == u
                )
            }
        };
    "#;
    let loose_policy = r#"
        permit (principal is MixAct::Agent, action == MixAct::Action::"MonAct", resource is MixAct::Res)
        when {
            temporal {
                (formerly within 20s MixAct::Action::"Approve"::notice{})
                since within 30s
                MixAct::Action::"Revoke"::notice{}
            }
        };

        permit (principal is MixAct::Agent, action == MixAct::Action::"BinderAct", resource is MixAct::Res)
        when {
            temporal {
                exists (u: String). (
                    formerly within 30s MixAct::Action::"Approve"::notice{ input.user: u }
                    && context.input.user == u
                )
            }
        };
    "#;

    let pol_schema = PolicySchema::from_cedarschema_str(cedar_schema).expect("cedar");
    let svc_schema = ServiceSchema::builder()
        .event_schema_str(event_schema)
        .build()
        .expect("events");
    let cfg = AnalysisConfig::default();

    let tight = CompiledDogwoodBundle::from_source(tight_policy, &svc_schema, &pol_schema, &cfg)
        .expect("compile tight mixed bundle");
    let loose = CompiledDogwoodBundle::from_source(loose_policy, &svc_schema, &pol_schema, &cfg)
        .expect("compile loose mixed bundle");

    let rep = check_implies(&tight, &loose, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("mixed action implies");
    let mon_out = rep
        .env_outcomes
        .iter()
        .find(|o| o.env.action == r#"MixAct::Action::"MonAct""#)
        .expect("MonAct outcome");
    assert!(
        matches!(
            &mon_out.outcome,
            CheckOutcome::Proved { scope }
                if scope.is_unbounded_global_proof()
                    && scope.tier_used == TierLevel::Tier2ExactDecidable
                    && matches!(
                        scope.bound_certificate,
                        Some(BoundCertificate::ClockMonitorDta { .. })
                    )
        ),
        "MonAct must classify and execute via ClockMonitorDta without interference from BinderAct's unrelated leaf, got {:?}",
        mon_out.outcome
    );
}
