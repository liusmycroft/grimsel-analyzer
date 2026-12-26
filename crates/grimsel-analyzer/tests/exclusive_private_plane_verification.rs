//! Integration tests for exclusive private plane formal verification:
//! - Zero-impact disabled mode & canonical digest invariance
//! - S1 / S2 deterministic structural validation (incl. `private_wipeable` 4 hard checks)
//! - Polarity-safe `compile_registry_glob_term` with real `cvc5`
//! - P1 (egress, `ip4`, `to_group`, spoofed `input.channel`, `shell:spawn`, compliant `private_endpoint`)
//! - P2 (multi-wildcard intersection `"oh-sb-admin"`, mandatory vs optional `DboxCtx`, `fs:move`, cross-ws)
//! - P3 (`websocket:connect` shared store bridge)
//! - P4 (dual-block `JoinedProxySolver` cross-action overlap & zero false positives)
//! - Single-pass `evaluate_private_plane_consistency` reuse

use std::collections::BTreeMap;

use cedar_policy_symcc::term::Term;
use cedar_policy_symcc::term_factory;
use cedar_policy_symcc::type_abbrevs::Attr;
use dogwood_language::{PolicySchema, ServiceSchema};
use grimsel_analyzer::perimeter::{
    BundleFieldImpactSummary, BundleRuntimeControls, GlobApproxMode, PerimeterConfig,
    RegistryAgentEntry, RegistryAgentPlane, RegistryConsistencyConfig, RegistryResourceEntry,
    StaticExemptionDecl, canonical_bundle_inputs_digest,
    check_data_perimeter_with_cached_private_plane, compile_registry_glob_term,
    evaluate_private_plane_consistency, evaluate_private_plane_consistency_with_exemptions,
    registry_glob_match, run_static_defect_checks_with_cached_private_plane,
};
use grimsel_analyzer::presets::{GRIMSEL_SCHEMA_VERSION, grimsel_schema_snapshot};
use grimsel_symcc::{
    AnalysisConfig, CheckOutcome, CompiledDogwoodBundle, CustomEnvQuery, DecisionMode, EngineMode,
    EnvQueryMode, solve_env_custom_query,
};

fn grimsel_schemas() -> (PolicySchema, ServiceSchema, &'static str, &'static str) {
    let (actions_src, events_src) = grimsel_schema_snapshot();
    let ps = PolicySchema::from_cedarschema_str(actions_src).expect("grimsel actions schema");
    let ss = ServiceSchema::builder()
        .event_schema_str(events_src)
        .build()
        .expect("grimsel events schema");
    (ps, ss, actions_src, events_src)
}

fn analysis_cfg() -> AnalysisConfig {
    AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        decision_mode: DecisionMode::HostStrict,
        solver_timeout_ms: 15_000,
        ..AnalysisConfig::default()
    }
}

fn compile_bundle(policy_src: &str) -> CompiledDogwoodBundle {
    let (ps, ss, _, _) = grimsel_schemas();
    CompiledDogwoodBundle::from_source(policy_src, &ss, &ps, &analysis_cfg())
        .expect("compile policy bundle")
}

fn base_private_plane_reg() -> RegistryConsistencyConfig {
    RegistryConsistencyConfig::from_toml_str(
        r#"
[roles]
pub-role = []
priv-role = []

[[agents]]
id = "pub-researcher-1"
workspaces = { "fin-strict" = ["pub-role"] }
plane = "public"
external_egress = true

[[agents]]
id = "priv-analyst-1"
workspaces = { "fin-strict" = ["priv-role"] }
plane = "private"
external_egress = false

[[resources]]
id = "portfolio-top-secret"
match = ["fs:/srv/vault/portfolio/**"]
tags = ["res:top-secret-portfolio", "secret:portfolio:positions"]
exclusive_private = true
workspace = "fin-strict"

[[resources]]
id = "private-working-vol"
match = ["fs:/workspace/fin-strict/.private-vol/**"]
tags = ["res:private-vol"]
exclusive_private = true
private_wipeable = true
workspace = "fin-strict"

[[resources]]
id = "airgap-llm-endpoint"
match = [
    "http:llm-priv.internal:8443/v1/**",
    "net:llm-priv.internal:8443",
    "net:10.0.0.5:8443",
]
tags = ["res:priv-llm"]
private_endpoint = true
workspace = "fin-strict"
"#,
    )
    .expect("parse base private plane registry")
}

#[tokio::test]
async fn disabled_private_plane_zero_impact_and_digest_unchanged() {
    let (_, _, actions_src, events_src) = grimsel_schemas();
    let legacy_toml = r#"
[roles]
coder = []

[[agents]]
id = "agent-1"
roles = ["coder"]
endpoint = "a.internal:8443"

[[resources]]
id = "ws-files"
match = ["fs:/workspace/**"]
tags = ["res:ws"]
"#;
    let legacy_reg = RegistryConsistencyConfig::from_toml_str(legacy_toml).expect("parse legacy");
    assert!(!legacy_reg.has_private_plane_declarations());

    let serialized_reg = serde_json::to_string(&legacy_reg).expect("serialize legacy reg");
    for absent in [
        "\"plane\"",
        "\"external_egress\"",
        "\"exclusive_private\"",
        "\"private_wipeable\"",
        "\"private_endpoint\"",
        "\"workspace\"",
        "\"workspaces\"",
    ] {
        assert!(
            !serialized_reg.contains(absent),
            "legacy serialized registry must omit {absent}: {serialized_reg}"
        );
    }

    let ctrl = BundleRuntimeControls::default();
    assert!(ctrl.validate().is_ok());
    let serialized_ctrl = serde_json::to_string(&ctrl).expect("serialize controls");
    assert!(!serialized_ctrl.contains("private_suspend_timeout_ms"));
    assert!(!serialized_ctrl.contains("max_sealed_context_bytes"));

    // Runtime controls boundary validation (100..=60_000 and 1..=64 MiB).
    for bad in [
        BundleRuntimeControls {
            private_suspend_timeout_ms: Some(99),
            ..BundleRuntimeControls::default()
        },
        BundleRuntimeControls {
            private_suspend_timeout_ms: Some(60_001),
            ..BundleRuntimeControls::default()
        },
        BundleRuntimeControls {
            max_sealed_context_bytes: Some(0),
            ..BundleRuntimeControls::default()
        },
        BundleRuntimeControls {
            max_sealed_context_bytes: Some(64 * 1024 * 1024 + 1),
            ..BundleRuntimeControls::default()
        },
    ] {
        assert!(bad.validate().is_err(), "expected invalid controls: {bad:?}");
    }
    assert!(
        BundleRuntimeControls {
            private_suspend_timeout_ms: Some(100),
            max_sealed_context_bytes: Some(1),
            ..BundleRuntimeControls::default()
        }
        .validate()
        .is_ok()
    );
    assert!(
        BundleRuntimeControls {
            private_suspend_timeout_ms: Some(60_000),
            max_sealed_context_bytes: Some(64 * 1024 * 1024),
            ..BundleRuntimeControls::default()
        }
        .validate()
        .is_ok()
    );

    // BundleFieldImpactSummary classification.
    let impact = BundleFieldImpactSummary::canonical();
    for field in [
        "registry.agents.plane",
        "registry.agents.external_egress",
        "registry.agents.endpoint",
        "registry.resources.match",
        "registry.resources.shared",
        "registry.resources.exclusive_private",
        "registry.resources.private_wipeable",
        "registry.resources.private_endpoint",
        "registry.resources.workspace",
        "registry.resources.workspaces",
    ] {
        assert!(
            impact.proof_relevant_fields.iter().any(|f| f == field),
            "missing proof_relevant field {field}"
        );
    }
    for meta in [
        "runtime_controls.private_suspend_timeout_ms",
        "runtime_controls.max_sealed_context_bytes",
    ] {
        assert!(
            impact.retained_metadata_fields.iter().any(|f| f == meta),
            "missing retained_metadata field {meta}"
        );
        assert!(
            BundleRuntimeControls::RETAINED_METADATA_FIELDS.contains(
                &meta
                    .strip_prefix("runtime_controls.")
                    .expect("prefix strip")
            )
        );
    }

    // Digest invariance under legacy defaults and resource workspaces sorting/dedup.
    let policy_src = r#"permit (principal in Box::Role::"coder", action == Box::Action::"fs:read", resource);"#;
    let empty_roles = BTreeMap::new();
    let base_digest = canonical_bundle_inputs_digest(
        Some(GRIMSEL_SCHEMA_VERSION),
        policy_src,
        actions_src,
        events_src,
        Some(&legacy_reg),
        &empty_roles,
        Some(&ctrl),
        &[],
        &[],
    );
    let mut explicit_defaults = legacy_reg.clone();
    explicit_defaults.agents[0].plane = None;
    explicit_defaults.agents[0].external_egress = None;
    explicit_defaults.resources[0].exclusive_private = false;
    explicit_defaults.resources[0].private_wipeable = false;
    explicit_defaults.resources[0].private_endpoint = false;
    explicit_defaults.resources[0].workspace = None;
    explicit_defaults.resources[0].workspaces = Vec::new();
    let explicit_digest = canonical_bundle_inputs_digest(
        Some(GRIMSEL_SCHEMA_VERSION),
        policy_src,
        actions_src,
        events_src,
        Some(&explicit_defaults),
        &empty_roles,
        Some(&ctrl),
        &[],
        &[],
    );
    assert_eq!(base_digest, explicit_digest);

    let mut ws_a = legacy_reg.clone();
    ws_a.resources[0].workspaces = vec!["ws-b".into(), "ws-a".into(), "ws-b".into()];
    let mut ws_b = legacy_reg.clone();
    ws_b.resources[0].workspaces = vec!["ws-a".into(), "ws-b".into()];
    assert_eq!(ws_a.canonical_digest(), ws_b.canonical_digest());

    let bundle = compile_bundle(policy_src);
    let eval = evaluate_private_plane_consistency(&bundle, &legacy_reg, &analysis_cfg())
        .await
        .expect("disabled evaluation succeeds");
    assert!(eval.findings.is_empty());
    assert!(eval.violations.is_empty());
    assert!(eval.dimension_scopes.is_empty());
    assert!(eval.warnings.is_empty());
}

#[tokio::test]
async fn s1_and_s2_structural_validation_rejects_all_invalid_declarations() {
    let policy_src =
        r#"forbid (principal, action, resource);"#;
    let bundle = compile_bundle(policy_src);

    let mut reg = base_private_plane_reg();
    // S1: contradictory plane/external_egress
    reg.agents.push(RegistryAgentEntry {
        id: "bad-conflict".into(),
        plane: Some(RegistryAgentPlane::Private),
        external_egress: Some(true),
        ..Default::default()
    });
    // S1: wildcard private agent
    reg.agents.push(RegistryAgentEntry {
        id: "oh-sb-*".into(),
        plane: Some(RegistryAgentPlane::Private),
        ..Default::default()
    });
    // S1: private agent sharing endpoint with public agent (S2)
    reg.agents.push(RegistryAgentEntry {
        id: "priv-ep-dup".into(),
        workspace: Some("fin-strict".into()),
        plane: Some(RegistryAgentPlane::Private),
        endpoint: Some(grimsel_analyzer::RegistryEndpointSpec::Single(
            "shared-agent.internal:9000".into(),
        )),
        ..Default::default()
    });
    reg.agents.push(RegistryAgentEntry {
        id: "pub-ep-dup".into(),
        workspace: Some("fin-strict".into()),
        plane: Some(RegistryAgentPlane::Public),
        endpoint: Some(grimsel_analyzer::RegistryEndpointSpec::Single(
            "shared-agent.internal:9000".into(),
        )),
        ..Default::default()
    });
    // S1: exclusive_private with shared + channel
    reg.resources.push(RegistryResourceEntry {
        id: "excl-bad".into(),
        matchers: vec!["channel:leak".into()],
        shared: true,
        exclusive_private: true,
        workspace: Some("fin-strict".into()),
        workspaces: vec!["other-ws".into()],
        ..Default::default()
    });
    // S1: private_endpoint with untrusted tag, composite glob, shared, wipeable, fs matcher
    reg.resources.push(RegistryResourceEntry {
        id: "ep-composite".into(),
        matchers: vec!["http:llm.internal/*/v1/**".into(), "fs:/tmp/nope/**".into()],
        tags: vec!["untrusted:web".into()],
        shared: true,
        private_wipeable: true,
        private_endpoint: true,
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    reg.resources.push(RegistryResourceEntry {
        id: "ep-middle-globstar".into(),
        matchers: vec!["http:llm.internal/**/chat".into()],
        private_endpoint: true,
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    // S1: wipeable hard checks (not exclusive, system dir, overlaps read-only vault)
    reg.resources.push(RegistryResourceEntry {
        id: "wipe-not-excl".into(),
        matchers: vec!["fs:/etc/**".into()],
        private_wipeable: true,
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    reg.resources.push(RegistryResourceEntry {
        id: "wipe-overlaps-vault".into(),
        matchers: vec!["fs:/srv/vault/**".into()],
        exclusive_private: true,
        private_wipeable: true,
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    // S1: workspace with exclusive_private and no private agent
    reg.resources.push(RegistryResourceEntry {
        id: "orphan-excl".into(),
        matchers: vec!["fs:/srv/orphan/**".into()],
        exclusive_private: true,
        workspace: Some("orphan-ws".into()),
        ..Default::default()
    });
    // S2: private_endpoint overlapping shared=true resource
    reg.resources.push(RegistryResourceEntry {
        id: "shared-bridge".into(),
        matchers: vec!["net:llm-priv.internal:8443".into()],
        shared: true,
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });

    let eval = evaluate_private_plane_consistency(&bundle, &reg, &analysis_cfg())
        .await
        .expect("s1/s2 evaluation succeeds");
    let ids: Vec<&str> = eval
        .violations
        .iter()
        .filter_map(|v| v.check_id.as_deref())
        .collect();

    for expected in [
        "private_plane:s1_agent_plane_conflict:bad-conflict",
        "private_plane:s1_wildcard_private_agent:oh-sb-*",
        "private_plane:s1_resource_workspace_conflict:excl-bad",
        "private_plane:s1_exclusive_shared:excl-bad",
        "private_plane:s1_exclusive_channel:excl-bad",
        "private_plane:s1_private_endpoint_shared:ep-composite",
        "private_plane:s1_private_endpoint_wipeable:ep-composite",
        "private_plane:s1_private_endpoint_untrusted:ep-composite",
        "private_plane:s1_private_endpoint_composite_glob:ep-composite",
        "private_plane:s1_private_endpoint_matcher_kind:ep-composite",
        "private_plane:s1_private_endpoint_composite_glob:ep-middle-globstar",
        "private_plane:s1_wipeable_not_exclusive:wipe-not-excl",
        "private_plane:s1_wipeable_invalid_matcher:wipe-not-excl",
        "private_plane:s1_wipeable_overlaps_non_wipeable:wipe-overlaps-vault:portfolio-top-secret",
        "private_plane:s1_exclusive_without_private_agent:orphan-ws",
        "private_plane:s2_private_endpoint_shared_conflict:airgap-llm-endpoint:shared-bridge",
        "private_plane:s2_shared_agent_endpoint:priv-ep-dup:pub-ep-dup",
    ] {
        assert!(
            ids.contains(&expected),
            "missing expected S1/S2 violation `{expected}`; got {ids:?}"
        );
    }
}

#[tokio::test]
async fn polarity_safe_glob_compiler_single_star_does_not_cross_slash() {
    let policy_src =
        r#"permit (principal, action == Box::Action::"fs:read", resource);"#;
    let bundle = compile_bundle(policy_src);
    let env_bundle = bundle
        .envs()
        .iter()
        .find(|e| e.env().action().id().unescaped() == "fs:read")
        .expect("fs:read env");
    let ctx = &env_bundle.symenv().request.context;
    let inp = term_factory::record_get(ctx.clone(), &Attr::new("input"));
    let path_t = term_factory::record_get(inp, &Attr::new("path"));

    let check_match = |pattern: &str, mode: GlobApproxMode, sample: &str| {
        let g = compile_registry_glob_term(&path_t, pattern, mode);
        let q = CustomEnvQuery {
            target_terms: vec![g, term_factory::eq(path_t.clone(), Term::from(Attr::new(sample)))],
            mode: EnvQueryMode::OverApproxTier1,
            expected_decision: None,
            expect_error: false,
            expected_leaves: BTreeMap::new(),
        };
        let bundle_ref = &bundle;
        async move {
            solve_env_custom_query(bundle_ref, env_bundle, &q, &analysis_cfg())
                .await
                .expect("solve glob query")
        }
    };

    for mode in [
        GlobApproxMode::OverApproxTarget,
        GlobApproxMode::UnderApproxAllowlist,
    ] {
        assert!(
            matches!(
                check_match("/workspace/staging/*.json", mode, "/workspace/staging/a.json").await,
                CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
            ),
            "single star must match same dir in {mode:?}"
        );
        assert!(
            matches!(
                check_match(
                    "/workspace/staging/*.json",
                    mode,
                    "/workspace/staging/sub/a.json"
                )
                .await,
                CheckOutcome::Proved { .. }
            ),
            "single star MUST NOT cross `/` in {mode:?}"
        );
        assert!(
            matches!(
                check_match("/srv/vault/**", mode, "/srv/vault").await,
                CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
            ),
            "literal prefix/** must match prefix itself in {mode:?}"
        );
        assert!(
            matches!(
                check_match("/srv/vault/**", mode, "/srv/vault/a/b.csv").await,
                CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
            ),
            "literal prefix/** must match descendants in {mode:?}"
        );
        assert!(
            matches!(
                check_match("/srv/vault/**", mode, "/srv/vault2/x").await,
                CheckOutcome::Proved { .. }
            ),
            "literal prefix/** must not match sibling prefix in {mode:?}"
        );
    }

    // Composite pattern: UnderApproxAllowlist is strictly false; OverApproxTarget matches real path.
    assert!(matches!(
        check_match(
            "/workspace/*/staging/**",
            GlobApproxMode::UnderApproxAllowlist,
            "/workspace/a/staging/x.json"
        )
        .await,
        CheckOutcome::Proved { .. }
    ));
    assert!(matches!(
        check_match(
            "/workspace/*/staging/**",
            GlobApproxMode::OverApproxTarget,
            "/workspace/a/staging/x.json"
        )
        .await,
        CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
    ));
}

#[tokio::test]
async fn p1_catches_ip4_bypass_to_group_spoofed_channel_shell_spawn_and_passes_compliant() {
    let mut reg = base_private_plane_reg();
    reg.agents.push(RegistryAgentEntry {
        id: "priv-analyst-2".into(),
        workspaces: BTreeMap::from([("fin-strict".into(), vec!["priv-role".into()])]),
        plane: Some(RegistryAgentPlane::Private),
        external_egress: Some(false),
        ..Default::default()
    });
    reg.resources.push(RegistryResourceEntry {
        id: "task-status".into(),
        matchers: vec!["channel:task-status".into()],
        ..Default::default()
    });

    // Buggy policy: ip4 unconstrained, to_group unconstrained, trusts input.channel, allows shell:spawn.
    let buggy_policy = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"net:connect", resource == Box::Resource::"fin-strict")
when { context.input.host == "llm-priv.internal" && context.input.port == 8443 };

permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"agent:message", resource == Box::Resource::"fin-strict")
when { context.input.to_agent == "priv-analyst-2" };

permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"agent:handoff", resource == Box::Resource::"fin-strict")
when { context.input.to_agent == "priv-analyst-2" };

permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"shell:spawn", resource == Box::Resource::"fin-strict");
"#;
    let buggy_bundle = compile_bundle(buggy_policy);
    let buggy_eval = evaluate_private_plane_consistency(&buggy_bundle, &reg, &analysis_cfg())
        .await
        .expect("p1 buggy eval");
    let buggy_ids: Vec<&str> = buggy_eval
        .violations
        .iter()
        .filter_map(|v| v.check_id.as_deref())
        .collect();
    for expected in [
        r#"private_plane:private_agent_external_egress:priv-analyst-1:Box::Action::"net:connect""#,
        r#"private_plane:private_agent_cross_plane_a2a:priv-analyst-1:Box::Action::"agent:message""#,
        r#"private_plane:private_agent_cross_plane_a2a:priv-analyst-1:Box::Action::"agent:handoff""#,
        "private_plane:unconfined_shell_spawn:private:priv-analyst-1",
    ] {
        assert!(
            buggy_ids.contains(&expected),
            "missing expected P1 violation `{expected}`; got {buggy_ids:?}"
        );
    }

    // Spoofed context.input.channel without scoped_channels must also fail P1.
    let spoof_ch_policy = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"agent:message", resource == Box::Resource::"fin-strict")
when { context.input has channel && context.input.channel == "task-status" };
"#;
    let spoof_eval = evaluate_private_plane_consistency(&compile_bundle(spoof_ch_policy), &reg, &analysis_cfg())
        .await
        .expect("p1 spoof channel eval");
    assert!(
        spoof_eval.violations.iter().any(|v| v.check_id.as_deref()
            == Some(r#"private_plane:private_agent_cross_plane_a2a:priv-analyst-1:Box::Action::"agent:message""#)),
        "trusting input.channel without dbox.scoped_channels must fail P1"
    );

    // Compliant policy: pins host/port/ip4/no-ip6 to private_endpoint, pins http to private_endpoint,
    // pins A2A to_group + private recipient (or declared scoped_channels), no shell:spawn.
    let good_policy = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"http:request", resource == Box::Resource::"fin-strict")
when {
    context.input.host == "llm-priv.internal" &&
    context.input.port == 8443 &&
    context.input.path == "/v1/chat"
};

permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"net:connect", resource == Box::Resource::"fin-strict")
when {
    context.input.host == "llm-priv.internal" &&
    context.input.port == 8443 &&
    (if context.input has ip4 then context.input.ip4 == "10.0.0.5" else true) &&
    !(context.input has ip6)
};

permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"agent:message", resource == Box::Resource::"fin-strict")
when {
    (context.input.to_group == "fin-strict" && context.input.to_agent == "priv-analyst-2") ||
    (context has dbox && context.dbox.scoped_channels.contains("task-status"))
};

permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"fs:read", resource == Box::Resource::"fin-strict")
when { context.input.path like "/srv/vault/portfolio/*" };
"#;
    let good_eval =
        evaluate_private_plane_consistency(&compile_bundle(good_policy), &reg, &analysis_cfg())
            .await
            .expect("p1 compliant eval");
    assert!(
        good_eval.violations.is_empty(),
        "compliant policy must have zero violations, got: {:?}",
        good_eval
            .violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );
}

#[tokio::test]
async fn p2_multi_wildcard_intersection_dbox_fields_fs_move_and_cross_workspace() {
    let mut reg = base_private_plane_reg();
    reg.agents.push(RegistryAgentEntry {
        id: "oh-sb-*".into(),
        workspaces: BTreeMap::from([("fin-strict".into(), vec!["r-sb".into()])]),
        ..Default::default()
    });
    reg.agents.push(RegistryAgentEntry {
        id: "*-admin".into(),
        workspaces: BTreeMap::from([("fin-strict".into(), vec!["r-adm".into()])]),
        ..Default::default()
    });
    reg.agents.push(RegistryAgentEntry {
        id: "other-ws-agent".into(),
        workspaces: BTreeMap::from([("other-ws".into(), vec!["pub-role".into()])]),
        plane: Some(RegistryAgentPlane::Public),
        ..Default::default()
    });

    // Policy grants vault read to principals holding BOTH r-sb AND r-adm (never mentions oh-sb-admin!)
    // while referencing mandatory direct_roles/scoped_channels AND optional res_tags.
    let intersection_policy = r#"
permit (principal, action == Box::Action::"fs:read", resource == Box::Resource::"fin-strict")
when {
    principal in Box::Role::"r-sb" &&
    principal in Box::Role::"r-adm" &&
    context has dbox &&
    !context.dbox.direct_roles.contains("r-adm") &&
    !context.dbox.scoped_channels.contains("blocked") &&
    context.dbox has res_tags &&
    context.dbox.res_tags.contains("res:top-secret-portfolio")
};
"#;
    let eval_inter = evaluate_private_plane_consistency(
        &compile_bundle(intersection_policy),
        &reg,
        &analysis_cfg(),
    )
    .await
    .expect("p2 wildcard intersection eval");
    assert!(
        eval_inter.violations.iter().any(|v| {
            v.check_id
                .as_deref()
                .is_some_and(|id| id.starts_with("private_plane:public_access_to_exclusive_resource:oh-sb-admin:portfolio-top-secret") || (id.contains("oh-sb-") && id.ends_with("admin:portfolio-top-secret")))
        }),
        "expected synthesized wildcard intersection witness matching oh-sb-*-admin, got: {:?}",
        eval_inter
            .violations
            .iter()
            .map(|v| &v.check_id)
            .collect::<Vec<_>>()
    );

    // fs:move missing peer destination guard must be caught by P2.
    let move_bad_policy = r#"
permit (principal == Box::Agent::"pub-researcher-1", action == Box::Action::"fs:move", resource == Box::Resource::"fin-strict");
forbid (principal == Box::Agent::"pub-researcher-1", action == Box::Action::"fs:move", resource == Box::Resource::"fin-strict")
when { context.input.path like "/srv/vault/portfolio/*" };
"#;
    let move_bad_eval =
        evaluate_private_plane_consistency(&compile_bundle(move_bad_policy), &reg, &analysis_cfg())
            .await
            .expect("p2 fs:move bad eval");
    assert!(
        move_bad_eval.violations.iter().any(|v| v.check_id.as_deref()
            == Some("private_plane:public_access_to_exclusive_resource:pub-researcher-1:portfolio-top-secret")),
        "fs:move guarding only input.path without peer destination must fail P2"
    );

    // fs:move guarded by context.dbox.res_tags MUST pass because Theta_reg unions input.path and p_peer.
    let move_good_policy = r#"
permit (principal == Box::Agent::"pub-researcher-1", action == Box::Action::"fs:move", resource == Box::Resource::"fin-strict");
forbid (principal == Box::Agent::"pub-researcher-1", action == Box::Action::"fs:move", resource == Box::Resource::"fin-strict")
when {
    context has dbox && context.dbox has res_tags &&
    (context.dbox.res_tags.contains("res:top-secret-portfolio") ||
     context.dbox.res_tags.contains("res:private-vol"))
};
"#;
    let move_good_eval = evaluate_private_plane_consistency(
        &compile_bundle(move_good_policy),
        &reg,
        &analysis_cfg(),
    )
    .await
    .expect("p2 fs:move good eval");
    assert!(
        move_good_eval.violations.is_empty(),
        "fs:move guarded by dbox.res_tags must pass P2, got: {:?}",
        move_good_eval
            .violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );

    // Cross-workspace leak: other-ws-agent reading fin-strict vault must fail P2.
    let cross_ws_policy = r#"
permit (principal == Box::Agent::"other-ws-agent", action == Box::Action::"fs:read", resource == Box::Resource::"other-ws")
when { context.input.path == "/srv/vault/portfolio/ledger.csv" };
"#;
    let cross_eval =
        evaluate_private_plane_consistency(&compile_bundle(cross_ws_policy), &reg, &analysis_cfg())
            .await
            .expect("p2 cross-ws eval");
    assert!(
        cross_eval.violations.iter().any(|v| v.check_id.as_deref()
            == Some("private_plane:public_access_to_exclusive_resource:other-ws-agent:portfolio-top-secret")),
        "cross-workspace access to exclusive_private resource must fail P2"
    );
}

#[tokio::test]
async fn p3_catches_websocket_shared_store_bridge() {
    let mut reg = base_private_plane_reg();
    reg.resources.push(RegistryResourceEntry {
        id: "shared-kv".into(),
        matchers: vec![
            "http:kv.internal:443/ws/**".into(),
            "net:kv.internal:443".into(),
        ],
        shared: true,
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    let policy_src = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"websocket:connect", resource == Box::Resource::"fin-strict")
when { context.input.host == "kv.internal" && context.input.port == 443 && context.input.path == "/ws/stream" };
"#;
    let eval = evaluate_private_plane_consistency(&compile_bundle(policy_src), &reg, &analysis_cfg())
        .await
        .expect("p3 websocket eval");
    assert!(
        eval.violations.iter().any(|v| v.check_id.as_deref()
            == Some("private_plane:shared_store_bridge:priv-analyst-1:shared-kv")),
        "websocket:connect to shared=true resource must fail P3, got: {:?}",
        eval.violations
            .iter()
            .map(|v| &v.check_id)
            .collect::<Vec<_>>()
    );
}

#[tokio::test]
async fn p4_joined_proxy_cross_action_overlap_and_zero_false_positives() {
    // Case A: cross-action overlap between /workspace/shared/staging/* and /workspace/**/staging/*.json
    let mut reg_overlap = base_private_plane_reg();
    reg_overlap.resources.push(RegistryResourceEntry {
        id: "stage-a".into(),
        matchers: vec!["fs:/workspace/shared/staging/*".into()],
        tags: vec!["res:stage-a".into()],
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    reg_overlap.resources.push(RegistryResourceEntry {
        id: "stage-b".into(),
        matchers: vec!["fs:/workspace/**/staging/*.json".into()],
        tags: vec!["res:stage-b".into()],
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    let overlap_policy = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"fs:write", resource == Box::Resource::"fin-strict")
when { context has dbox && context.dbox has res_tags && context.dbox.res_tags.contains("res:stage-a") };

permit (principal == Box::Agent::"pub-researcher-1", action == Box::Action::"fs:read", resource == Box::Resource::"fin-strict")
when { context has dbox && context.dbox has res_tags && context.dbox.res_tags.contains("res:stage-b") };
"#;
    let overlap_eval = evaluate_private_plane_consistency(
        &compile_bundle(overlap_policy),
        &reg_overlap,
        &analysis_cfg(),
    )
    .await
    .expect("p4 overlap eval");
    let p4_viol = overlap_eval
        .violations
        .iter()
        .find(|v| v.check_id.as_deref() == Some("private_plane:overlapping_mutable_fs_bridge:fin-strict"))
        .expect("expected P4 overlap violation");
    let marker = "shared path `";
    let start = p4_viol.message.find(marker).expect("shared path marker") + marker.len();
    let end = p4_viol.message[start..]
        .find('`')
        .expect("closing backtick")
        + start;
    let p_shared = &p4_viol.message[start..end];
    assert!(
        registry_glob_match("/workspace/shared/staging/*", p_shared)
            && registry_glob_match("/workspace/**/staging/*.json", p_shared),
        "counterexample `{p_shared}` must match both glob patterns"
    );

    // Case B: dual read-only /usr/lib/** AND disjoint single-level dirs MUST produce ZERO P4 violations.
    let mut reg_clean = base_private_plane_reg();
    reg_clean.resources.push(RegistryResourceEntry {
        id: "flat-stage".into(),
        matchers: vec!["fs:/workspace/staging/*.json".into()],
        tags: vec!["res:flat-stage".into()],
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    reg_clean.resources.push(RegistryResourceEntry {
        id: "sub-stage".into(),
        matchers: vec!["fs:/workspace/staging/sub/*.json".into()],
        tags: vec!["res:sub-stage".into()],
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    let clean_policy = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"fs:read", resource == Box::Resource::"fin-strict")
when { context.input.path like "/usr/lib/*" };

permit (principal == Box::Agent::"pub-researcher-1", action == Box::Action::"fs:read", resource == Box::Resource::"fin-strict")
when { context.input.path like "/usr/lib/*" };

permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"fs:write", resource == Box::Resource::"fin-strict")
when { context has dbox && context.dbox has res_tags && context.dbox.res_tags.contains("res:flat-stage") };

permit (principal == Box::Agent::"pub-researcher-1", action == Box::Action::"fs:read", resource == Box::Resource::"fin-strict")
when { context has dbox && context.dbox has res_tags && context.dbox.res_tags.contains("res:sub-stage") };
"#;
    let clean_eval =
        evaluate_private_plane_consistency(&compile_bundle(clean_policy), &reg_clean, &analysis_cfg())
            .await
            .expect("p4 clean eval");
    assert!(
        clean_eval.violations.is_empty(),
        "read-only /usr/lib/** and disjoint single-level dirs must yield zero violations, got: {:?}",
        clean_eval
            .violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );

    // Case C: composite prefix with single `*` before `/**` must NOT match multi-segment `/data/a/b/staging/x.json`,
    // and MUST detect real single-segment overlap `/data/a/staging/x.json`.
    let mut reg_comp = base_private_plane_reg();
    reg_comp.resources.push(RegistryResourceEntry {
        id: "comp-stage".into(),
        matchers: vec!["fs:/data/*/staging/**".into()],
        tags: vec!["res:comp-stage".into()],
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    let comp_disjoint_policy = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"fs:write", resource == Box::Resource::"fin-strict")
when { context has dbox && context.dbox has res_tags && context.dbox.res_tags.contains("res:comp-stage") };

permit (principal == Box::Agent::"pub-researcher-1", action == Box::Action::"fs:read", resource == Box::Resource::"fin-strict")
when { context.input.path == "/data/a/b/staging/x.json" };
"#;
    let comp_disjoint_eval = evaluate_private_plane_consistency(
        &compile_bundle(comp_disjoint_policy),
        &reg_comp,
        &analysis_cfg(),
    )
    .await
    .expect("p4 composite disjoint eval");
    assert!(
        comp_disjoint_eval.violations.is_empty(),
        "single * in /data/*/staging/** must NOT overlap /data/a/b/staging/x.json, got: {:?}",
        comp_disjoint_eval
            .violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );

    let comp_hit_policy = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"fs:write", resource == Box::Resource::"fin-strict")
when { context has dbox && context.dbox has res_tags && context.dbox.res_tags.contains("res:comp-stage") };

permit (principal == Box::Agent::"pub-researcher-1", action == Box::Action::"fs:read", resource == Box::Resource::"fin-strict")
when { context.input.path == "/data/a/staging/x.json" };
"#;
    let comp_hit_eval = evaluate_private_plane_consistency(
        &compile_bundle(comp_hit_policy),
        &reg_comp,
        &analysis_cfg(),
    )
    .await
    .expect("p4 composite hit eval");
    assert!(
        comp_hit_eval.violations.iter().any(|v| {
            v.check_id.as_deref() == Some("private_plane:overlapping_mutable_fs_bridge:fin-strict")
                && v.message.contains("/data/a/staging/x.json")
        }),
        "expected P4 composite overlap on /data/a/staging/x.json, got: {:?}",
        comp_hit_eval
            .violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );

    // Case D: single-pass cached reuse produces identical results for both validate and perimeter.
    let perim_cfg = PerimeterConfig {
        registry: Some(reg_overlap),
        ..PerimeterConfig::default()
    };
    let overlap_bundle = compile_bundle(overlap_policy);
    let cached = evaluate_private_plane_consistency(
        &overlap_bundle,
        perim_cfg.registry.as_ref().unwrap(),
        &analysis_cfg(),
    )
    .await
    .expect("single-pass eval");
    let (cached_findings, _) = run_static_defect_checks_with_cached_private_plane(
        &overlap_bundle,
        Some(&perim_cfg),
        &analysis_cfg(),
        Some(&cached),
    )
    .await
    .expect("cached validate");
    let (uncached_findings, _) = run_static_defect_checks_with_cached_private_plane(
        &overlap_bundle,
        Some(&perim_cfg),
        &analysis_cfg(),
        None,
    )
    .await
    .expect("uncached validate");
    assert_eq!(cached_findings.len(), uncached_findings.len());
    let cached_perim = check_data_perimeter_with_cached_private_plane(
        &overlap_bundle,
        &perim_cfg,
        &analysis_cfg(),
        Some(&cached),
    )
    .await
    .expect("cached perimeter");
    let uncached_perim = check_data_perimeter_with_cached_private_plane(
        &overlap_bundle,
        &perim_cfg,
        &analysis_cfg(),
        None,
    )
    .await
    .expect("uncached perimeter");
    assert_eq!(cached_perim.violations, uncached_perim.violations);
    assert!(!cached_perim.clean);
}

#[tokio::test]
async fn s1_wipeable_overlap_handles_global_env_sibling_glob_and_middle_globstar() {
    let mut reg = base_private_plane_reg();
    reg.resources.push(RegistryResourceEntry {
        id: "env-secrets".into(),
        matchers: vec!["fs:/**/.env".into()],
        tags: vec!["secret:env:global".into()],
        ..Default::default()
    });
    reg.resources.push(RegistryResourceEntry {
        id: "ws-markdown".into(),
        matchers: vec!["fs:/workspace/fin-strict/*.md".into()],
        tags: vec!["res:ws-md".into()],
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });

    let compliant_policy = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"fs:read", resource == Box::Resource::"fin-strict")
when { context.input.path like "/srv/vault/portfolio/*" };
"#;
    let bundle = compile_bundle(compliant_policy);
    let perim_cfg = PerimeterConfig {
        registry: Some(reg),
        ..PerimeterConfig::default()
    };
    let eval = evaluate_private_plane_consistency(
        &bundle,
        perim_cfg.registry.as_ref().unwrap(),
        &analysis_cfg(),
    )
    .await
    .expect("s1 global env and sibling glob eval");
    assert!(
        eval.violations.is_empty(),
        "global fs:/**/.env and sibling fs:/workspace/fin-strict/*.md must not false-positive in S1: {:?}",
        eval.violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );
    let (findings, _) = run_static_defect_checks_with_cached_private_plane(
        &bundle,
        Some(&perim_cfg),
        &analysis_cfg(),
        Some(&eval),
    )
    .await
    .expect("validate with cached eval");
    assert!(
        findings.is_empty(),
        "validate must pass with zero findings: {findings:?}"
    );
    let perim_report = check_data_perimeter_with_cached_private_plane(
        &bundle,
        &perim_cfg,
        &analysis_cfg(),
        Some(&eval),
    )
    .await
    .expect("perimeter with cached eval");
    assert!(
        perim_report.clean,
        "perimeter must pass cleanly: {perim_report:?}"
    );

    // Middle globstar with concrete root prefix overlapping wipeable dir MUST still fail S1.
    let mut bad_reg = base_private_plane_reg();
    bad_reg.resources.push(RegistryResourceEntry {
        id: "wipe-vault-root".into(),
        matchers: vec!["fs:/srv/vault/**".into()],
        exclusive_private: true,
        private_wipeable: true,
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    bad_reg.resources.push(RegistryResourceEntry {
        id: "vault-positions-nested".into(),
        matchers: vec!["fs:/srv/vault/**/positions.dat".into()],
        exclusive_private: true,
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });
    let bad_eval = evaluate_private_plane_consistency(&bundle, &bad_reg, &analysis_cfg())
        .await
        .expect("s1 middle globstar overlap eval");
    assert!(
        bad_eval.violations.iter().any(|v| v.check_id.as_deref()
            == Some("private_plane:s1_wipeable_overlaps_non_wipeable:wipe-vault-root:vault-positions-nested")),
        "expected S1 conflict between fs:/srv/vault/** and fs:/srv/vault/**/positions.dat, got: {:?}",
        bad_eval
            .violations
            .iter()
            .map(|v| &v.check_id)
            .collect::<Vec<_>>()
    );
}

#[tokio::test]
async fn cross_workspace_p2_honors_global_res_tags_forbid() {
    let mut reg = base_private_plane_reg();
    reg.agents.push(RegistryAgentEntry {
        id: "other-ws-agent".into(),
        workspaces: BTreeMap::from([("other-ws".into(), vec!["pub-role".into()])]),
        plane: Some(RegistryAgentPlane::Public),
        ..Default::default()
    });

    let policy_src = r#"
permit (principal == Box::Agent::"other-ws-agent", action == Box::Action::"fs:read", resource == Box::Resource::"other-ws");
forbid (principal, action == Box::Action::"fs:read", resource)
when {
    context has dbox && context.dbox has res_tags &&
    (context.dbox.res_tags.contains("res:top-secret-portfolio") ||
     context.dbox.res_tags.contains("res:private-vol"))
};
"#;
    let eval = evaluate_private_plane_consistency(&compile_bundle(policy_src), &reg, &analysis_cfg())
        .await
        .expect("cross-workspace global res_tags eval");
    assert!(
        eval.violations.is_empty(),
        "cross-workspace forbid using global dbox.res_tags must prove P2 cleanly, got: {:?}",
        eval.violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );
}

#[tokio::test]
async fn wildcard_overapprox_guard_triggers_for_p4_and_cross_workspace_p2() {
    let mut reg = RegistryConsistencyConfig::from_toml_str(
        r#"
[roles]
priv-role = []
r-sb = []
r-adm = []
r-extra = []

[[agents]]
id = "priv-analyst-1"
workspaces = { "fin-strict" = ["priv-role"] }
plane = "private"
external_egress = false

[[resources]]
id = "portfolio-top-secret"
match = ["fs:/srv/vault/portfolio/**"]
tags = ["res:top-secret-portfolio"]
exclusive_private = true
workspace = "fin-strict"
"#,
    )
    .expect("parse >6 wildcard base reg");

    // Add 8 wildcard agents (>6 forces over-approximation fallback).
    for i in 0..6 {
        reg.agents.push(RegistryAgentEntry {
            id: format!("wc-extra-{i}-*"),
            workspaces: BTreeMap::from([
                ("fin-strict".into(), vec!["r-extra".into()]),
                ("other-ws".into(), vec!["r-extra".into()]),
            ]),
            ..Default::default()
        });
    }
    reg.agents.push(RegistryAgentEntry {
        id: "oh-sb-*".into(),
        workspaces: BTreeMap::from([
            ("fin-strict".into(), vec!["r-sb".into()]),
            ("other-ws".into(), vec!["r-sb".into()]),
        ]),
        ..Default::default()
    });
    reg.agents.push(RegistryAgentEntry {
        id: "*-admin".into(),
        workspaces: BTreeMap::from([
            ("fin-strict".into(), vec!["r-adm".into()]),
            ("other-ws".into(), vec!["r-adm".into()]),
        ]),
        ..Default::default()
    });

    // P4 over-approx wildcard bridge (zero exact public agents in fin-strict).
    let p4_wc_policy = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"fs:write", resource == Box::Resource::"fin-strict")
when { context.input.path == "/workspace/shared/bridge.json" };

permit (principal, action == Box::Action::"fs:read", resource == Box::Resource::"fin-strict")
when { principal in Box::Role::"r-sb" && principal in Box::Role::"r-adm" && context.input.path == "/workspace/shared/bridge.json" };
"#;
    let p4_eval =
        evaluate_private_plane_consistency(&compile_bundle(p4_wc_policy), &reg, &analysis_cfg())
            .await
            .expect("p4 >6 wildcard eval");
    assert!(
        p4_eval.violations.iter().any(|v| {
            v.check_id.as_deref() == Some("private_plane:overlapping_mutable_fs_bridge:fin-strict")
                && v.message.contains("/workspace/shared/bridge.json")
                && v.message.contains("wildcard witness")
        }),
        "expected P4 >6 wildcard over-approx bridge detection, got: {:?}",
        p4_eval
            .violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );

    // Cross-workspace P2 over-approx wildcard leak in other-ws.
    let cross_wc_policy = r#"
permit (principal, action == Box::Action::"fs:read", resource == Box::Resource::"other-ws")
when { principal in Box::Role::"r-sb" && principal in Box::Role::"r-adm" && context.input.path == "/srv/vault/portfolio/secret.csv" };
"#;
    let cross_eval =
        evaluate_private_plane_consistency(&compile_bundle(cross_wc_policy), &reg, &analysis_cfg())
            .await
            .expect("cross-ws >6 wildcard P2 eval");
    assert!(
        cross_eval.violations.iter().any(|v| {
            v.check_id
                .as_deref()
                .is_some_and(|id| id.starts_with("private_plane:public_access_to_exclusive_resource:") && id.ends_with(":portfolio-top-secret"))
                && v.message.contains("Cross-workspace wildcard intersection agent")
        }),
        "expected cross-workspace P2 >6 wildcard detection, got: {:?}",
        cross_eval
            .violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );
}

#[tokio::test]
async fn namespaced_mcp_hyphen_underscore_normalization_and_public_exemptions_api() {
    let (actions_src, events_src) = grimsel_schema_snapshot();
    let extended_actions = format!(
        "{actions_src}\n\
namespace priv_mcp {{\n\
  type QueryInput = {{ q: String }};\n\
  action \"query\" appliesTo {{\n\
    principal: Box::Agent,\n\
    resource: Box::Resource,\n\
    context: {{ input: QueryInput, dbox?: Box::DboxCtx }}\n\
  }};\n\
}}\n"
    );
    let ps = PolicySchema::from_cedarschema_str(&extended_actions).expect("extended actions schema");
    let ss = ServiceSchema::builder()
        .event_schema_str(events_src)
        .build()
        .expect("grimsel events schema");

    let mut reg = base_private_plane_reg();
    reg.resources.push(RegistryResourceEntry {
        id: "priv-mcp-ep".into(),
        matchers: vec!["mcp:priv-mcp/*".into()],
        tags: vec!["res:priv-mcp".into()],
        private_endpoint: true,
        workspace: Some("fin-strict".into()),
        ..Default::default()
    });

    // Private agent calling priv_mcp::Action::"query" MUST pass P1 (normalized to priv-mcp).
    // Also permit shell:spawn with explicit exemption via public `evaluate_private_plane_consistency_with_exemptions`.
    let priv_ok_policy = r#"
permit (principal == Box::Agent::"priv-analyst-1", action == priv_mcp::Action::"query", resource == Box::Resource::"fin-strict");
permit (principal == Box::Agent::"priv-analyst-1", action == Box::Action::"shell:spawn", resource == Box::Resource::"fin-strict");
"#;
    let priv_bundle =
        CompiledDogwoodBundle::from_source(priv_ok_policy, &ss, &ps, &analysis_cfg())
            .expect("compile priv namespaced mcp bundle");
    let exemptions = vec![StaticExemptionDecl {
        guarded_policy_id: "private_plane:unconfined_shell_spawn".into(),
        exempt_policy_ids: vec!["priv-analyst-1".into()],
    }];
    let priv_eval = evaluate_private_plane_consistency_with_exemptions(
        &priv_bundle,
        &reg,
        &exemptions,
        &analysis_cfg(),
    )
    .await
    .expect("p1 namespaced mcp + exemptions eval");
    assert!(
        priv_eval.violations.is_empty(),
        "priv_mcp::Action::\"query\" must match mcp:priv-mcp/* and shell:spawn must honor exemption, got: {:?}",
        priv_eval
            .violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );

    // Public agent calling priv_mcp::Action::"query" MUST fail P2.
    let pub_bad_policy = r#"
permit (principal == Box::Agent::"pub-researcher-1", action == priv_mcp::Action::"query", resource == Box::Resource::"fin-strict");
"#;
    let pub_bundle =
        CompiledDogwoodBundle::from_source(pub_bad_policy, &ss, &ps, &analysis_cfg())
            .expect("compile pub namespaced mcp bundle");
    let pub_eval = evaluate_private_plane_consistency(&pub_bundle, &reg, &analysis_cfg())
        .await
        .expect("p2 namespaced mcp eval");
    assert!(
        pub_eval.violations.iter().any(|v| v.check_id.as_deref()
            == Some("private_plane:public_access_to_exclusive_resource:pub-researcher-1:priv-mcp-ep")),
        "public access to priv_mcp::Action::\"query\" must fail P2 against mcp:priv-mcp/*, got: {:?}",
        pub_eval
            .violations
            .iter()
            .map(|v| (&v.check_id, &v.message))
            .collect::<Vec<_>>()
    );
}
