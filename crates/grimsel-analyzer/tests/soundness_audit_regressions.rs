//! Standalone regression test suite for historical soundness audit findings.
//!
//! Covers all 14 signed-off pre-release soundness audit findings (`audit_01`..`audit_14`)
//! plus 6 core iterative-audit regressions (`audit_15`..`audit_20`) spanning per-leaf
//! `let`-binding environments, provider argument chaining and external-contract tiers,
//! clock-monitor zones/masks, ceiling export gates, live-update prefix/disjoint semantics,
//! and `RequestDomain` narrowing / bounded Tier-3 verdict gating.
//!
//! All tests are non-`#[ignore]` and execute during standard `cargo test`.

use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

use cedar_policy::{
    Authorizer as CedarAuthorizer, Decision as CedarDecision, Entities as CedarEntities,
    PolicySet as CedarPolicySet,
};
use cedar_policy_core::ast::{ExprKind, Policy as CorePolicy, Var};
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_type::TermType;
use dogwood_language::{
    Authorizer as DogwoodAuthorizer, Event, PolicySchema, ProviderDeclarations, ServiceSchema,
    Value,
};
use grimsel_analyzer::perimeter::{
    FlowPerimeter, IdentityPerimeter, NetworkPerimeter, PerimeterConfig, ResourcePerimeter,
    check_data_perimeter, check_temporal_guard_degeneracy, check_unconditional_permit_bypass,
    run_static_defect_checks,
};
use grimsel_analyzer::report::{DefectKind, GreenlightVerdict, Severity};
use grimsel_analyzer::sa::{
    AccessSummaryBudget, AccessSummaryResult, AxisFamily, CeilingExportOptions,
    CompiledPredicateTerm, CubeStatus, DimPriority, LatticeNode, MinimalityCertificate,
    MinimalityMode, SigmaKind, SummaryCube, TOP_LABEL, TemporalLattice, TemporalLatticeKind,
    export_ceiling, export_ceiling_with_options, export_static_projection_ceiling,
    project_cond_to_may, summarize_access,
};
use grimsel_symcc::config::DEFAULT_MAX_PHYS_HISTORY;
use grimsel_symcc::encoder::bapa_distinct::{
    BapaBasicClass, BapaDistinctPlan, BapaEncodedMeta, BapaKeySort, BapaMaterializedResult,
    BapaNamedKey, BapaNamedKeyVars, BapaVennPoolVars, analyze_bapa_distinct_leaves_with_mirror,
    materialize_bapa_events,
};
use grimsel_symcc::encoder::clock_monitor::{
    Bound, ClockMonitorReject, DbmCloseOutcome, IntDbm, MonitorSearchConfig, MonitorSearchResult,
    check_monitor_reachability, compile_conditions_to_monitor,
};
use grimsel_symcc::encoder::parikh::{
    ParikhAutomaton, ParikhEdge, ParikhTrailResult, reconstruct_eulerian_trail_with_options,
    stratify_by_buckets, validate_parikh_automaton,
};
use grimsel_symcc::encoder::tier2::Tier2Bucket;
use grimsel_symcc::encoder::{EventUniverse, SymEventSlot};
use grimsel_symcc::sexpr::parse_single_sexpr;
use grimsel_symcc::{
    AnalysisConfig, BoundCertificate, BucketAgeRange, CheckOutcome, ClockDiscipline,
    ComparisonKind, ComparisonReport, CompiledDogwoodBundle, DecidableFragment, DecisionKind,
    DecisionMode, DeploymentSchedule, EngineMode, EnvComparisonOutcome, MirrorMode, ProofScope,
    ProviderModelTier, QueryDomain, RequestEnvSummary, SideReplayVerdict, TierLevel, TraceWitness,
    WitnessStatus, apply_decision_mode, check_always_denies, check_disjoint, check_equivalent,
    check_implies, classify_bundle, classify_bundles_pair, map_to_greenlight_verdict,
};

const TEST_SOLVER_TIMEOUT_MS: u64 = 30_000;

fn test_cfg() -> AnalysisConfig {
    AnalysisConfig {
        solver_timeout_ms: TEST_SOLVER_TIMEOUT_MS,
        ..AnalysisConfig::default()
    }
}

fn compile_inline(
    schema_src: &str,
    events_src: &str,
    policy_src: &str,
    providers_json: Option<&str>,
    cfg: &AnalysisConfig,
) -> CompiledDogwoodBundle {
    let pol = PolicySchema::from_cedarschema_str(schema_src)
        .unwrap_or_else(|e| panic!("PolicySchema parse failed: {e}\n{schema_src}"));
    let mut b = ServiceSchema::builder().event_schema_str(events_src);
    if let Some(raw) = providers_json {
        let decls = ProviderDeclarations::from_json(raw)
            .unwrap_or_else(|e| panic!("ProviderDeclarations parse failed: {e}\n{raw}"));
        b = b.providers(decls);
    }
    let svc = b
        .build()
        .unwrap_or_else(|e| panic!("ServiceSchema build failed: {e}\n{events_src}"));
    CompiledDogwoodBundle::from_source(policy_src, &svc, &pol, cfg)
        .unwrap_or_else(|e| panic!("Bundle compile failed: {e}\n{policy_src}"))
}

fn empty_bapa_meta(plan: &BapaDistinctPlan, ts_var: &str) -> BapaEncodedMeta {
    let current_slot = SymEventSlot {
        sig_var: "cur_sig".to_string(),
        fixed_sig: Some(0),
        fields: BTreeMap::new(),
        typed_fields: BTreeMap::new(),
    };
    BapaEncodedMeta {
        plan: plan.clone(),
        current_ts_var: ts_var.to_string(),
        current_slot,
        cur_key_query_var: None,
        cur_key_active_var: "bapa_cur_kact".to_string(),
        named_key_vars: Vec::new(),
        venn_pools: Vec::new(),
        unkeyed_mult_vars: BTreeMap::new(),
        template_slots: BTreeMap::new(),
        template_slots_by_key_pres: BTreeMap::new(),
        bucket_total_vars: BTreeMap::new(),
        total_history_var: "bapa_total_hist".to_string(),
    }
}

fn sample_env_summary() -> RequestEnvSummary {
    RequestEnvSummary {
        principal: "Audit::Agent".to_string(),
        action: r#"Audit::Action::"Read""#.to_string(),
        resource: "Audit::Doc".to_string(),
    }
}

fn make_static_chain_dim(key: &str, family: AxisFamily) -> TemporalLattice {
    let bool_var = |name: &str| {
        Term::Var(TermVar {
            id: name.into(),
            ty: TermType::Bool,
        })
    };
    let nodes = vec![
        LatticeNode {
            id: 0,
            label: TOP_LABEL.to_string(),
            cedar_expr: None,
            parent: None,
            children: vec![1],
        },
        LatticeNode {
            id: 1,
            label: "outer".to_string(),
            cedar_expr: Some(format!("{key} == \"outer\"")),
            parent: Some(0),
            children: vec![],
        },
    ];
    let compiled_terms = vec![
        None,
        Some(CompiledPredicateTerm::new(1, bool_var(&format!("{key}_1")))),
    ];
    TemporalLattice {
        key: key.to_string(),
        family,
        kind: TemporalLatticeKind::CidrTree,
        priority: DimPriority::High,
        nodes,
        compiled_terms,
    }
}

fn verified_allow_witness() -> TraceWitness {
    TraceWitness {
        status: WitnessStatus::VerifiedReplay,
        schedule: DeploymentSchedule::ColdStart,
        events: Vec::new(),
        entities: Vec::new(),
        provider_observations: BTreeMap::new(),
        verdicts: vec![SideReplayVerdict {
            label: "policy".to_string(),
            decision: DecisionKind::Allow,
            determining_rules: vec!["policy0".to_string()],
            errors: Vec::new(),
            ingested_mask: Vec::new(),
        }],
    }
}

// ===========================================================================
// Part A: 14 Signed-Off Pre-Release Soundness Audit Findings (audit_01..14)
// ===========================================================================

/// Audit #01: Under `MirrorMode::Strict`, two summed `Long` fields pinned to the same
/// request source share an equality constraint inside a cell, refuting the product-of-
/// projections ConvexBox assumption; the classifier must fall back to `IntegerCone`
/// while preserving `ConvexBox` when sources are independent or mirroring is `Unchecked`.
#[test]
fn audit_01_strict_same_mirror_source_sum_fields_reject_convex_box() {
    let schema_src = r#"
        namespace Audit01 {
            entity Agent;
            entity Gateway;
            action "Transfer" appliesTo {
                principal: [Agent],
                resource: [Gateway],
                context: { input: { x: Long, y: Long } },
            };
        }
    "#;
    let two_sum_pol = r#"
        permit(principal is Audit01::Agent, action == Audit01::Action::"Transfer", resource is Audit01::Gateway)
        when temporal {
            sum_within(va, 1h, Audit01::Action::"Transfer"::request{ a: va }) >= 1
            && sum_within(vb, 1h, Audit01::Action::"Transfer"::request{ b: vb }) >= 1
        };
    "#;
    let events_shared = r#"max_window = 24h
        decision event <A>::request {
            ...inputs(A),
            pin a: Long = context.input.x,
            pin b: Long = context.input.x,
        }
    "#;
    let events_disjoint = r#"max_window = 24h
        decision event <A>::request {
            ...inputs(A),
            pin a: Long = context.input.x,
            pin b: Long = context.input.y,
        }
    "#;

    let strict_cfg = test_cfg();
    let unchecked_cfg = AnalysisConfig {
        mirror: MirrorMode::Unchecked,
        ..test_cfg()
    };

    let b_shared = compile_inline(schema_src, events_shared, two_sum_pol, None, &strict_cfg);
    let cert_shared_strict = classify_bundle(&b_shared, &strict_cfg).expect("classify shared");
    assert_eq!(cert_shared_strict.tier, TierLevel::Tier2ExactDecidable);
    assert!(
        matches!(
            cert_shared_strict.bound_certificate,
            Some(BoundCertificate::IntegerCone { .. })
        ),
        "Strict same-source sum fields must fall back to IntegerCone, got: {:?}",
        cert_shared_strict.bound_certificate
    );

    let b_disjoint = compile_inline(schema_src, events_disjoint, two_sum_pol, None, &strict_cfg);
    let cert_disjoint_strict =
        classify_bundle(&b_disjoint, &strict_cfg).expect("classify disjoint");
    assert!(
        matches!(
            cert_disjoint_strict.bound_certificate,
            Some(BoundCertificate::ConvexBox { .. })
        ),
        "Independent pin sources under Strict must retain ConvexBox, got: {:?}",
        cert_disjoint_strict.bound_certificate
    );

    let b_shared_unch =
        compile_inline(schema_src, events_shared, two_sum_pol, None, &unchecked_cfg);
    let cert_shared_unch =
        classify_bundle(&b_shared_unch, &unchecked_cfg).expect("classify unchecked");
    assert!(
        matches!(
            cert_shared_unch.bound_certificate,
            Some(BoundCertificate::ConvexBox { .. })
        ),
        "MirrorMode::Unchecked removes cross-field mirror coupling, expected ConvexBox, got: {:?}",
        cert_shared_unch.bound_certificate
    );
}

/// Audit #02: `materialize_bapa_events` must reject missing, negative, or malformed
/// multiplicities/selectors and must require `val_query_var` for active canonical named
/// keys even at zero multiplicity whenever an anonymous Venn pool is active (preventing
/// `avoid_keys` collisions).
#[test]
fn audit_02_bapa_materialization_rejects_missing_malformed_and_alias_keys() {
    let plan = BapaDistinctPlan {
        key_sort: BapaKeySort::String,
        buckets: vec![Tier2Bucket::AgeRange(BucketAgeRange {
            min_age: 0,
            max_age: 60,
        })],
        clock: ClockDiscipline::Nondecreasing,
        named_keys: Vec::new(),
        key_field_by_sig: BTreeMap::new(),
        non_key_atoms_by_sig: BTreeMap::new(),
        basic_classes: vec![BapaBasicClass {
            id: 0,
            bucket_idx: 0,
            sig_idx: 0,
            non_key_pred_bits: 0,
            has_key_field: false,
            key_field_optional: false,
        }],
        distinct_agg_count: 1,
        event_count_agg_count: 0,
        formerly_count: 0,
    };

    // Helper: assert `InvalidModel(msg)` carries the exact targeted error substring.
    let assert_invalid_contains =
        |res: BapaMaterializedResult, expected: &[&str], label: &str| match res {
            BapaMaterializedResult::InvalidModel(msg) => {
                for pat in expected {
                    assert!(
                        msg.contains(pat),
                        "{label}: expected InvalidModel containing `{pat}`, got: {msg}"
                    );
                }
            }
            other => panic!("{label}: expected InvalidModel, got: {other:?}"),
        };

    // 1. Unkeyed multiplicity: keep `bapa_cur_kact` valid while isolating ONLY `m`.
    let mut meta = empty_bapa_meta(&plan, "ts");
    meta.unkeyed_mult_vars.insert(0, "m".to_string());
    // Positive controls: m=0 -> 0 events, m=2 -> 2 events.
    assert_eq!(
        materialize_bapa_events(
            &meta,
            &BTreeMap::from([
                ("m".to_string(), "0".to_string()),
                ("bapa_cur_kact".to_string(), "false".to_string()),
            ]),
            100,
            4
        ),
        BapaMaterializedResult::Events(Vec::new())
    );
    match materialize_bapa_events(
        &meta,
        &BTreeMap::from([
            ("m".to_string(), "2".to_string()),
            ("bapa_cur_kact".to_string(), "false".to_string()),
        ]),
        100,
        4,
    ) {
        BapaMaterializedResult::Events(evs) => assert_eq!(evs.len(), 2),
        other => panic!("valid m=2 must materialize 2 events, got: {other:?}"),
    }
    // Missing `m` alone (with `bapa_cur_kact` present).
    assert_invalid_contains(
        materialize_bapa_events(
            &meta,
            &BTreeMap::from([("bapa_cur_kact".to_string(), "false".to_string())]),
            100,
            4,
        ),
        &["missing integer field", "`m`"],
        "missing unkeyed multiplicity `m`",
    );
    // Missing `bapa_cur_kact` alone (with `m` present).
    assert_invalid_contains(
        materialize_bapa_events(
            &meta,
            &BTreeMap::from([("m".to_string(), "0".to_string())]),
            100,
            4,
        ),
        &["missing boolean field", "`bapa_cur_kact`"],
        "missing cur_key_active `bapa_cur_kact`",
    );
    // Malformed `m` alone (with `bapa_cur_kact` valid).
    for (bad, expect_pat) in [
        ("(- 1)", "negative or invalid"),
        ("-1", "not a non-negative integer"),
        ("not_an_int", "not a non-negative integer"),
        ("true", "not a non-negative integer"),
        (
            "340282366920938463463374607431768211456",
            "exceeds u128 range",
        ),
    ] {
        assert_invalid_contains(
            materialize_bapa_events(
                &meta,
                &BTreeMap::from([
                    ("m".to_string(), bad.to_string()),
                    ("bapa_cur_kact".to_string(), "false".to_string()),
                ]),
                100,
                4,
            ),
            &["`m`", expect_pat],
            &format!("malformed multiplicity m={bad}"),
        );
    }

    // 2. Named-key canonical selector & value decoding: isolate ONE field per negative case,
    //    paired with a valid positive materialization.
    let mut nk_meta = empty_bapa_meta(&plan, "ts");
    nk_meta.named_key_vars.push(BapaNamedKeyVars {
        key_idx: 0,
        key: BapaNamedKey::ContextPath(vec!["user".to_string()]),
        canon_var: "nk_canon".to_string(),
        val_query_var: Some("nk_q".to_string()),
        class_mult_vars: BTreeMap::from([(0, "nk_m".to_string())]),
        class_present_vars: BTreeMap::new(),
    });
    match materialize_bapa_events(
        &nk_meta,
        &BTreeMap::from([
            ("nk_canon".to_string(), "true".to_string()),
            ("nk_m".to_string(), "1".to_string()),
            ("nk_q".to_string(), "\"alice\"".to_string()),
            ("bapa_cur_kact".to_string(), "false".to_string()),
        ]),
        100,
        4,
    ) {
        BapaMaterializedResult::Events(evs) => {
            assert_eq!(evs.len(), 1);
            assert_eq!(evs[0].key_value, "alice");
        }
        other => panic!("valid named-key model must materialize alice, got: {other:?}"),
    }
    assert_invalid_contains(
        materialize_bapa_events(
            &nk_meta,
            &BTreeMap::from([
                ("nk_canon".to_string(), "maybe".to_string()),
                ("nk_m".to_string(), "1".to_string()),
                ("nk_q".to_string(), "\"alice\"".to_string()),
                ("bapa_cur_kact".to_string(), "false".to_string()),
            ]),
            100,
            4,
        ),
        &["boolean field", "`nk_canon`"],
        "malformed nk_canon",
    );
    assert_invalid_contains(
        materialize_bapa_events(
            &nk_meta,
            &BTreeMap::from([
                ("nk_canon".to_string(), "true".to_string()),
                ("nk_m".to_string(), "1".to_string()),
                ("bapa_cur_kact".to_string(), "false".to_string()),
            ]),
            100,
            4,
        ),
        &["active named key", "nk_q"],
        "missing nk_q for positive named-key multiplicity",
    );

    // 3. Active Venn pool selector `cur_sel` + current-step key `cur_q`: isolate each field
    //    and verify positive materialization reuses the current-step key when `cur_sel=true`.
    let mut pool_meta = empty_bapa_meta(&plan, "ts");
    pool_meta.cur_key_query_var = Some("cur_q".to_string());
    pool_meta.venn_pools.push(BapaVennPoolVars {
        mask: 0b1,
        distinct_var: "np".to_string(),
        class_mult_vars: BTreeMap::from([(0, "mp".to_string())]),
        cur_in_pool_var: Some("cur_sel".to_string()),
        entity_ty: None,
    });
    match materialize_bapa_events(
        &pool_meta,
        &BTreeMap::from([
            ("np".to_string(), "1".to_string()),
            ("mp".to_string(), "1".to_string()),
            ("cur_sel".to_string(), "true".to_string()),
            ("bapa_cur_kact".to_string(), "true".to_string()),
            ("cur_q".to_string(), "\"carol\"".to_string()),
        ]),
        100,
        4,
    ) {
        BapaMaterializedResult::Events(evs) => {
            assert_eq!(evs.len(), 1);
            assert_eq!(evs[0].key_value, "carol");
        }
        other => panic!("valid cur_sel=true Venn pool must reuse cur_q, got: {other:?}"),
    }
    assert_invalid_contains(
        materialize_bapa_events(
            &pool_meta,
            &BTreeMap::from([
                ("np".to_string(), "1".to_string()),
                ("mp".to_string(), "1".to_string()),
                ("bapa_cur_kact".to_string(), "false".to_string()),
            ]),
            100,
            4,
        ),
        &["missing boolean field", "`cur_sel`"],
        "missing cur_sel on active Venn pool",
    );
    assert_invalid_contains(
        materialize_bapa_events(
            &pool_meta,
            &BTreeMap::from([
                ("np".to_string(), "1".to_string()),
                ("mp".to_string(), "1".to_string()),
                ("cur_sel".to_string(), "true".to_string()),
                ("bapa_cur_kact".to_string(), "true".to_string()),
            ]),
            100,
            4,
        ),
        &["missing current-step key value", "`cur_q`"],
        "missing cur_q when bapa_cur_kact=true",
    );

    // 4. Active canonical named key with zero multiplicity + active anonymous Venn pool
    //    must require `val_query_var` so `AnonKeyGen` cannot alias the excluded named key.
    //    All unrelated fields (`bapa_cur_kact`) are supplied; only `nk_q` is omitted.
    let mut alias_meta = empty_bapa_meta(&plan, "ts");
    alias_meta.named_key_vars.push(BapaNamedKeyVars {
        key_idx: 0,
        key: BapaNamedKey::ContextPath(vec!["excluded_id".to_string()]),
        canon_var: "nk_canon".to_string(),
        val_query_var: Some("nk_q".to_string()),
        class_mult_vars: BTreeMap::from([(0, "nk_m".to_string())]),
        class_present_vars: BTreeMap::new(),
    });
    alias_meta.venn_pools.push(BapaVennPoolVars {
        mask: 0b1,
        distinct_var: "np".to_string(),
        class_mult_vars: BTreeMap::from([(0, "mp".to_string())]),
        cur_in_pool_var: None,
        entity_ty: None,
    });
    assert_invalid_contains(
        materialize_bapa_events(
            &alias_meta,
            &BTreeMap::from([
                ("nk_canon".to_string(), "true".to_string()),
                ("nk_m".to_string(), "0".to_string()),
                ("np".to_string(), "1".to_string()),
                ("mp".to_string(), "1".to_string()),
                ("bapa_cur_kact".to_string(), "false".to_string()),
            ]),
            100,
            4,
        ),
        &["active named key", "nk_q"],
        "missing nk_q for zero-multiplicity canonical named key with active Venn pool",
    );
    // Positive companion: supplying `nk_q = "__dw_bapa_0"` succeeds and forces AnonKeyGen
    // to skip the excluded key so the materialized anonymous key does NOT alias it.
    match materialize_bapa_events(
        &alias_meta,
        &BTreeMap::from([
            ("nk_canon".to_string(), "true".to_string()),
            ("nk_m".to_string(), "0".to_string()),
            ("nk_q".to_string(), "\"__dw_bapa_0\"".to_string()),
            ("np".to_string(), "1".to_string()),
            ("mp".to_string(), "1".to_string()),
            ("bapa_cur_kact".to_string(), "false".to_string()),
        ]),
        100,
        4,
    ) {
        BapaMaterializedResult::Events(evs) => {
            assert_eq!(evs.len(), 1);
            assert_ne!(
                evs[0].key_value, "__dw_bapa_0",
                "anonymous Venn key must avoid zero-multiplicity canonical named key"
            );
        }
        other => panic!("valid zero-multiplicity named key + active Venn pool failed: {other:?}"),
    }
}

/// Audit #03: Dual BAPA comparison where a non-key field (`badge`) is optional on LHS
/// (`d == 2`) and required on RHS (`d == 1`) must split side-admission uniformity rather
/// than collapsing both sides into one pool; `check_disjoint` must find a `VerifiedReplay`
/// counterexample witnessing counts `(2, 1)` instead of issuing a false `Proved`.
#[tokio::test]
async fn audit_03_dual_bapa_side_admission_uniformity_prevents_false_disjoint() {
    let schema_lhs = r#"
        namespace Audit03 {
            entity Agent;
            entity Gateway;
            action "Approve" appliesTo {
                principal: [Agent],
                resource: [Gateway],
                context: { input: { approver: String, badge?: String } },
            };
            action "Release" appliesTo {
                principal: [Agent],
                resource: [Gateway],
                context: { input: {} },
            };
        }
    "#;
    let schema_rhs = r#"
        namespace Audit03 {
            entity Agent;
            entity Gateway;
            action "Approve" appliesTo {
                principal: [Agent],
                resource: [Gateway],
                context: { input: { approver: String, badge: String } },
            };
            action "Release" appliesTo {
                principal: [Agent],
                resource: [Gateway],
                context: { input: {} },
            };
        }
    "#;
    let events = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
        event <A>::notice { ...inputs(A), }
    "#;
    let pol_lhs = r#"
        permit(principal is Audit03::Agent, action == Audit03::Action::"Release", resource is Audit03::Gateway)
        when temporal {
            exists (d: Long). (
                (count_distinct_within(u, 1h, Audit03::Action::"Approve"::notice{ input.approver: u })) == d
                && d == 2
            )
        };
    "#;
    let pol_rhs = r#"
        permit(principal is Audit03::Agent, action == Audit03::Action::"Release", resource is Audit03::Gateway)
        when temporal {
            exists (d: Long). (
                (count_distinct_within(u, 1h, Audit03::Action::"Approve"::notice{ input.approver: u })) == d
                && d == 1
            )
        };
    "#;
    let cfg = test_cfg();
    let b_lhs = compile_inline(schema_lhs, events, pol_lhs, None, &cfg);
    let b_rhs = compile_inline(schema_rhs, events, pol_rhs, None, &cfg);

    let rep = check_disjoint(&b_lhs, &b_rhs, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("dual BAPA check_disjoint");
    assert!(
        !rep.passed,
        "Asymmetric historical requiredness (badge? vs badge) admits overlap (2,1); disjoint must NOT pass: {rep}"
    );
    let has_verified_ce = rep.env_outcomes.iter().any(|e| {
        matches!(
            &e.outcome,
            CheckOutcome::Counterexample { witness } if witness.status == WitnessStatus::VerifiedReplay
        )
    });
    assert!(
        has_verified_ce,
        "Expected VerifiedReplay counterexample for (2,1) overlap: {rep}"
    );

    // Also verify pin-uniformity check under Strict vs Unchecked on differing `side_pins`.
    let schema_pin = r#"
        namespace Audit03P {
            entity Agent;
            entity Gateway;
            action "Approve" appliesTo {
                principal: [Agent],
                resource: [Gateway],
                context: { input: { approver: String, x: Long } },
            };
            action "Release" appliesTo {
                principal: [Agent],
                resource: [Gateway],
                context: { input: { x: Long } },
            };
        }
    "#;
    let pol_pin = r#"
        permit(principal is Audit03P::Agent, action == Audit03P::Action::"Release", resource is Audit03P::Gateway)
        when temporal {
            exists (d: Long). (
                (count_distinct_within(u, 1h, Audit03P::Action::"Approve"::notice{ input.approver: u })) == d
                && d >= 2
            )
        };
    "#;
    let events_pin = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
        event <A>::notice { ...inputs(A), pin tag: Long = context.input.x, }
    "#;
    let events_nopin = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
        event <A>::notice { ...inputs(A), tag: Long, }
    "#;
    let b_pin = compile_inline(schema_pin, events_pin, pol_pin, None, &cfg);
    let b_nopin = compile_inline(schema_pin, events_nopin, pol_pin, None, &cfg);
    let rel_env = b_pin
        .envs()
        .iter()
        .find(|e| e.env_summary().action.contains("Release"))
        .expect("Release env")
        .env();
    let u = EventUniverse::build(&[&b_pin, &b_nopin], rel_env);
    let mut leaves = Vec::new();
    leaves.extend_from_slice(b_pin.executable_leaves());
    leaves.extend_from_slice(b_nopin.executable_leaves());
    // Differing pin on `tag` must split into a `FieldPresent` atom under `Strict` (not merge
    // silently), and must reject if `tag` is absent from `universe.tracked_fields`.
    let plan_strict =
        analyze_bapa_distinct_leaves_with_mirror(&leaves, &u, cfg.clock, MirrorMode::Strict)
            .expect("tracked differing pin should split via FieldPresent atom under Strict");
    assert!(
        plan_strict
            .non_key_atoms_by_sig
            .values()
            .flatten()
            .any(|a| format!("{a:?}").contains("FieldPresent") && format!("{a:?}").contains("tag")),
        "Expected FieldPresent split atom for differing pin `tag`, got: {:?}",
        plan_strict.non_key_atoms_by_sig
    );
    let mut u_untracked = u;
    u_untracked.tracked_fields.remove(&vec!["tag".to_string()]);
    let plan_untracked = analyze_bapa_distinct_leaves_with_mirror(
        &leaves,
        &u_untracked,
        cfg.clock,
        MirrorMode::Strict,
    );
    assert!(
        plan_untracked.is_none(),
        "Untracked differing side_pins must be conservatively rejected"
    );
}

/// Audit #04: Lowering `max_phys_history` (e.g., to `0`) restricts the proof below the
/// machine-wide default `2^62 - 1`. It must mark `is_phys_history_restricted()`, fail
/// `is_unbounded_global_proof()`, produce `Inconclusive` in `map_to_greenlight_verdict`
/// (universal & existential), fail `ComparisonReport::passed`, reject `export_ceiling`,
/// and emit a non-clean warning in `check_data_perimeter`.
#[tokio::test]
async fn audit_04_zero_phys_history_cap_verdict_mapping_and_global_gates() {
    let default_cfg = AnalysisConfig::default();
    assert_eq!(default_cfg.tier2.max_phys_history, DEFAULT_MAX_PHYS_HISTORY);

    let schema_src = r#"
        namespace Audit04 {
            entity Agent = { org: String };
            entity Gateway = { owner: String };
            action "Approve" appliesTo {
                principal: [Agent],
                resource: [Gateway],
                context: { input: { approver: String } },
            };
            action "Release" appliesTo {
                principal: [Agent],
                resource: [Gateway],
                context: { input: {} },
            };
        }
    "#;
    let events = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
        event <A>::notice { ...inputs(A), }
    "#;
    let pol_src = r#"
        permit(principal is Audit04::Agent, action == Audit04::Action::"Release", resource is Audit04::Gateway)
        when temporal {
            exists (d: Long). (
                (count_distinct_within(u, 1h, Audit04::Action::"Approve"::notice{ input.approver: u })) == d
                && d >= 2
            )
        };
    "#;

    let mut zero_cap_cfg = test_cfg();
    zero_cap_cfg.tier2.max_phys_history = 0;

    let bundle = compile_inline(schema_src, events, pol_src, None, &zero_cap_cfg);
    let outcome = check_always_denies(&bundle, &zero_cap_cfg)
        .await
        .expect("check_always_denies with max_phys_history=0");
    match &outcome {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.max_phys_history, Some(0));
            assert!(scope.is_phys_history_restricted());
            assert!(!scope.is_unbounded_global_proof());
        }
        other => panic!("Expected restricted Proved under max_phys_history=0, got: {other:?}"),
    }

    // Both universal and existential Greenlight verdicts must downgrade to Inconclusive.
    assert_eq!(
        map_to_greenlight_verdict(&outcome, false, false, false),
        GreenlightVerdict::Inconclusive
    );
    assert_eq!(
        map_to_greenlight_verdict(&outcome, true, false, false),
        GreenlightVerdict::Inconclusive
    );

    // ComparisonReport must never mark a restricted proof as passed.
    let cmp = ComparisonReport::from_env_outcomes(
        ComparisonKind::Implies,
        vec![EnvComparisonOutcome {
            env: sample_env_summary(),
            outcome: outcome.clone(),
        }],
    );
    assert!(!cmp.passed);
    assert!(cmp.inconclusive);

    // SA summary + ceiling export must reject restricted max_phys_history.
    let sa_res = summarize_access(
        &bundle,
        SigmaKind::May,
        &AccessSummaryBudget::default(),
        &zero_cap_cfg,
    )
    .await
    .expect("summarize_access under max_phys_history=0");
    assert!(
        export_ceiling(&sa_res).is_err(),
        "export_ceiling must reject summaries proved under max_phys_history=0"
    );

    // Perimeter check must refuse a clean verdict under restricted max_phys_history.
    let perim = PerimeterConfig {
        identity: IdentityPerimeter {
            trusted_orgs: vec!["acme".into()],
            trusted_org_attr: Some("org".into()),
            ..Default::default()
        },
        resource: ResourcePerimeter {
            trusted_owners: vec!["acme".into()],
            ..Default::default()
        },
        network: NetworkPerimeter::default(),
        flow: FlowPerimeter::default(),
        expected_isolation_keys: Vec::new(),
        quota_rules: Vec::new(),
        static_exemptions: Vec::new(),
        registry: None,
    };
    let perim_rep = check_data_perimeter(&bundle, &perim, &zero_cap_cfg)
        .await
        .expect("check_data_perimeter");
    assert!(
        !perim_rep.clean,
        "Perimeter report must not be clean when max_phys_history=0 restricts proofs"
    );
}

/// Audit #05: Clock-monitor DBM closure must distinguish `ArithmeticOverflow` from
/// `Empty` without mutating or marking empty a satisfiable DBM, while still detecting
/// negative cycles with precedence.
#[test]
fn audit_05_clock_monitor_dbm_overflow_distinct_from_emptiness() {
    let mut dbm = IntDbm::unconstrained(2);
    dbm.set(0, 1, Bound::finite(Bound::MAX_FINITE));
    dbm.set(1, 2, Bound::finite(Bound::MAX_FINITE));
    assert_eq!(dbm.try_close(), DbmCloseOutcome::ArithmeticOverflow);
    assert!(!dbm.is_empty());
    assert_eq!(dbm.get(0, 2), Bound::INF);
    assert!(!dbm.close());
    assert!(!dbm.is_empty());

    // Exact boundary overflow at MAX_FINITE + 1 and MIN_FINITE - 1.
    let mut hi_edge = IntDbm::unconstrained(2);
    hi_edge.set(0, 1, Bound::finite(Bound::MAX_FINITE));
    hi_edge.set(1, 2, Bound::finite(1));
    assert_eq!(hi_edge.try_close(), DbmCloseOutcome::ArithmeticOverflow);
    assert!(!hi_edge.is_empty());

    // Redundant overflowing path with tighter existing finite bound still closes cleanly.
    let mut redundant = IntDbm::unconstrained(2);
    redundant.set(0, 1, Bound::finite(Bound::MAX_FINITE));
    redundant.set(1, 2, Bound::finite(Bound::MAX_FINITE));
    redundant.set(0, 2, Bound::finite(10));
    assert_eq!(redundant.try_close(), DbmCloseOutcome::Closed);
    assert_eq!(redundant.get(0, 2), Bound::finite(10));

    // Negative cycle takes precedence over an unrelated overflowing path.
    let mut neg_and_ovf = IntDbm::unconstrained(3);
    neg_and_ovf.set(0, 1, Bound::finite(Bound::MAX_FINITE));
    neg_and_ovf.set(1, 2, Bound::finite(Bound::MAX_FINITE));
    neg_and_ovf.set(2, 3, Bound::finite(-1));
    neg_and_ovf.set(3, 2, Bound::finite(-1));
    assert_eq!(neg_and_ovf.try_close(), DbmCloseOutcome::Empty);
    assert!(neg_and_ovf.is_empty());

    // Incremental `constrain_diff` and `delay_interval` preserve non-emptiness on overflow.
    let mut cd = IntDbm::unconstrained(2);
    assert!(cd.constrain_diff(0, 1, Bound::MAX_FINITE));
    assert!(!cd.constrain_diff(1, 2, Bound::MAX_FINITE));
    assert!(!cd.is_empty());
}

/// Audit #06: Missing `proof_scope: None` must NOT pass the exact zero-query projection
/// gate or non-syntactic-TOP ceiling export; only an unrestricted syntactic TOP
/// `BudgetCappedOverApprox` cube is accepted with `proof_scope: None`.
#[test]
fn audit_06_missing_proof_scope_blocks_exact_projection_and_non_top_ceiling() {
    let static_dims = [make_static_chain_dim("principal", AxisFamily::Principal)];
    let env = sample_env_summary();
    let cfg = test_cfg();
    let mut unbounded_scope = ProofScope::from_config(
        &cfg,
        ProviderModelTier::None,
        TierLevel::Tier2ExactDecidable,
    );
    unbounded_scope.bound_certificate = Some(BoundCertificate::ExistsCountFinite {
        bucket_count: 1,
        feature_count: 1,
        full_slots_j: 2,
    });
    assert!(unbounded_scope.is_unbounded_global_proof());

    let cube = SummaryCube {
        static_predicates: BTreeMap::from([
            ("action".to_string(), env.action.clone()),
            ("principal".to_string(), "outer".to_string()),
        ]),
        static_cedar_exprs: BTreeMap::from([(
            "principal".to_string(),
            "principal == \"outer\"".to_string(),
        )]),
        temporal_predicates: BTreeMap::from([("t0".to_string(), "within 1h".to_string())]),
        status: CubeStatus::VerifiedIrreducible,
        semantically_minimal: true,
        witnesses: vec![verified_allow_witness()],
        note: None,
    };

    let cond_with_scope = AccessSummaryResult {
        env: env.clone(),
        sigma_kind: SigmaKind::Cond,
        dimensions: vec!["principal".to_string(), "t0".to_string()],
        cubes: vec![cube],
        queries_used: 2,
        truncated: false,
        global_minimality_certified: true,
        proof_scope: Some(unbounded_scope),
        single_parent_axioms: Vec::new(),
        required_entity_attr_has_tests: Vec::new(),
        minimality_cert: Some(MinimalityCertificate::from_outcome(
            MinimalityMode::Domain,
            true,
            true,
        )),
    };
    let ok_proj = project_cond_to_may(&cond_with_scope, &static_dims);
    assert!(ok_proj.exact_zero_query);
    assert!(ok_proj.result.global_minimality_certified);

    let cond_missing_scope = AccessSummaryResult {
        proof_scope: None,
        ..cond_with_scope
    };
    let bad_proj = project_cond_to_may(&cond_missing_scope, &static_dims);
    assert!(!bad_proj.exact_zero_query);
    assert!(!bad_proj.result.global_minimality_certified);
    assert_eq!(bad_proj.result.cubes[0].status, CubeStatus::May);
    assert!(
        export_static_projection_ceiling(&[cond_missing_scope]).is_err(),
        "export_static_projection_ceiling must reject non-TOP summary with proof_scope=None"
    );

    // Unrestricted syntactic TOP `BudgetCappedOverApprox` with `proof_scope: None` IS allowed.
    let syntactic_top = AccessSummaryResult {
        env: env.clone(),
        sigma_kind: SigmaKind::May,
        dimensions: Vec::new(),
        cubes: vec![SummaryCube {
            static_predicates: BTreeMap::from([("action".to_string(), env.action)]),
            static_cedar_exprs: BTreeMap::new(),
            temporal_predicates: BTreeMap::new(),
            status: CubeStatus::BudgetCappedOverApprox,
            semantically_minimal: false,
            witnesses: Vec::new(),
            note: None,
        }],
        queries_used: 0,
        truncated: true,
        global_minimality_certified: false,
        proof_scope: None,
        single_parent_axioms: Vec::new(),
        required_entity_attr_has_tests: Vec::new(),
        minimality_cert: None,
    };
    let top_src = export_ceiling(&[syntactic_top]).expect("syntactic TOP ceiling allowed");
    assert!(top_src.contains("syntactic-top"));
}

/// Audit #07: Schema-required entity attribute `has` tests (`!(principal has level)`) are
/// unsatisfiable in `TypedImageDomain` yet allow on bare/empty entity stores. The summary
/// must record `required_entity_attr_has_tests`, reject `require_partial_store_soundness`,
/// and annotate default exports with `DOMAIN-NOTE (TypedImageDomain only)`.
#[tokio::test]
async fn audit_07_required_entity_attr_has_partial_store_ceiling_gate() {
    let schema_src = r#"
        namespace Audit07 {
            entity User = { level: Long };
            entity Doc;
            action "Read" appliesTo { principal: [User], resource: [Doc], context: { input: {} } };
        }
    "#;
    let events = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
    "#;
    let pol_src = r#"
        permit(principal is Audit07::User, action == Audit07::Action::"Read", resource is Audit07::Doc)
        when { !(principal has level) };
    "#;
    let cfg = test_cfg();
    let bundle = compile_inline(schema_src, events, pol_src, None, &cfg);

    // Confirm native runtime allows a bare-scope entity without errors.
    let bare_ev = Event::builder_for(&["Audit07", "Action"], "Read", "request")
        .timestamp(1)
        .principal_for("Audit07::User", "bare_u")
        .resource_for("Audit07::Doc", "d1")
        .request_context_field("input", Value::Object(BTreeMap::new()))
        .logged_field("input", Value::Object(BTreeMap::new()))
        .build();
    let mut az = DogwoodAuthorizer::builder(bundle.lowered().clone())
        .mirror_rule(cfg.mirror.as_mirror_rule())
        .build()
        .expect("authorizer");
    let resp = az
        .submit(&bare_ev)
        .expect("conforms")
        .expect("decision response");
    let (dec, errs) = apply_decision_mode(&resp, cfg.decision_mode);
    assert!(errs.is_empty());
    assert_eq!(dec, DecisionKind::Allow);

    let summaries = summarize_access(
        &bundle,
        SigmaKind::May,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("summarize_access");
    assert_eq!(summaries.len(), 1);
    assert!(summaries[0].cubes.is_empty());
    assert!(
        !summaries[0].required_entity_attr_has_tests.is_empty(),
        "Summary must record schema-required entity attribute `has` tests"
    );

    assert!(
        export_ceiling_with_options(
            &summaries,
            None,
            CeilingExportOptions {
                project_temporal: false,
                allow_single_parent_axioms: false,
                require_partial_store_soundness: true,
            },
        )
        .is_err(),
        "require_partial_store_soundness=true must refuse export"
    );

    let default_ceil = export_ceiling(&summaries).expect("default export with DOMAIN-NOTE");
    assert!(default_ceil.contains("DOMAIN-NOTE (TypedImageDomain only)"));
}

/// Audit #08: `parse_single_sexpr` must reject trailing unconsumed tokens (`() )`, `() (x)`)
/// while accepting trailing whitespace and `;` line comments.
#[test]
fn audit_08_single_sexpr_parser_rejects_trailing_unconsumed_tokens() {
    assert!(parse_single_sexpr("()").is_ok());
    assert!(parse_single_sexpr("()   \n  ; trailing comment\n").is_ok());
    assert!(
        parse_single_sexpr("() )").is_err(),
        "malformed trailing paren must fail"
    );
    assert!(
        parse_single_sexpr("() (x)").is_err(),
        "second trailing s-expression must fail"
    );
    assert!(
        parse_single_sexpr("sat unsat").is_err(),
        "two atoms must fail single-sexpr parse"
    );
}

/// Audit #09: `stratify_by_buckets` must check `num_base_states * r` for overflow and
/// return a structured error rather than wrapping or panicking.
#[test]
fn audit_09_parikh_bucket_stratification_prevents_state_cardinality_wrap() {
    let buckets = [
        BucketAgeRange {
            min_age: 0,
            max_age: 0,
        },
        BucketAgeRange {
            min_age: 1,
            max_age: 1,
        },
    ];
    let res = stratify_by_buckets(usize::MAX / 2 + 1, 0, &[], &buckets, 0, &[]);
    assert!(
        res.is_err(),
        "Overflowing num_base_states * buckets.len() must return Err"
    );
}

/// Audit #10: Linear leaf projection replaces exponential `2^k` tree copying and legacy
/// 6/8-leaf hard truncation in static defect checks; policies referencing `>= 2` distinct
/// hoisted temporal leaves (12 independent clauses for unsatisfiable-guard projection and
/// 10 bipolar leaves for bypass projection) must enter the linear-projection branch and
/// produce exact defect findings with zero false positives.
#[tokio::test]
async fn audit_10_linear_leaf_projection_handles_many_bipolar_leaves() {
    let schema_src = r#"
        namespace Audit10 {
            entity Agent;
            entity Doc;
            action "Ping" appliesTo {
                principal: [Agent],
                resource: [Doc],
                context: { input: { k: Long } },
            };
            action "Read" appliesTo {
                principal: [Agent],
                resource: [Doc],
                context: { input: { highRisk: Bool, flag: Bool } },
            };
        }
    "#;
    let events = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
        event <A>::notice { ...inputs(A), }
    "#;
    let count_policy_referenced_leaves =
        |pol: &cedar_policy::Policy, leaf_ids: &BTreeSet<&str>| -> usize {
            let core: &CorePolicy = pol.as_ref();
            let mut refs = BTreeSet::new();
            if let Some(cond) = core.non_scope_constraints() {
                for sub in cond.subexpressions() {
                    if let ExprKind::GetAttr { expr, attr } = sub.expr_kind()
                        && matches!(expr.expr_kind(), ExprKind::Var(Var::Context))
                        && leaf_ids.contains(attr.as_str())
                    {
                        refs.insert(attr.as_str());
                    }
                }
            }
            refs.len()
        };

    let cfg = test_cfg();

    // 1. 12 distinct hoisted leaves on one rule (split across independent `when temporal` /
    //    `unless temporal` blocks so `referenced.len() == 12 >= 2`, entering linear projection).
    let mut ten_clauses = String::new();
    for mins in 2..=11 {
        ten_clauses.push_str(&format!(
            "        when temporal {{ formerly within {mins}m Audit10::Action::\"Ping\"::notice{{ input.k: 1 }} }}\n"
        ));
    }
    let unsat12_src = format!(
        r#"
        permit(principal is Audit10::Agent, action == Audit10::Action::"Read", resource is Audit10::Doc)
        when {{ context.input.highRisk }}
{ten_clauses}        when temporal {{ formerly within 5s Audit10::Action::"Ping"::notice{{ input.k: 1 }} }}
        unless temporal {{ formerly within 1h Audit10::Action::"Ping"::notice{{ input.k: 1 }} }};
        "#
    );
    let unsat12_bundle = compile_inline(schema_src, events, &unsat12_src, None, &cfg);
    assert_eq!(
        unsat12_bundle.executable_leaves().len(),
        12,
        "12 independent temporal clauses must hoist 12 distinct executable leaves"
    );
    let unsat12_leaf_ids: BTreeSet<&str> = unsat12_bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();
    let unsat12_pid = unsat12_bundle
        .lowered()
        .as_cedar()
        .policies()
        .find(|p| count_policy_referenced_leaves(p, &unsat12_leaf_ids) == 12)
        .map(|p| p.id().to_string())
        .expect("single rule referencing all 12 (>= 2) distinct temporal leaves");
    let deg_findings = check_temporal_guard_degeneracy(&unsat12_bundle, &cfg)
        .await
        .expect("12-leaf degeneracy check");
    assert!(
        deg_findings.iter().any(|f| {
            f.kind == DefectKind::UnsatisfiableTemporalGuard
                && f.severity == Severity::High
                && f.policy_id.as_deref() == Some(unsat12_pid.as_str())
        }),
        "12-leaf cross-clause contradiction must trigger High UnsatisfiableTemporalGuard: {deg_findings:?}"
    );

    // 2. 10 bipolar temporal leaves (`context.input.flag == temporal { ... }`) exceeding the old
    //    6-leaf cap: linear projection retains the `context.input.highRisk` static guard so the
    //    disjoint `!highRisk` permit produces zero false UnconditionalPermitBypassingTemporalGuard
    //    and zero false UnsatisfiableTemporalGuard findings.
    let mut bipolar_conj = String::from("context.input.highRisk");
    for mins in 1..=10 {
        bipolar_conj.push_str(&format!(
            " && (context.input.flag == temporal {{ formerly within {mins}m Audit10::Action::\"Ping\"::notice{{ input.k: 1 }} }})"
        ));
    }
    let bipolar10_src = format!(
        r#"
        permit(principal is Audit10::Agent, action == Audit10::Action::"Read", resource is Audit10::Doc)
        when {{ {bipolar_conj} }};
        permit(principal is Audit10::Agent, action == Audit10::Action::"Read", resource is Audit10::Doc)
        when {{ !context.input.highRisk }};
        "#
    );
    let bipolar10_bundle = compile_inline(schema_src, events, &bipolar10_src, None, &cfg);
    assert_eq!(
        bipolar10_bundle.executable_leaves().len(),
        10,
        "10 bipolar temporal expressions must hoist 10 distinct executable leaves"
    );
    let bipolar10_leaf_ids: BTreeSet<&str> = bipolar10_bundle
        .executable_leaves()
        .iter()
        .map(|l| l.id.as_str())
        .collect();
    assert!(
        bipolar10_bundle
            .lowered()
            .as_cedar()
            .policies()
            .any(|p| count_policy_referenced_leaves(p, &bipolar10_leaf_ids) == 10),
        "bipolar rule must reference 10 (>= 2) distinct temporal leaves"
    );
    let bypass_findings = check_unconditional_permit_bypass(&bipolar10_bundle, &[], &cfg)
        .await
        .expect("10-leaf bipolar bypass check");
    assert!(
        bypass_findings
            .iter()
            .all(|f| f.kind != DefectKind::UnconditionalPermitBypassingTemporalGuard),
        "disjoint !highRisk permit must not falsely trigger bypass under 10-leaf linear projection: {bypass_findings:?}"
    );
    let all_bipolar_findings = run_static_defect_checks(&bipolar10_bundle, None, &cfg)
        .await
        .expect("full static defect check on 10-leaf bipolar policy");
    assert!(
        all_bipolar_findings
            .iter()
            .all(|f| f.kind != DefectKind::UnsatisfiableTemporalGuard),
        "satisfiable 10-leaf bipolar rule must not trigger UnsatisfiableTemporalGuard: {all_bipolar_findings:?}"
    );
}

/// Audit #11: Frobenius acceleration applies strictly to eligible single-control-state
/// self-loops; multi-state alternating `previous` + `since` cycles under `StrictTicks`
/// must route to `PropositionalClockMonitor`, decline macro self-loop acceleration
/// (`macro_used == false`), yield an exact alternating `VerifiedReplay` counterexample on
/// the satisfiable parity, and produce an unbounded `ClockMonitorDta` `Proved` verdict on
/// the unsatisfiable parity boundary.
#[tokio::test]
async fn audit_11_clock_monitor_multistate_alternating_cycle_exactness() {
    let schema_src = r#"
        namespace Audit11 {
            entity Agent;
            entity Gateway;
            action "Start" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
            action "TickA" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
            action "TickB" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
            action "Finish" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
        }
    "#;
    let events = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
        event <A>::notice { ...inputs(A), }
    "#;
    // Start(0) -> TickA(1) -> TickB(2) -> TickA(3) -> Finish(4):
    // Under StrictTicks with 1s `previous` gaps, age 4s strictly ends after `TickA` (satisfiable).
    let sat_pol_src = r#"
        permit(principal is Audit11::Agent, action == Audit11::Action::"Finish", resource is Audit11::Gateway)
        when temporal {
            (formerly within 4s Audit11::Action::"Start"::notice{})
            && !(formerly within 3s Audit11::Action::"Start"::notice{})
            && (
                !(
                    !(Audit11::Action::"TickA"::notice{} && previous within 1s (!(!(Audit11::Action::"TickB"::notice{}) && !(Audit11::Action::"Start"::notice{}))))
                    && !(Audit11::Action::"TickB"::notice{} && previous within 1s Audit11::Action::"TickA"::notice{})
                    && !(Audit11::Action::"Finish"::request{} && previous within 1s Audit11::Action::"TickA"::notice{})
                )
                since within 4s Audit11::Action::"Start"::notice{}
            )
        };
    "#;
    // Unsatisfiable parity boundary: requiring `Finish` at age 4s to immediately follow `TickB`
    // contradicts the 2-state alternating parity (TickA at odd ages 1,3; TickB at even age 2).
    let unsat_parity_src = r#"
        permit(principal is Audit11::Agent, action == Audit11::Action::"Finish", resource is Audit11::Gateway)
        when temporal {
            (formerly within 4s Audit11::Action::"Start"::notice{})
            && !(formerly within 3s Audit11::Action::"Start"::notice{})
            && (
                !(
                    !(Audit11::Action::"TickA"::notice{} && previous within 1s (!(!(Audit11::Action::"TickB"::notice{}) && !(Audit11::Action::"Start"::notice{}))))
                    && !(Audit11::Action::"TickB"::notice{} && previous within 1s Audit11::Action::"TickA"::notice{})
                    && !(Audit11::Action::"Finish"::request{} && previous within 1s Audit11::Action::"TickB"::notice{})
                )
                since within 4s Audit11::Action::"Start"::notice{}
            )
        };
    "#;
    // Cap `max_history_k = 2` so Tier-3 bounded fallback could never reach the 5-event chain.
    let cfg = AnalysisConfig {
        clock: ClockDiscipline::StrictTicks,
        max_history_k: 2,
        ..test_cfg()
    };
    let sat_bundle = compile_inline(schema_src, events, sat_pol_src, None, &cfg);
    let sat_cert = classify_bundle(&sat_bundle, &cfg).expect("classify alternating SAT");
    assert_eq!(sat_cert.tier, TierLevel::Tier2ExactDecidable);
    assert!(
        matches!(
            sat_cert.fragment,
            Some(DecidableFragment::PropositionalClockMonitor { .. })
        ),
        "alternating cycle must route to PropositionalClockMonitor, got: {sat_cert:?}"
    );
    assert!(matches!(
        sat_cert.bound_certificate,
        Some(BoundCertificate::ClockMonitorDta { .. })
    ));

    // Direct monitor reachability: multi-state alternating cycle must NOT trigger self-loop
    // macro acceleration (`macro_used == false`) and accel=true/false must agree.
    let finish_env = sat_bundle
        .envs()
        .iter()
        .find(|e| e.env_summary().action.contains("Finish"))
        .expect("Finish env");
    let sat_univ = EventUniverse::build(&[&sat_bundle], finish_env.env());
    let sat_mon = compile_conditions_to_monitor(&[sat_bundle.executable_leaves()], &sat_univ, &cfg)
        .expect("compile SAT alternating monitor");
    let sat_leaf_idx = *sat_mon.leaf_node_map[0]
        .values()
        .next()
        .expect("SAT monitor leaf index");
    for enable_accel in [true, false] {
        let search_cfg = MonitorSearchConfig {
            enable_loop_acceleration: enable_accel,
            ..MonitorSearchConfig::default()
        };
        match check_monitor_reachability(
            &sat_mon.program,
            &sat_mon.alphabet,
            &|_lid, _mask, outputs| outputs.get(sat_leaf_idx).copied().unwrap_or(false),
            &search_cfg,
        ) {
            MonitorSearchResult::Reachable {
                total_events,
                macro_used,
                ..
            } => {
                assert!(
                    !macro_used,
                    "multi-state alternating cycle must not be collapsed by single-state Frobenius macro acceleration (enable_accel={enable_accel})"
                );
                assert!(
                    total_events >= 5,
                    "alternating 4s chain requires >= 5 events, got {total_events}"
                );
            }
            other => panic!(
                "expected Reachable for SAT alternating cycle (enable_accel={enable_accel}), got: {other:?}"
            ),
        }
    }

    let sat_outcome = check_always_denies(&sat_bundle, &cfg)
        .await
        .expect("check_always_denies SAT alternating cycle");
    match sat_outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(
                witness.events.len() >= 5,
                "Alternating 4s StrictTicks chain requires at least 5 events, got {}",
                witness.events.len()
            );
            let actions: Vec<&str> = witness.events.iter().map(|e| e.action.as_str()).collect();
            assert_eq!(
                actions,
                vec![
                    r#"Audit11::Action::"Start""#,
                    r#"Audit11::Action::"TickA""#,
                    r#"Audit11::Action::"TickB""#,
                    r#"Audit11::Action::"TickA""#,
                    r#"Audit11::Action::"Finish""#,
                ],
                "StrictTicks alternating chain must preserve exact TickA/TickB parity"
            );
        }
        other => panic!("Expected VerifiedReplay for alternating cycle, got: {other:?}"),
    }

    // Unsatisfiable parity boundary: must classify to PropositionalClockMonitor, be Unreachable
    // under both accel=true and accel=false, and yield unbounded Tier2 ClockMonitorDta Proved.
    let unsat_bundle = compile_inline(schema_src, events, unsat_parity_src, None, &cfg);
    let unsat_cert = classify_bundle(&unsat_bundle, &cfg).expect("classify alternating UNSAT");
    assert!(
        matches!(
            unsat_cert.fragment,
            Some(DecidableFragment::PropositionalClockMonitor { .. })
        ),
        "alternating parity boundary must route to PropositionalClockMonitor, got: {unsat_cert:?}"
    );
    let unsat_univ = EventUniverse::build(&[&unsat_bundle], finish_env.env());
    let unsat_mon =
        compile_conditions_to_monitor(&[unsat_bundle.executable_leaves()], &unsat_univ, &cfg)
            .expect("compile UNSAT alternating monitor");
    let unsat_leaf_idx = *unsat_mon.leaf_node_map[0]
        .values()
        .next()
        .expect("UNSAT monitor leaf index");
    for enable_accel in [true, false] {
        let search_cfg = MonitorSearchConfig {
            enable_loop_acceleration: enable_accel,
            ..MonitorSearchConfig::default()
        };
        assert!(
            matches!(
                check_monitor_reachability(
                    &unsat_mon.program,
                    &unsat_mon.alphabet,
                    &|_lid, _mask, outputs| outputs.get(unsat_leaf_idx).copied().unwrap_or(false),
                    &search_cfg,
                ),
                MonitorSearchResult::Unreachable { .. }
            ),
            "odd/even parity boundary must remain Unreachable (enable_accel={enable_accel})"
        );
    }
    let unsat_outcome = check_always_denies(&unsat_bundle, &cfg)
        .await
        .expect("check_always_denies UNSAT parity boundary");
    match unsat_outcome {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
            assert!(
                matches!(
                    scope.bound_certificate,
                    Some(BoundCertificate::ClockMonitorDta { .. })
                ),
                "expected ClockMonitorDta certificate on parity boundary, got: {scope:?}"
            );
            assert!(scope.is_unbounded_global_proof());
        }
        other => {
            panic!("Expected unbounded ClockMonitorDta Proved on parity boundary, got: {other:?}")
        }
    }
}

/// Audit #12: `validate_parikh_automaton` and `reconstruct_eulerian_trail_with_options`
/// must reject duplicate `ParikhEdge::id` values rather than discarding edge identity.
#[test]
fn audit_12_parikh_rejects_duplicate_edge_ids_in_validation_and_trail() {
    let dup_auto = ParikhAutomaton {
        num_states: 1,
        initial_state: 0,
        accepting_states: vec![0],
        buckets: vec![BucketAgeRange {
            min_age: 0,
            max_age: 10,
        }],
        num_weight_dims: 1,
        edges: vec![
            ParikhEdge {
                id: 7,
                from: 0,
                to: 0,
                bucket: 0,
                letter_id: 0,
                weights: vec![1],
                min_step_delay: 0,
                max_step_delay: None,
            },
            ParikhEdge {
                id: 7,
                from: 0,
                to: 0,
                bucket: 0,
                letter_id: 1,
                weights: vec![-1],
                min_step_delay: 0,
                max_step_delay: None,
            },
        ],
    };
    assert!(
        validate_parikh_automaton(&dup_auto, ClockDiscipline::Nondecreasing).is_err(),
        "validate_parikh_automaton must reject duplicate edge IDs"
    );
    let trail = reconstruct_eulerian_trail_with_options(
        &dup_auto,
        &[1, 0],
        &[],
        ClockDiscipline::Nondecreasing,
        10,
    );
    assert!(
        matches!(trail, ParikhTrailResult::InvalidFlow(_)),
        "reconstruct_eulerian_trail_with_options must reject duplicate edge IDs, got: {trail:?}"
    );
}

/// Audit #13: Parikh flow reconstruction must use overflow-free `U256` accounting to verify
/// Kirchhoff conservation, acceptance, and connectivity BEFORE budget checks, returning
/// `InvalidFlow` on unreachable `u128::MAX + 1` self-loops and `UnrepresentableFlow` on
/// reachable `> u128::MAX` valid flows rather than wrongly reporting `OverBudget`.
#[test]
fn audit_13_parikh_overflow_flow_separates_invalid_and_unrepresentable() {
    // 1. Two valid self-loops on unreachable state 1 with flows [u128::MAX, 1] -> InvalidFlow.
    let unreachable_auto = ParikhAutomaton {
        num_states: 2,
        initial_state: 0,
        accepting_states: vec![0],
        buckets: vec![BucketAgeRange {
            min_age: 0,
            max_age: 10,
        }],
        num_weight_dims: 0,
        edges: vec![
            ParikhEdge {
                id: 0,
                from: 1,
                to: 1,
                bucket: 0,
                letter_id: 0,
                weights: Vec::new(),
                min_step_delay: 0,
                max_step_delay: None,
            },
            ParikhEdge {
                id: 1,
                from: 1,
                to: 1,
                bucket: 0,
                letter_id: 1,
                weights: Vec::new(),
                min_step_delay: 0,
                max_step_delay: None,
            },
        ],
    };
    let res_unreach = reconstruct_eulerian_trail_with_options(
        &unreachable_auto,
        &[u128::MAX, 1],
        &[],
        ClockDiscipline::Nondecreasing,
        100,
    );
    assert!(
        matches!(res_unreach, ParikhTrailResult::InvalidFlow(_)),
        "Unreachable overflowing flow must return InvalidFlow, not OverBudget: {res_unreach:?}"
    );

    // 2. Same flows on reachable accepting state 0 -> UnrepresentableFlow (> u128::MAX).
    let reachable_auto = ParikhAutomaton {
        num_states: 1,
        initial_state: 0,
        accepting_states: vec![0],
        buckets: vec![BucketAgeRange {
            min_age: 0,
            max_age: 10,
        }],
        num_weight_dims: 0,
        edges: vec![
            ParikhEdge {
                id: 0,
                from: 0,
                to: 0,
                bucket: 0,
                letter_id: 0,
                weights: Vec::new(),
                min_step_delay: 0,
                max_step_delay: None,
            },
            ParikhEdge {
                id: 1,
                from: 0,
                to: 0,
                bucket: 0,
                letter_id: 1,
                weights: Vec::new(),
                min_step_delay: 0,
                max_step_delay: None,
            },
        ],
    };
    let res_reach = reconstruct_eulerian_trail_with_options(
        &reachable_auto,
        &[u128::MAX, 1],
        &[],
        ClockDiscipline::Nondecreasing,
        100,
    );
    assert!(
        matches!(res_reach, ParikhTrailResult::UnrepresentableFlow(_)),
        "Reachable > u128::MAX flow must return UnrepresentableFlow, got: {res_reach:?}"
    );
}

/// Audit #14: A `VerifiedReplay` witness carrying zero verdicts must NOT certify a
/// projected `VerifiedIrreducible` Allow cube in `project_cond_to_may`.
#[test]
fn audit_14_projected_allow_witness_rejects_empty_verdicts() {
    let env = sample_env_summary();
    let cfg = test_cfg();
    let mut unbounded_scope = ProofScope::from_config(
        &cfg,
        ProviderModelTier::None,
        TierLevel::Tier2ExactDecidable,
    );
    unbounded_scope.bound_certificate = Some(BoundCertificate::ExistsCountFinite {
        bucket_count: 1,
        feature_count: 1,
        full_slots_j: 2,
    });

    let empty_verdict_witness = TraceWitness {
        status: WitnessStatus::VerifiedReplay,
        schedule: DeploymentSchedule::ColdStart,
        events: Vec::new(),
        entities: Vec::new(),
        provider_observations: BTreeMap::new(),
        verdicts: Vec::new(),
    };
    let top_cube = SummaryCube {
        static_predicates: BTreeMap::from([("action".to_string(), env.action.clone())]),
        static_cedar_exprs: BTreeMap::new(),
        temporal_predicates: BTreeMap::new(),
        status: CubeStatus::VerifiedIrreducible,
        semantically_minimal: true,
        witnesses: vec![empty_verdict_witness],
        note: None,
    };
    let cond = AccessSummaryResult {
        env,
        sigma_kind: SigmaKind::Cond,
        dimensions: Vec::new(),
        cubes: vec![top_cube],
        queries_used: 1,
        truncated: false,
        global_minimality_certified: true,
        proof_scope: Some(unbounded_scope),
        single_parent_axioms: Vec::new(),
        required_entity_attr_has_tests: Vec::new(),
        minimality_cert: Some(MinimalityCertificate::from_outcome(
            MinimalityMode::Domain,
            true,
            true,
        )),
    };
    let rep = project_cond_to_may(&cond, &[]);
    assert!(
        !rep.result.global_minimality_certified,
        "Empty-verdicts witness must not certify global minimality"
    );
    assert_eq!(
        rep.result.cubes[0].status,
        CubeStatus::May,
        "Cube without recorded Allow verdict must downgrade from VerifiedIrreducible to May"
    );
}

// ===========================================================================
// Part B: Core Pre-Release Audit Regressions Highlighted in §7 (audit_15..20)
// ===========================================================================

/// Audit #15 (Per-leaf `let`-binding environments): Five independent `exists (x: Long).
/// (x == k && formerly within 1h Ping::notice{ input.tag: x })` leaves must retain
/// distinct feature keys rather than collapsing to `d = 1` / `J = 4` and issuing a false
/// unbounded `Proved`.
#[tokio::test]
async fn audit_15_per_leaf_let_binding_env_no_feature_collapse() {
    let schema_src = r#"
        namespace Audit15 {
            entity User;
            entity Resource;
            action "Ping" appliesTo { principal: [User], resource: [Resource], context: { input: { tag: Long } } };
            action "Go" appliesTo { principal: [User], resource: [Resource], context: { input: {} } };
        }
    "#;
    let events = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
        event <A>::notice { ...inputs(A), }
    "#;
    let pol_src = r#"
        permit(principal is Audit15::User, action == Audit15::Action::"Go", resource is Audit15::Resource)
        when temporal { exists (x: Long). (x == 1 && formerly within 1h Audit15::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 2 && formerly within 1h Audit15::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 3 && formerly within 1h Audit15::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 4 && formerly within 1h Audit15::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 5 && formerly within 1h Audit15::Action::"Ping"::notice{ input.tag: x }) };
    "#;
    let cfg = test_cfg();
    let bundle = compile_inline(schema_src, events, pol_src, None, &cfg);
    let cert = classify_bundle(&bundle, &cfg).expect("classify 5-leaf let");
    if let Some(sched) = &cert.slot_schedule {
        assert!(
            sched.full_slots_j >= 5,
            "5 distinct let-bound leaves must require >= 5 slots, got J={}",
            sched.full_slots_j
        );
    }
    let outcome = check_always_denies(&bundle, &cfg)
        .await
        .expect("check_always_denies 5-leaf let");
    match outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(
                witness.events.len() >= 6,
                "5 distinct Ping tags + 1 Go terminal require >= 6 events, got {}",
                witness.events.len()
            );
        }
        other => panic!("5-leaf let policy is satisfiable; must not prove UNSAT: {other:?}"),
    }
}

/// Audit #16 (Provider argument chaining & external-contract tier):
/// 1. Distinct chained provider methods must never falsely conflate under EUF congruence.
/// 2. External (`implementation: None`) providers must mark `ContractOverApprox`, downgrading
///    `GreenlightVerdict` to `VerifiedAssuming` and `ComparisonReport` to `!passed && inconclusive`.
#[tokio::test]
async fn audit_16_provider_chaining_identity_and_external_contract_tier() {
    let schema_src = r#"
        namespace Audit16 {
            entity Agent;
            entity Gateway;
            action "Scan" appliesTo {
                principal: [Agent],
                resource: [Gateway],
                context: { input: { payload: String } },
            };
        }
    "#;
    let events = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
    "#;
    // 1. Two distinct chained methods `.isHigh(decimal("0.50"))` vs `.isLow(decimal("0.50"))`
    //    must NOT collapse under EUF congruence.
    let chained_rhai_json = r#"{
      "availableProviders": {
        "Chain::Risk": {
          "argumentTypes": [{ "paramType": "string" }],
          "outputType": {
            "paramType": "record",
            "fields": { "score": { "paramType": "decimal" } },
            "required": ["score"]
          },
          "availableMethods": {
            "isHigh": {
              "argumentTypes": [{ "paramType": "decimal" }],
              "outputType": { "paramType": "bool" }
            },
            "isLow": {
              "argumentTypes": [{ "paramType": "decimal" }],
              "outputType": { "paramType": "bool" }
            }
          },
          "implementation": {
            "kind": "rhai",
            "script": "fn evaluate(p) { #{ score: parse_decimal(\"0.90\") } }\nfn isHigh(o, t) { o.score >= t }\nfn isLow(o, t) { o.score < t }"
          }
        }
      }
    }"#;
    let diff_chain_pol = r#"
        permit(principal is Audit16::Agent, action == Audit16::Action::"Scan", resource is Audit16::Gateway)
        when guardrails {
            Chain::Risk(context.input.payload).isHigh(decimal("0.50")) == true
            && Chain::Risk(context.input.payload).isLow(decimal("0.50")) == false
        };
    "#;
    let cfg = test_cfg();
    let b_chain = compile_inline(
        schema_src,
        events,
        diff_chain_pol,
        Some(chained_rhai_json),
        &cfg,
    );
    let out_chain = check_always_denies(&b_chain, &cfg)
        .await
        .expect("chained provider check");
    match out_chain {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
        }
        other => {
            panic!("Distinct chained methods must be satisfiable (not EUF-conflated): {other:?}")
        }
    }

    // 2. External provider (`implementation` omitted) across dual bundles must mark
    //    `ProviderModelTier::ContractOverApprox`, never issuing an unconditional `passed = true`.
    let external_json = r#"{
      "availableProviders": {
        "Ext::Oracle": {
          "argumentTypes": [{ "paramType": "string" }],
          "outputType": { "paramType": "bool" }
        }
      }
    }"#;
    let ext_pol = r#"
        permit(principal is Audit16::Agent, action == Audit16::Action::"Scan", resource is Audit16::Gateway)
        when guardrails { Ext::Oracle(context.input.payload) == true };
    "#;
    let b_ext_a = compile_inline(schema_src, events, ext_pol, Some(external_json), &cfg);
    let b_ext_b = compile_inline(schema_src, events, ext_pol, Some(external_json), &cfg);
    let eq_rep = check_equivalent(&b_ext_a, &b_ext_b, DeploymentSchedule::ColdStart, &cfg)
        .await
        .expect("external provider equivalence");
    assert!(
        !eq_rep.passed && eq_rep.inconclusive,
        "External provider equivalence must be conditional (passed=false, inconclusive=true): {eq_rep}"
    );
    assert!(
        !eq_rep.env_outcomes.is_empty(),
        "External provider equivalence must produce at least one env outcome"
    );
    let mut saw_scan_proved = false;
    for env_out in &eq_rep.env_outcomes {
        match &env_out.outcome {
            CheckOutcome::Proved { scope } => {
                if env_out.env.action == r#"Audit16::Action::"Scan""# {
                    saw_scan_proved = true;
                }
                assert_eq!(
                    scope.provider_tier,
                    ProviderModelTier::ContractOverApprox,
                    "External provider proof must carry ContractOverApprox tier: {scope:?}"
                );
                assert!(
                    !scope.is_unbounded_global_proof(),
                    "ContractOverApprox proof must report is_unbounded_global_proof() == false: {scope:?}"
                );
                assert_eq!(
                    map_to_greenlight_verdict(&env_out.outcome, false, false, false),
                    GreenlightVerdict::VerifiedAssuming
                );
                assert_eq!(
                    map_to_greenlight_verdict(&env_out.outcome, true, false, false),
                    GreenlightVerdict::Inconclusive
                );
            }
            other => panic!(
                "External provider equivalence on {} must return Proved(ContractOverApprox), not {other:?}",
                env_out.env
            ),
        }
    }
    assert!(
        saw_scan_proved,
        "Expected target environment Audit16::Action::\"Scan\" to return ContractOverApprox Proved"
    );
}

/// Audit #17 (Clock-monitor zones, masks & untracked strict-mirror partition keys):
/// 1. Under `Partitioned + Strict` with same-mirror-source `callerPrincipal` and untracked
///    `pin actor = principal`, clock monitor compilation rejects unsafe LRU distinct and
///    `check_always_denies` returns `Proved` (never `Unknown`/SAT), while `MirrorMode::Unchecked`
///    routes to `PropositionalClockMonitor` and produces a `VerifiedReplay` counterexample.
/// 2. Dual clock monitors with asymmetric partition keys (`pk0 ⊂ pk1`) route to
///    `PropositionalClockMonitor`, prove `lhs => rhs` unbounded (`passed == true`,
///    `ClockMonitorDta`), and produce a `VerifiedReplay` counterexample on the unpinned control.
#[tokio::test]
async fn audit_17_clock_monitor_untracked_mirror_and_partition_visibility_masks() {
    let schema_src = r#"
        namespace Audit17 {
            entity Agent;
            entity Gateway;
            action "Trade" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
        }
    "#;
    let same_mirror_events = r#"max_window = 24h
        decision event <A>::request {
            ...inputs(A),
            callerPrincipal: principalType(A),
            pin actor: principalType(A) = principal,
        }
    "#;
    let cm_same_src = r#"
        permit(principal is Audit17::Agent, action == Audit17::Action::"Trade", resource is Audit17::Gateway)
        when temporal {
            ((previous within 1s Audit17::Action::"Trade"::request{})
                since within 60s
                Audit17::Action::"Trade"::request{})
            && (exists (d: Long). (
                (count for (u: Audit17::Agent). where (
                    formerly within 60s Audit17::Action::"Trade"::request{ callerPrincipal: u }
                )) == d && d >= 2
            ))
        };
    "#;
    let part_cfg = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        mirror: MirrorMode::Strict,
        max_history_k: 4,
        ..test_cfg()
    };
    let b_cm = compile_inline(schema_src, same_mirror_events, cm_same_src, None, &part_cfg);
    let u_cm = EventUniverse::build(&[&b_cm], b_cm.envs()[0].env());
    assert!(
        matches!(
            compile_conditions_to_monitor(&[b_cm.executable_leaves()], &u_cm, &part_cfg),
            Err(ClockMonitorReject::DynamicOrUnsupportedConstraint { .. })
        ),
        "Partitioned + Strict must reject LRU distinct on callerPrincipal sharing mirror source with untracked partition key `actor`"
    );
    let out_cm = check_always_denies(&b_cm, &part_cfg)
        .await
        .expect("clock monitor strict mirror");
    match &out_cm {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.engine_mode, EngineMode::Partitioned);
            assert_eq!(scope.mirror, MirrorMode::Strict);
        }
        other => panic!(
            "Untracked same-mirror partition key must return Proved (never Unknown/SAT): {other:?}"
        ),
    }

    // Reverse positive control: `MirrorMode::Unchecked` decouples `callerPrincipal` from `pin actor`,
    // allowing `PropositionalClockMonitor` compilation and yielding a `VerifiedReplay` counterexample.
    let unchecked_part_cfg = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        mirror: MirrorMode::Unchecked,
        max_history_k: 4,
        ..test_cfg()
    };
    let b_cm_unch = compile_inline(
        schema_src,
        same_mirror_events,
        cm_same_src,
        None,
        &unchecked_part_cfg,
    );
    let cert_unch = classify_bundle(&b_cm_unch, &unchecked_part_cfg).expect("classify unchecked");
    assert!(
        matches!(
            cert_unch.fragment,
            Some(DecidableFragment::PropositionalClockMonitor { .. })
        ),
        "MirrorMode::Unchecked control must route to PropositionalClockMonitor, got: {cert_unch:?}"
    );
    match check_always_denies(&b_cm_unch, &unchecked_part_cfg)
        .await
        .expect("unchecked control")
    {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
        }
        other => panic!("MirrorMode::Unchecked control must yield VerifiedReplay, got: {other:?}"),
    }

    // 2. Dual asymmetric partition keys (`pk0 = {callerPrincipal} ⊂ pk1 = {callerPrincipal, callerResource}`):
    //    `lhs` constrains `callerResource: resource` (`EqParam(resource)`), suppressing spurious
    //    `0b01` visibility masks so `lhs => rhs` proves UNBOUNDED via `PropositionalClockMonitor`.
    let schema_dual = r#"
        namespace Audit17D {
            entity Agent;
            entity Gateway;
            action "Ping" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
            action "Trade" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
        }
    "#;
    let events_pk0 = r#"max_window = 24h
        decision event <A>::request {
            ...inputs(A),
            pin callerPrincipal: principalType(A) = principal,
            pin callerResource: resourceType(A) = resource,
        }
        event <A>::response {
            ...inputs(A),
            pin callerPrincipal: principalType(A) = principal,
            callerResource: resourceType(A),
        }
    "#;
    let events_pk1 = r#"max_window = 24h
        decision event <A>::request {
            ...inputs(A),
            pin callerPrincipal: principalType(A) = principal,
            pin callerResource: resourceType(A) = resource,
        }
        event <A>::response {
            ...inputs(A),
            pin callerPrincipal: principalType(A) = principal,
            pin callerResource: resourceType(A) = resource,
        }
    "#;
    let pol_lhs = r#"
        permit(principal is Audit17D::Agent, action == Audit17D::Action::"Trade", resource is Audit17D::Gateway)
        when temporal {
            (previous within 1s Audit17D::Action::"Ping"::response{ callerResource: resource })
            since within 86400s
            Audit17D::Action::"Ping"::response{ callerResource: resource }
        };
    "#;
    let pol_lhs_unpinned = r#"
        permit(principal is Audit17D::Agent, action == Audit17D::Action::"Trade", resource is Audit17D::Gateway)
        when temporal {
            (previous within 1s Audit17D::Action::"Ping"::response{})
            since within 86400s
            Audit17D::Action::"Ping"::response{}
        };
    "#;
    let pol_rhs = r#"
        permit(principal is Audit17D::Agent, action == Audit17D::Action::"Trade", resource is Audit17D::Gateway)
        when temporal {
            (previous within 1s Audit17D::Action::"Ping"::response{})
            since within 86400s
            Audit17D::Action::"Ping"::response{}
        };
    "#;
    let b_lhs = compile_inline(schema_dual, events_pk0, pol_lhs, None, &part_cfg);
    let b_lhs_unpinned = compile_inline(schema_dual, events_pk0, pol_lhs_unpinned, None, &part_cfg);
    let b_rhs = compile_inline(schema_dual, events_pk1, pol_rhs, None, &part_cfg);
    assert_eq!(b_lhs.lowered().partition_keys().len(), 1);
    assert_eq!(b_rhs.lowered().partition_keys().len(), 2);

    let pair_cert = classify_bundles_pair(&b_lhs, &b_rhs, DeploymentSchedule::ColdStart, &part_cfg)
        .expect("classify dual pk0 subset pk1");
    assert_eq!(pair_cert.tier, TierLevel::Tier2ExactDecidable);
    assert!(
        matches!(
            pair_cert.fragment,
            Some(DecidableFragment::PropositionalClockMonitor { .. })
        ),
        "pk0 subset pk1 dual comparison must route to PropositionalClockMonitor, got: {pair_cert:?}"
    );

    let imp = check_implies(&b_lhs, &b_rhs, DeploymentSchedule::ColdStart, &part_cfg)
        .await
        .expect("dual pk0 subset pk1 implies");
    assert!(
        imp.passed && !imp.inconclusive,
        "pk0 subset pk1 with EqParam(resource) must produce unbounded passed=true (not bounded Tier-3): {imp}"
    );
    let trade_out = imp
        .env_outcomes
        .iter()
        .find(|e| e.env.action == r#"Audit17D::Action::"Trade""#)
        .expect("Trade env outcome");
    match &trade_out.outcome {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
            assert!(
                matches!(
                    scope.bound_certificate,
                    Some(BoundCertificate::ClockMonitorDta { .. })
                ),
                "expected ClockMonitorDta proof certificate on Trade env, got: {scope:?}"
            );
            assert!(scope.is_unbounded_global_proof());
        }
        other => panic!("expected unbounded ClockMonitorDta Proved on Trade env, got: {other:?}"),
    }

    // Reverse control: dropping `callerResource: resource` on `lhs` legitimately re-enables `0b01`
    // cross-resource visibility in `pk0` vs `pk1` and must yield a `VerifiedReplay` counterexample.
    let imp_rev = check_implies(
        &b_lhs_unpinned,
        &b_rhs,
        DeploymentSchedule::ColdStart,
        &part_cfg,
    )
    .await
    .expect("unpinned pk0 vs pk1 control");
    assert!(
        !imp_rev.passed,
        "unpinned pk0 vs pk1 control must fail implies: {imp_rev}"
    );
    let rev_trade = imp_rev
        .env_outcomes
        .iter()
        .find(|e| e.env.action == r#"Audit17D::Action::"Trade""#)
        .expect("unpinned Trade env outcome");
    match &rev_trade.outcome {
        CheckOutcome::Counterexample { witness } => {
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
        }
        other => panic!("unpinned pk0 vs pk1 control must yield VerifiedReplay, got: {other:?}"),
    }
}

/// Audit #18 (Cedar ceiling export gates & negated `has` polarity):
/// 1. `export_ceiling` and `export_static_projection_ceiling` reject `SigmaKind::Zero` and
///    real bounded `Tier3BoundedK` summaries.
/// 2. Negated required-attribute guard `forbid when { principal has is_banned && principal.is_banned }`
///    exports a Cedar ceiling that still returns `Allow` on `Entities::empty()`.
#[tokio::test]
async fn audit_18_ceiling_rejects_sigma_zero_and_preserves_negated_has_polarity() {
    let schema_src = r#"
        namespace Audit18 {
            entity User = { is_banned: Bool };
            entity Doc;
            action "Approve" appliesTo { principal: [User], resource: [Doc], context: { input: { u: String } } };
            action "Revoke" appliesTo { principal: [User], resource: [Doc], context: { input: { u: String } } };
            action "Read" appliesTo { principal: [User], resource: [Doc], context: { input: { u: String } } };
        }
    "#;
    let events = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
        event <A>::notice { ...inputs(A), }
    "#;
    let temporal_pol = r#"
        permit(principal is Audit18::User, action == Audit18::Action::"Read", resource is Audit18::Doc)
        when temporal { formerly within 10m Audit18::Action::"Approve"::notice{} };
    "#;
    let cfg = test_cfg();
    let b_temp = compile_inline(schema_src, events, temporal_pol, None, &cfg);
    let zero_res = summarize_access(
        &b_temp,
        SigmaKind::Zero,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("Sigma_zero");
    assert!(export_ceiling(&zero_res).is_err());
    assert!(export_static_projection_ceiling(&zero_res).is_err());

    // Real Tier-3 bounded summary (cross-event binder + 3-deep `previous` requiring >= 3
    // history steps under Nondecreasing with K=2):
    // 1. `check_always_denies` returns a real `Tier3BoundedK(2)` bounded `Proved { scope }`.
    // 2. `summarize_access` refuses to prune with bounded UNSAT, retaining `CubeStatus::May`
    //    with `proof_scope: None`, and BOTH `export_ceiling` and
    //    `export_static_projection_ceiling` reject both `Sigma_may` and `Sigma_cond`.
    // 3. Attaching the solver-produced `Tier3BoundedK(2)` `ProofScope` directly to those
    //    summaries is likewise rejected by BOTH `export_ceiling` and
    //    `export_static_projection_ceiling`.
    let bounded_t3_pol = r#"
        permit(principal is Audit18::User, action == Audit18::Action::"Read", resource is Audit18::Doc)
        when temporal {
            exists (u: String). (
                ((previous within 10m Audit18::Action::"Approve"::notice{ input.u: u })
                    since within 10m (
                        Audit18::Action::"Approve"::notice{ input.u: u }
                        && previous within 10m (
                            Audit18::Action::"Approve"::notice{ input.u: u }
                            && previous within 10m Audit18::Action::"Approve"::notice{ input.u: u }
                        )
                    ))
                && !(context.input.u == u)
            )
        };
    "#;
    let t3_cfg = AnalysisConfig {
        max_history_k: 2,
        ..cfg.clone()
    };
    let b_t3 = compile_inline(schema_src, events, bounded_t3_pol, None, &t3_cfg);
    let t3_cert = classify_bundle(&b_t3, &t3_cfg).expect("classify Tier-3 bounded policy");
    assert_eq!(
        t3_cert.tier,
        TierLevel::Tier3BoundedK(2),
        "expected Tier3BoundedK(2) classification, got: {t3_cert:?}"
    );
    let bounded_scope = match check_always_denies(&b_t3, &t3_cfg)
        .await
        .expect("check_always_denies Tier-3 bounded policy")
    {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.tier_used, TierLevel::Tier3BoundedK(2));
            assert!(!scope.is_unbounded_global_proof());
            scope
        }
        other => {
            panic!("expected Tier3BoundedK(2) Proved on 3-deep previous under K=2, got: {other:?}")
        }
    };
    let t3_may = summarize_access(
        &b_t3,
        SigmaKind::May,
        &AccessSummaryBudget::default(),
        &t3_cfg,
    )
    .await
    .expect("Tier-3 Sigma_may");
    let t3_cond = summarize_access(
        &b_t3,
        SigmaKind::Cond,
        &AccessSummaryBudget::default(),
        &t3_cfg,
    )
    .await
    .expect("Tier-3 Sigma_cond");
    let read_may = t3_may
        .iter()
        .find(|r| r.env.action == r#"Audit18::Action::"Read""#)
        .expect("Read env in Tier-3 Sigma_may");
    assert!(
        read_may.proof_scope.is_none()
            && read_may.cubes.iter().any(|c| c.status == CubeStatus::May),
        "Tier-3 bounded summary must conservatively retain CubeStatus::May with proof_scope=None: {read_may:?}"
    );
    assert!(
        export_ceiling(&t3_may).is_err(),
        "export_ceiling must reject real Tier-3 bounded Sigma_may"
    );
    assert!(
        export_static_projection_ceiling(&t3_may).is_err(),
        "export_static_projection_ceiling must reject real Tier-3 bounded Sigma_may"
    );
    assert!(
        export_ceiling(&t3_cond).is_err(),
        "export_ceiling must reject Sigma_cond with unprojected temporal predicates"
    );

    let mut t3_may_scoped = t3_may.clone();
    let mut t3_cond_scoped = t3_cond.clone();
    for r in t3_may_scoped.iter_mut().chain(t3_cond_scoped.iter_mut()) {
        if r.env.action == r#"Audit18::Action::"Read""# {
            r.proof_scope = Some(bounded_scope.clone());
        }
    }
    assert!(
        export_ceiling(&t3_may_scoped).is_err(),
        "export_ceiling must reject Sigma_may carrying real Tier3BoundedK(2) ProofScope"
    );
    assert!(
        export_static_projection_ceiling(&t3_may_scoped).is_err(),
        "export_static_projection_ceiling must reject Sigma_may carrying real Tier3BoundedK(2) ProofScope"
    );
    assert!(
        export_ceiling(&t3_cond_scoped).is_err(),
        "export_ceiling must reject Sigma_cond carrying real Tier3BoundedK(2) ProofScope"
    );
    assert!(
        export_static_projection_ceiling(&t3_cond_scoped).is_err(),
        "export_static_projection_ceiling must reject Sigma_cond carrying real Tier3BoundedK(2) ProofScope"
    );

    // Negated `has` polarity on `Entities::empty()`.
    let banned_pol = r#"
        permit(principal is Audit18::User, action == Audit18::Action::"Read", resource is Audit18::Doc);
        forbid(principal is Audit18::User, action == Audit18::Action::"Read", resource is Audit18::Doc)
        when { principal has is_banned && principal.is_banned };
    "#;
    let b_ban = compile_inline(schema_src, events, banned_pol, None, &cfg);
    let ban_may = summarize_access(
        &b_ban,
        SigmaKind::May,
        &AccessSummaryBudget::default(),
        &cfg,
    )
    .await
    .expect("ban Sigma_may");
    let ceil_src = export_ceiling(&ban_may).expect("ban ceiling export");
    let ceil_pset = CedarPolicySet::from_str(&ceil_src).expect("parse ceiling");

    let bare_ev = Event::builder_for(&["Audit18", "Action"], "Read", "request")
        .timestamp(1)
        .principal_for("Audit18::User", "ghost")
        .resource_for("Audit18::Doc", "d1")
        .request_context_field(
            "input",
            Value::Object(BTreeMap::from([(
                "u".to_string(),
                Value::String("u1".to_string()),
            )])),
        )
        .logged_field(
            "input",
            Value::Object(BTreeMap::from([(
                "u".to_string(),
                Value::String("u1".to_string()),
            )])),
        )
        .build();
    let mut dw_az = DogwoodAuthorizer::builder(b_ban.lowered().clone())
        .mirror_rule(cfg.mirror.as_mirror_rule())
        .build()
        .expect("dw az");
    let dw_resp = dw_az.submit(&bare_ev).expect("ok").expect("resp");
    let (dw_dec, dw_errs) = apply_decision_mode(&dw_resp, cfg.decision_mode);
    assert!(dw_errs.is_empty());
    assert_eq!(dw_dec, DecisionKind::Allow);

    let (req, _) = b_ban
        .lowered()
        .decision_request(&bare_ev)
        .expect("decision_request");
    let cedar_az = CedarAuthorizer::new();
    assert_eq!(
        cedar_az
            .is_authorized(&req, &ceil_pset, &CedarEntities::empty())
            .decision(),
        CedarDecision::Allow,
        "Exported ceiling must preserve Allow on Entities::empty() under negated `has` guard:\n{ceil_src}"
    );
}

/// Audit #19 (`LiveUpdate { switch_at >= 1 }` prefix enforcement & pre-switch `Disjoint`):
/// 1. Loosening under `LiveUpdate { switch_at: 2 }` must never clamp a witness trace to
///    length `<= 2` (no premature policy switch).
/// 2. `check_disjoint` under `LiveUpdate { switch_at: 2 }` when `old = Allow, new = Deny`
///    must detect pre-switch overlap at step `< 2` and set `passed = false`.
#[tokio::test]
async fn audit_19_live_update_switch_prefix_and_preswitch_disjoint() {
    let schema_src = r#"
        namespace Audit19 {
            entity User;
            entity Doc;
            action "Go" appliesTo { principal: [User], resource: [Doc], context: { input: {} } };
        }
    "#;
    let events = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
    "#;
    let deny_pol = r#"
        forbid(principal is Audit19::User, action == Audit19::Action::"Go", resource is Audit19::Doc);
    "#;
    let allow_pol = r#"
        permit(principal is Audit19::User, action == Audit19::Action::"Go", resource is Audit19::Doc);
    "#;
    let cfg = AnalysisConfig {
        max_history_k: 4,
        ..test_cfg()
    };
    let b_deny = compile_inline(schema_src, events, deny_pol, None, &cfg);
    let b_allow = compile_inline(schema_src, events, allow_pol, None, &cfg);
    let sched = DeploymentSchedule::LiveUpdate { switch_at: 2 };

    // 1. Loosening (old = deny, new = allow): any counterexample must have len > 2.
    let loosen = check_implies(&b_allow, &b_deny, sched, &cfg)
        .await
        .expect("live update loosen");
    assert!(!loosen.passed);
    let mut saw_ce = false;
    for e in &loosen.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            saw_ce = true;
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(
                witness.events.len() > 2,
                "LiveUpdate switch_at=2 witness must have > 2 events, got {}",
                witness.events.len()
            );
        }
    }
    assert!(saw_ce, "Expected VerifiedReplay loosening witness");

    // 2. Pre-switch Disjoint (old = allow, new = deny): step 0 < 2 allows on both streams;
    //    must produce a `VerifiedReplay` overlap witness strictly before `switch_at = 2`.
    let disj = check_disjoint(&b_deny, &b_allow, sched, &cfg)
        .await
        .expect("live update preswitch disjoint");
    assert!(
        !disj.passed && !disj.inconclusive,
        "Pre-switch step 0 < switch_at runs old=Allow on both streams; Disjoint must produce a counterexample (not Unknown): {disj}"
    );
    let mut saw_preswitch_ce = false;
    for e in &disj.env_outcomes {
        if let CheckOutcome::Counterexample { witness } = &e.outcome {
            saw_preswitch_ce = true;
            assert_eq!(witness.status, WitnessStatus::VerifiedReplay);
            assert!(
                !witness.events.is_empty(),
                "Pre-switch disjoint witness must contain at least one event"
            );
            let violation_step_idx = witness.events.len() - 1;
            assert!(
                violation_step_idx < 2,
                "Pre-switch disjoint violation event index must be strictly < switch_at=2, got index {violation_step_idx} (len={})",
                witness.events.len()
            );
            assert_eq!(witness.verdicts.len(), 2);
            assert_eq!(witness.verdicts[0].decision, DecisionKind::Allow);
            assert_eq!(witness.verdicts[1].decision, DecisionKind::Allow);
        }
    }
    assert!(
        saw_preswitch_ce,
        "Expected VerifiedReplay pre-switch overlap witness before switch_at=2: {disj}"
    );
}

/// Audit #20 (`RequestDomain` narrowing downgrade & bounded `Tier3BoundedK` honest gating):
/// 1. Requesting `QueryDomain::RequestDomain` records `scope.is_domain_narrowed() == true`,
///    refuses `ComparisonReport::passed = true` (setting `inconclusive = true`), and maps
///    universal `Proved` to `VerifiedAssuming` / existential `Proved` to `Inconclusive`.
/// 2. Bounded `Tier3BoundedK(2)` proofs likewise refuse `passed = true` and map to
///    `GreenlightVerdict::Inconclusive`.
#[tokio::test]
async fn audit_20_request_domain_narrowing_and_bounded_tier3_honest_gating() {
    let schema_src = r#"
        namespace Audit20 {
            entity User = { clearance: Long };
            entity Doc;
            action "Login" appliesTo { principal: [User], resource: [Doc], context: { input: { u: String } } };
            action "Approve" appliesTo { principal: [User], resource: [Doc], context: { input: { u: String } } };
            action "Revoke" appliesTo { principal: [User], resource: [Doc], context: { input: { u: String } } };
            action "Read" appliesTo { principal: [User], resource: [Doc], context: { input: { u: String } } };
        }
    "#;
    let events = r#"max_window = 24h
        decision event <A>::request { ...inputs(A), }
        event <A>::notice { ...inputs(A), }
    "#;
    let old_pol = r#"
        forbid(principal is Audit20::User, action == Audit20::Action::"Read", resource is Audit20::Doc)
        when { principal.clearance > 5 };
        permit(principal is Audit20::User, action == Audit20::Action::"Read", resource is Audit20::Doc);
    "#;
    let new_pol = r#"
        permit(principal is Audit20::User, action == Audit20::Action::"Read", resource is Audit20::Doc)
        when { principal.clearance <= 5 };
    "#;
    let req_raw_cfg = AnalysisConfig {
        domain: QueryDomain::RequestDomain,
        decision_mode: DecisionMode::CedarRaw,
        ..test_cfg()
    };
    let b_old = compile_inline(schema_src, events, old_pol, None, &req_raw_cfg);
    let b_new = compile_inline(schema_src, events, new_pol, None, &req_raw_cfg);
    let eq_rep = check_equivalent(&b_new, &b_old, DeploymentSchedule::ColdStart, &req_raw_cfg)
        .await
        .expect("RequestDomain check_equivalent");
    assert!(
        !eq_rep.passed && eq_rep.inconclusive,
        "RequestDomain narrowed to TypedImageDomain must set passed=false, inconclusive=true: {eq_rep}"
    );
    let mut saw_narrowed = false;
    for env_out in &eq_rep.env_outcomes {
        if let CheckOutcome::Proved { scope } = &env_out.outcome {
            saw_narrowed = true;
            assert!(scope.is_domain_narrowed());
            assert!(!scope.is_unbounded_global_proof());
            assert_eq!(
                map_to_greenlight_verdict(&env_out.outcome, false, false, false),
                GreenlightVerdict::VerifiedAssuming
            );
            assert_eq!(
                map_to_greenlight_verdict(&env_out.outcome, true, false, false),
                GreenlightVerdict::Inconclusive
            );
        }
    }
    assert!(saw_narrowed, "Expected narrowed ProofScope in env_outcomes");

    // 2. Bounded Tier3BoundedK(2) proof on a 4-event cross-event binder policy.
    let bounded_pol = r#"
        permit(principal is Audit20::User, action == Audit20::Action::"Read", resource is Audit20::Doc)
        when temporal {
            exists (u: String). (
                formerly within 1h Audit20::Action::"Login"::notice{ input.u: u }
                && formerly within 1h Audit20::Action::"Approve"::notice{ input.u: u }
                && formerly within 1h Audit20::Action::"Revoke"::notice{ input.u: u }
                && context.input.u == u
                && (!Audit20::Action::"Revoke"::notice{ input.u: u }
                    since within 1h Audit20::Action::"Approve"::notice{ input.u: u })
            )
        };
    "#;
    let k2_cfg = AnalysisConfig {
        max_history_k: 2,
        ..test_cfg()
    };
    let b_k2 = compile_inline(schema_src, events, bounded_pol, None, &k2_cfg);
    let k2_out = check_always_denies(&b_k2, &k2_cfg)
        .await
        .expect("bounded K=2 check_always_denies");
    match &k2_out {
        CheckOutcome::Proved { scope } => {
            assert_eq!(scope.tier_used, TierLevel::Tier3BoundedK(2));
            assert!(!scope.is_unbounded_global_proof());
            assert_eq!(
                map_to_greenlight_verdict(&k2_out, false, false, false),
                GreenlightVerdict::Inconclusive
            );
        }
        other => panic!("Expected bounded Tier3BoundedK(2) Proved, got: {other:?}"),
    }
    let bounded_cmp = ComparisonReport::from_env_outcomes(
        ComparisonKind::Implies,
        vec![EnvComparisonOutcome {
            env: sample_env_summary(),
            outcome: k2_out,
        }],
    );
    assert!(!bounded_cmp.passed && bounded_cmp.inconclusive);
}

/// Audit #21 (Tier-2 flat multiplicity active-leaf window consistency under `StrictTicks`):
/// Active action `A` only references `count_within(60s) >= 50` (1 window bucket), while an
/// inactive action `B` references 5 smaller windows `{10s, 20s, 30s, 40s, 50s}`.
/// Under `ClockDiscipline::StrictTicks`, Tier-2 bucket construction must filter windows strictly
/// to active leaves (`bridge.leaf_smt.contains_key(&leaf.id)`), otherwise inactive windows split
/// `[0, 60]` into 6 sub-buckets whose per-bucket capacity is `< 50` for the certified slot budget,
/// causing a false `Proved` on a concretely reachable 50-event trace.
#[tokio::test]
async fn audit_21_tier2_active_leaf_windows_strict_ticks_soundness() {
    let cedar_schema = r#"
        entity User;
        entity Res;
        action "Ev" appliesTo { principal: [User], resource: [Res] };
        action "A" appliesTo { principal: [User], resource: [Res] };
        action "B" appliesTo { principal: [User], resource: [Res] };
    "#;
    let event_schema = r#"
        decision event <A>::request {
            callerPrincipal: principalType(A),
            callerResource: resourceType(A),
            requestId: String,
        }
    "#;
    let policy_src = r#"
        @id("allow_A_when_50_in_60s")
        permit (principal, action == Action::"A", resource)
        when {
            temporal {
                count_within(60s, Action::"Ev"::request{}) >= 50
            }
        };

        @id("allow_B_with_5_small_windows")
        permit (principal, action == Action::"B", resource)
        when {
            temporal {
                count_within(10s, Action::"Ev"::request{}) >= 1 &&
                count_within(20s, Action::"Ev"::request{}) >= 1 &&
                count_within(30s, Action::"Ev"::request{}) >= 1 &&
                count_within(40s, Action::"Ev"::request{}) >= 1 &&
                count_within(50s, Action::"Ev"::request{}) >= 1
            }
        };

        @id("forbid_B")
        forbid (principal, action == Action::"B", resource);
    "#;

    let policy_schema = PolicySchema::from_cedarschema_str(cedar_schema).expect("policy schema");
    let service_schema = ServiceSchema::builder()
        .event_schema_str(event_schema)
        .build()
        .expect("service schema");

    // 1. Concrete execution in Dogwood native Authorizer with StrictTicks:
    //    50 `Ev` events at t = 1..=50 followed by `A` at t = 60 must be Allowed.
    let lowered_exec =
        dogwood_language::LoweredPolicySet::from_str(policy_src, &service_schema, &policy_schema)
            .expect("lower policy set");
    let mut auth = DogwoodAuthorizer::builder(lowered_exec)
        .build()
        .expect("authorizer");
    for t in 1i64..=50 {
        let ev = Event::builder_for(&["Action"], "Ev", "request")
            .principal_for("User", "alice")
            .resource_for("Res", "r1")
            .timestamp(t)
            .logged_field("requestId", Value::String(format!("ev-{t}")))
            .build();
        let _ = auth.submit(&ev).expect("submit Ev");
    }
    let ev_a = Event::builder_for(&["Action"], "A", "request")
        .principal_for("User", "alice")
        .resource_for("Res", "r1")
        .timestamp(60)
        .logged_field("requestId", Value::String("req-a".to_string()))
        .build();
    let resp_a = auth.submit(&ev_a).expect("submit A").expect("decision");
    assert_eq!(
        resp_a.decision(),
        dogwood_language::Decision::Allow,
        "Concrete 50-event StrictTicks trace on Action::A must return Decision::Allow"
    );

    // 2. Symbolic check_always_denies under ClockDiscipline::StrictTicks must return
    //    Counterexample (with VerifiedReplay), never false Proved.
    let cfg = AnalysisConfig {
        clock: ClockDiscipline::StrictTicks,
        ..test_cfg()
    };
    let bundle =
        CompiledDogwoodBundle::from_source(policy_src, &service_schema, &policy_schema, &cfg)
            .expect("compile bundle");
    let outcome = check_always_denies(&bundle, &cfg)
        .await
        .expect("check_always_denies");
    assert!(
        matches!(
            &outcome,
            CheckOutcome::Counterexample { witness } if witness.status == WitnessStatus::VerifiedReplay
        ),
        "StrictTicks check_always_denies on mixed-window policy must return VerifiedReplay Counterexample (never false Proved), got: {outcome:?}"
    );
}
