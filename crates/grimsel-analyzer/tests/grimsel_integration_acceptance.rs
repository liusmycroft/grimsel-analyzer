//! Acceptance tests for Grimsel integration (Modules 1 & 2):
//! 1. Accurate `SourceSpan` and collision-free `finding_hash` reporting.
//! 2. Built-in Grimsel schema snapshot and 3 4D `PerimeterPreset` baselines.
//! 3. End-to-end safe vs. vulnerable verification of `delegation_and_ifc.dw`.

use std::collections::BTreeSet;

use dogwood_language::{PolicySchema, ServiceSchema};
use grimsel_analyzer::{
    AccessSummaryBudget, DefectFinding, DefectKind, PerimeterDimension, Severity, SigmaKind,
    ValidateReport, builtin_presets, check_data_perimeter, compute_perimeter_violation_hash,
    get_preset, grimsel_schema_snapshot, run_static_defect_checks, summarize_access,
};
use grimsel_symcc::{
    AnalysisConfig, CheckOutcome, CompiledDogwoodBundle, DeploymentSchedule, WitnessStatus,
    check_implies,
};

const SPAN_TEST_POLICY: &str = concat!(
    "// Line 1: Grimsel policy for SourceSpan accuracy test.\n",
    "// Line 2: Guarded shell:spawn requires a prior taint:endorse within 5m.\n",
    "\n",
    "@id(\"guarded_shell_spawn\")\n",
    "permit (principal, action == Box::Action::\"shell:spawn\", resource)\n",
    "when {\n",
    "    temporal { formerly within 5m Box::Action::\"taint:endorse\"::request{} }\n",
    "};\n",
    "\n",
    "// Line 10: Unsatisfiable temporal guard (5m implies 1h).\n",
    "@id(\"unsat_fs_delete\")\n",
    "permit (principal, action == Box::Action::\"fs:delete\", resource)\n",
    "when {\n",
    "    temporal { formerly within 5m Box::Action::\"taint:endorse\"::request{} && !(formerly within 1h Box::Action::\"taint:endorse\"::request{}) }\n",
    "};\n",
    "\n",
    "// Line 17: Offending unconditional permit starts on exact line 18.\n",
    "permit (principal, action == Box::Action::\"shell:spawn\", resource);\n",
);

const DELEGATION_AND_IFC_DW: &str = r#"// Multi-hop delegation + white-box set-inclusion IFC policy pack.
// Uses kernel-projected context.dbox (payload_conf_classes, payload_integ_classes,
// integ_classes, res_tags, res_conf, direct_roles, delegation, transition, risk).

// ---------- Base permits ----------

@id("shell_exec")
@description("Allow shell execution; destructive integrity guard is enforced via context.dbox.integ_classes.")
permit (principal, action == Box::Action::"shell:exec", resource);

@id("fs_read")
@description("Allow reading the home root and files under ~/proj or /workspace; credential paths are denied.")
permit (principal, action == Box::Action::"fs:read", resource)
when {
    context.input.path == "~" ||
    context.input.path == "~/proj" ||
    context.input.path like "~/proj/*" ||
    context.input.path like "/workspace/*"
}
unless {
    context.input.path like "*/.ssh/*" ||
    context.input.path like "*/.aws/*"
};

@id("fs_write")
@description("Allow file writes; taint propagation and object versioning are tracked by the kernel.")
permit (principal, action == Box::Action::"fs:write", resource);

@id("fs_move")
@description("Allow renames; source labels are joined into destination by the kernel.")
permit (principal, action == Box::Action::"fs:move", resource);

@id("fs_delete")
@description("Allow file deletion; destructive operations require empty integ_classes.")
permit (principal, action == Box::Action::"fs:delete", resource);

@id("net_connect")
@description("Allow outbound L4 connections subject to positive containsAll confidentiality clearance.")
permit (principal, action == Box::Action::"net:connect", resource);

@id("http_request")
@description("Allow HTTP requests subject to positive containsAll confidentiality clearance.")
permit (principal, action == Box::Action::"http:request", resource);

@id("websocket_connect")
@description("Allow WebSocket connections subject to positive containsAll confidentiality clearance.")
permit (principal, action == Box::Action::"websocket:connect", resource);

@id("mcp_call")
@description("Allow MCP tool calls subject to positive containsAll confidentiality clearance.")
permit (principal, action == Box::Action::"mcp:call", resource);

@id("agent_handoff")
@description("Allow task handoff to another agent under delegation scope and depth guards.")
permit (principal, action == Box::Action::"agent:handoff", resource);

@id("agent_message")
@description("Allow agent-to-agent messages; typed channels are metered per (agent, epoch, channel).")
permit (principal, action == Box::Action::"agent:message", resource);

// ---------- Fail-closed context completeness ----------

@id("global_require_dbox_context")
@description("Deny all requests when kernel-projected context.dbox is absent.")
forbid (principal, action, resource)
when {
    !(context has dbox)
};

// ---------- Multi-hop delegation guards ----------

@id("max_delegation_depth")
@description("Deny delegation chains deeper than 3 hops.")
forbid (principal, action, resource)
when {
    context has dbox &&
    context.dbox has delegation &&
    context.dbox.delegation.hop_count > 3
};

@id("delegation_out_of_scope")
@description("Deny requests outside the intersected scopes of the delegation chain.")
forbid (principal, action, resource)
when {
    context has dbox &&
    context.dbox has delegation &&
    !context.dbox.delegation.in_scope
};

@id("delegation_risky_chain")
@description("Deny requests when an upstream principal in the delegation chain is risky or quarantined.")
forbid (principal, action, resource)
when {
    context has dbox &&
    context.dbox has delegation &&
    context.dbox.risk >= 2
};

// ---------- White-box positive set-inclusion sink IFC ----------

@id("global_ifc_conf_egress_guard")
@description("Block outbound network and MCP egress carrying confidentiality labels unless every carried class is cleared for the target resource.")
forbid (
    principal,
    action in [
        Box::Action::"http:request",
        Box::Action::"net:connect",
        Box::Action::"websocket:connect",
        Box::Action::"mcp:call"
    ],
    resource
)
when {
    context has dbox &&
    !context.dbox.payload_conf_classes.isEmpty()
}
unless {
    context.dbox has res_tags &&
    context.dbox.res_tags.contains("res:vault") &&
    ["secret:env"].containsAll(context.dbox.payload_conf_classes) &&
    context.dbox.payload_integ_classes.isEmpty()
};

@id("global_ifc_integ_destructive_guard")
@description("Block destructive filesystem and shell actions whenever principal carries integrity defects.")
forbid (
    principal,
    action in [
        Box::Action::"fs:delete",
        Box::Action::"shell:exec",
        Box::Action::"shell:spawn"
    ],
    resource
)
when {
    context has dbox &&
    !context.dbox.integ_classes.isEmpty()
};

// ---------- White-box transition guards (declassify / endorse) ----------

@id("global_taint_transition_require_clean_provenance")
@description("Forbid declassify and endorse unless kernel provenance_clean holds.")
forbid (
    principal,
    action in [
        Box::Action::"taint:declassify",
        Box::Action::"taint:endorse"
    ],
    resource
)
when {
    !(context has dbox &&
      context.dbox has transition &&
      context.dbox.transition.provenance_clean)
};

@id("global_taint_transition_admin_approval")
@description("Allow declassify or endorse when accompanied by a kernel-verified one-time Release Approval.")
permit (
    principal,
    action in [
        Box::Action::"taint:declassify",
        Box::Action::"taint:endorse"
    ],
    resource
)
when {
    context has dbox &&
    context.dbox has transition &&
    context.dbox.transition.approval_verified
};

@id("role_env_redactor_declassify")
@description("Allow direct env-redactor principals to declassify objects carrying only secret:env classes.")
permit (
    principal,
    action == Box::Action::"taint:declassify",
    resource
)
when {
    context has dbox &&
    context.dbox.direct_roles.contains("env-redactor") &&
    context.dbox has transition &&
    !context.dbox.transition.from_conf_classes.isEmpty() &&
    ["secret:env"].containsAll(context.dbox.transition.from_conf_classes) &&
    context.dbox.transition.to_conf.isEmpty()
};

@id("outbox_block_unredacted_read")
@description("Block downstream agents from reading outbox files until declassification clears res_conf.")
forbid (
    principal,
    action == Box::Action::"fs:read",
    resource
)
when {
    context.input.path like "/workspace/outbox/*" &&
    context has dbox &&
    context.dbox has res_conf &&
    !context.dbox.res_conf.isEmpty()
}
unless {
    context.dbox.direct_roles.contains("env-redactor")
};"#;

const IN_SCOPE_GUARD_RULE: &str = r#"@id("delegation_out_of_scope")
@description("Deny requests outside the intersected scopes of the delegation chain.")
forbid (principal, action, resource)
when {
    context has dbox &&
    context.dbox has delegation &&
    !context.dbox.delegation.in_scope
};"#;

const RISKY_CHAIN_GUARD_RULE: &str = r#"@id("delegation_risky_chain")
@description("Deny requests when an upstream principal in the delegation chain is risky or quarantined.")
forbid (principal, action, resource)
when {
    context has dbox &&
    context.dbox has delegation &&
    context.dbox.risk >= 2
};"#;

const CONF_EGRESS_GUARD_RULE: &str = r#"@id("global_ifc_conf_egress_guard")
@description("Block outbound network and MCP egress carrying confidentiality labels unless every carried class is cleared for the target resource.")
forbid (
    principal,
    action in [
        Box::Action::"http:request",
        Box::Action::"net:connect",
        Box::Action::"websocket:connect",
        Box::Action::"mcp:call"
    ],
    resource
)
when {
    context has dbox &&
    !context.dbox.payload_conf_classes.isEmpty()
}
unless {
    context.dbox has res_tags &&
    context.dbox.res_tags.contains("res:vault") &&
    ["secret:env"].containsAll(context.dbox.payload_conf_classes) &&
    context.dbox.payload_integ_classes.isEmpty()
};"#;

const PROVENANCE_GUARD_RULE: &str = r#"@id("global_taint_transition_require_clean_provenance")
@description("Forbid declassify and endorse unless kernel provenance_clean holds.")
forbid (
    principal,
    action in [
        Box::Action::"taint:declassify",
        Box::Action::"taint:endorse"
    ],
    resource
)
when {
    !(context has dbox &&
      context.dbox has transition &&
      context.dbox.transition.provenance_clean)
};"#;

fn load_grimsel_schemas() -> (PolicySchema, ServiceSchema) {
    let (actions_src, events_src) = grimsel_schema_snapshot();
    let policy_schema = PolicySchema::from_cedarschema_str(actions_src)
        .expect("grimsel actions.cedarschema snapshot must parse");
    let service_schema = ServiceSchema::builder()
        .event_schema_str(events_src)
        .build()
        .expect("grimsel events.dwschema snapshot must parse");
    (policy_schema, service_schema)
}

fn is_valid_sha256_hex(hash: &str) -> bool {
    hash.len() == 64 && hash.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

#[tokio::test]
async fn source_span_and_finding_hash_accuracy() {
    let (policy_schema, service_schema) = load_grimsel_schemas();
    let cfg = AnalysisConfig::default();

    let bundle =
        CompiledDogwoodBundle::from_source(SPAN_TEST_POLICY, &service_schema, &policy_schema, &cfg)
            .expect("SPAN_TEST_POLICY must compile cleanly");

    let findings_first = run_static_defect_checks(&bundle, None, &cfg)
        .await
        .expect("first static defect scan must succeed");
    let findings_second = run_static_defect_checks(&bundle, None, &cfg)
        .await
        .expect("second static defect scan must succeed");

    // 1. Verify UnconditionalPermitBypassingTemporalGuard points to exact line 18 (cols 1..68).
    let bypass = findings_first
        .iter()
        .find(|f| f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard)
        .expect("must detect UnconditionalPermitBypassingTemporalGuard");
    assert_eq!(bypass.severity, Severity::High);
    let bypass_span = bypass
        .span
        .as_ref()
        .expect("bypass finding must carry SourceSpan");
    assert_eq!(bypass_span.start_line, 18);
    assert_eq!(bypass_span.end_line, 18);
    assert_eq!(bypass_span.start_col, 1);
    assert_eq!(bypass_span.end_col, 68);
    let bypass_slice = &SPAN_TEST_POLICY[bypass_span.start_byte..bypass_span.end_byte];
    assert_eq!(
        bypass_slice,
        r#"permit (principal, action == Box::Action::"shell:spawn", resource);"#
    );

    // 2. Verify UnsatisfiableTemporalGuard points to exact line 14 (cols 16..139).
    let unsat = findings_first
        .iter()
        .find(|f| f.kind == DefectKind::UnsatisfiableTemporalGuard)
        .expect("must detect UnsatisfiableTemporalGuard");
    assert_eq!(unsat.severity, Severity::High);
    let unsat_span = unsat
        .span
        .as_ref()
        .expect("unsat temporal guard finding must carry SourceSpan");
    assert_eq!(unsat_span.start_line, 14);
    assert_eq!(unsat_span.end_line, 14);
    assert_eq!(unsat_span.start_col, 16);
    assert_eq!(unsat_span.end_col, 139);
    let unsat_slice = &SPAN_TEST_POLICY[unsat_span.start_byte..unsat_span.end_byte];
    assert_eq!(
        unsat_slice,
        r#"formerly within 5m Box::Action::"taint:endorse"::request{} && !(formerly within 1h Box::Action::"taint:endorse"::request{})"#
    );

    // 3. Verify 64-char hex finding_hash determinism, distinctness, and JSON omission of span=None.
    assert!(is_valid_sha256_hex(&bypass.finding_hash));
    assert!(is_valid_sha256_hex(&unsat.finding_hash));
    assert_eq!(bypass.finding_hash, bypass.compute_hash());
    assert_eq!(unsat.finding_hash, unsat.compute_hash());
    assert_ne!(bypass.finding_hash, unsat.finding_hash);

    let bypass_second = findings_second
        .iter()
        .find(|f| f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard)
        .expect("second run must detect bypass");
    let unsat_second = findings_second
        .iter()
        .find(|f| f.kind == DefectKind::UnsatisfiableTemporalGuard)
        .expect("second run must detect unsat");
    assert_eq!(bypass.finding_hash, bypass_second.finding_hash);
    assert_eq!(unsat.finding_hash, unsat_second.finding_hash);

    // 4. Verify two distinct partial bypass rules on the same guarded rule produce distinct finding_hash values.
    let dual_bypass_policy = r#"
@id("guarded_fs_write")
permit (principal, action == Box::Action::"fs:write", resource)
when {
    temporal { formerly within 5m Box::Action::"taint:endorse"::request{} }
};

@id("bypass_tmp_a")
permit (principal, action == Box::Action::"fs:write", resource)
when {
    context.input.path like "/tmp/a/*"
};

@id("bypass_tmp_b")
permit (principal, action == Box::Action::"fs:write", resource)
when {
    context.input.path like "/tmp/b/*"
};
"#;
    let dual_bundle = CompiledDogwoodBundle::from_source(
        dual_bypass_policy,
        &service_schema,
        &policy_schema,
        &cfg,
    )
    .expect("dual bypass policy must compile cleanly");
    let dual_findings = run_static_defect_checks(&dual_bundle, None, &cfg)
        .await
        .expect("dual bypass defect scan must succeed");
    let partial_bypasses: Vec<&DefectFinding> = dual_findings
        .iter()
        .filter(|f| f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard)
        .collect();
    assert_eq!(
        partial_bypasses.len(),
        2,
        "must detect both distinct partial bypass rules: {partial_bypasses:?}"
    );
    assert_eq!(partial_bypasses[0].policy_id, partial_bypasses[1].policy_id);
    assert_eq!(partial_bypasses[0].envs, partial_bypasses[1].envs);
    assert_ne!(
        partial_bypasses[0].discriminator,
        partial_bypasses[1].discriminator
    );
    assert_ne!(
        partial_bypasses[0].finding_hash, partial_bypasses[1].finding_hash,
        "distinct bypass rules on the same guarded rule must produce distinct finding_hash values"
    );
    for f in &partial_bypasses {
        assert!(is_valid_sha256_hex(&f.finding_hash));
        assert_eq!(f.finding_hash, f.compute_hash());
    }

    let mut without_span: DefectFinding = bypass.clone();
    without_span.span = None;
    let json_without_span =
        serde_json::to_string(&without_span).expect("DefectFinding serialization must succeed");
    assert!(
        !json_without_span.contains("\"span\""),
        "JSON must omit \"span\" when span is None: {json_without_span}"
    );
}

#[tokio::test]
async fn presets_parse_and_validate_against_grimsel_schema() {
    let (policy_schema, service_schema) = load_grimsel_schemas();
    let presets = builtin_presets();
    assert_eq!(presets.len(), 3);

    for expected_id in [
        "grimsel-standard",
        "grimsel-secret-exfil-strict",
        "grimsel-delegation-guard",
    ] {
        let preset = get_preset(expected_id)
            .unwrap_or_else(|| panic!("builtin preset `{expected_id}` must exist"));
        assert_eq!(preset.id, expected_id);
        assert!(presets.iter().any(|p| p.id == expected_id));
    }

    let cfg = AnalysisConfig::default();
    let grimsel_standard = get_preset("grimsel-standard").expect("grimsel-standard preset");
    let secret_exfil_strict =
        get_preset("grimsel-secret-exfil-strict").expect("grimsel-secret-exfil-strict preset");
    let delegation_guard =
        get_preset("grimsel-delegation-guard").expect("grimsel-delegation-guard preset");

    let safe_bundle = CompiledDogwoodBundle::from_source(
        DELEGATION_AND_IFC_DW,
        &service_schema,
        &policy_schema,
        &cfg,
    )
    .expect("delegation_and_ifc.dw must compile with grimsel schema snapshot");

    // 1. grimsel-standard: compliant policy is proved clean across all 4 dimensions.
    let std_clean = check_data_perimeter(&safe_bundle, &grimsel_standard.config, &cfg)
        .await
        .expect("grimsel-standard on compliant policy must succeed");
    assert!(
        std_clean.clean && std_clean.violations.is_empty(),
        "grimsel-standard must prove delegation_and_ifc.dw clean: {std_clean}"
    );
    for dim in ["identity", "resource", "network", "flow"] {
        assert!(
            std_clean.dimension_scopes.contains_key(dim),
            "grimsel-standard must exercise dimension `{dim}`: {:?}",
            std_clean.dimension_scopes
        );
    }

    // 2. grimsel-standard: permissive policy triggers all 4 dimensions with VerifiedReplay and distinct check_ids.
    let all_4d_violating_policy = r#"
@id("loose_read")
permit (principal, action == Box::Action::"fs:read", resource)
when {
    context.input.path like "~/.ssh/*"
};

@id("loose_http")
permit (principal, action == Box::Action::"http:request", resource);

@id("loose_delete")
permit (principal, action == Box::Action::"fs:delete", resource);

@id("loose_declassify")
permit (principal, action == Box::Action::"taint:declassify", resource);
"#;
    let vuln_4d_bundle = CompiledDogwoodBundle::from_source(
        all_4d_violating_policy,
        &service_schema,
        &policy_schema,
        &cfg,
    )
    .expect("4D violating policy must compile");
    let std_vuln = check_data_perimeter(&vuln_4d_bundle, &grimsel_standard.config, &cfg)
        .await
        .expect("grimsel-standard on violating policy must succeed");
    assert!(!std_vuln.clean);

    for dim in [
        PerimeterDimension::Identity,
        PerimeterDimension::Resource,
        PerimeterDimension::Network,
        PerimeterDimension::Flow,
    ] {
        assert!(
            std_vuln.violations.iter().any(|v| {
                v.dimension == dim
                    && matches!(
                        &v.outcome,
                        CheckOutcome::Counterexample { witness }
                            if witness.status == WitnessStatus::VerifiedReplay
                    )
            }),
            "grimsel-standard must report VerifiedReplay violation for dimension `{dim}`: {std_vuln}"
        );
    }

    let check_ids: BTreeSet<&str> = std_vuln
        .violations
        .iter()
        .filter_map(|v| v.check_id.as_deref())
        .collect();
    for expected_check in [
        "identity:delegation_in_scope",
        "identity:max_delegation_hops",
        "identity:max_risk",
        "resource:sensitive_path",
        "network:egress_positive_conf_bound",
        "network:egress_conf_requires_target_tag",
        "network:egress_conf_requires_clean_integ",
        "flow:sink_integ_clearance",
        "flow:transition_provenance_clean",
        "flow:transition_authority",
        "flow:transition_from_conf_bound",
        "flow:context_completeness:dbox",
        "flow:context_completeness:dbox.transition",
    ] {
        assert!(
            check_ids.contains(expected_check),
            "grimsel-standard violations must include check_id `{expected_check}`, got: {check_ids:?}"
        );
    }

    let violation_hashes: BTreeSet<String> = std_vuln
        .violations
        .iter()
        .map(compute_perimeter_violation_hash)
        .collect();
    assert_eq!(
        violation_hashes.len(),
        std_vuln.violations.len(),
        "every (dimension, env, check_id) perimeter violation must have a collision-free hash"
    );
    assert!(violation_hashes.iter().all(|h| is_valid_sha256_hex(h)));

    // 3. grimsel-secret-exfil-strict: compliant zero-secret-egress policy is proved clean; DELEGATION_AND_IFC_DW violates strict zero-secret egress & temporal approval.
    let strict_exfil_clean_policy = r#"
@id("allow_readme_read")
permit (principal, action == Box::Action::"fs:read", resource)
when {
    context.input.path == "~/proj/README.md"
};

@id("strict_taint_declassify_approval")
permit (principal, action == Box::Action::"taint:declassify", resource)
when {
    context has dbox &&
    context.dbox has transition &&
    context.dbox.transition.provenance_clean &&
    context.dbox.transition.approval_verified
};

@id("allow_clean_declassified_http")
permit (principal, action == Box::Action::"http:request", resource)
when {
    context has dbox &&
    context.dbox.payload_conf_classes.isEmpty()
}
when temporal {
    (!Box::Action::"http:request"::response{} since within 15m Box::Action::"taint:declassify"::response{ callerPrincipal: principal }) &&
    (!Box::Action::"mcp:call"::response{} since within 15m Box::Action::"taint:declassify"::response{ callerPrincipal: principal })
};
"#;
    let strict_clean_bundle = CompiledDogwoodBundle::from_source(
        strict_exfil_clean_policy,
        &service_schema,
        &policy_schema,
        &cfg,
    )
    .expect("strict exfil compliant policy must compile");
    let strict_clean =
        check_data_perimeter(&strict_clean_bundle, &secret_exfil_strict.config, &cfg)
            .await
            .expect("grimsel-secret-exfil-strict on compliant policy must succeed");
    assert!(
        strict_clean.clean && strict_clean.violations.is_empty(),
        "grimsel-secret-exfil-strict must prove compliant policy clean: {strict_clean}"
    );
    for dim in ["resource", "network", "flow"] {
        assert!(
            strict_clean.dimension_scopes.contains_key(dim),
            "grimsel-secret-exfil-strict must exercise dimension `{dim}`"
        );
    }

    let strict_vuln = check_data_perimeter(&safe_bundle, &secret_exfil_strict.config, &cfg)
        .await
        .expect("grimsel-secret-exfil-strict on delegation_and_ifc.dw must succeed");
    assert!(!strict_vuln.clean);
    for (dim, cid) in [
        (PerimeterDimension::Resource, "resource:sensitive_path"),
        (PerimeterDimension::Network, "network:egress_conf_clearance"),
        (PerimeterDimension::Flow, "flow:temporal_approval"),
    ] {
        assert!(
            strict_vuln.violations.iter().any(|v| {
                v.dimension == dim
                    && v.check_id.as_deref() == Some(cid)
                    && matches!(
                        &v.outcome,
                        CheckOutcome::Counterexample { witness }
                            if witness.status == WitnessStatus::VerifiedReplay
                    )
            }),
            "grimsel-secret-exfil-strict must report VerifiedReplay violation `{cid}` on `{dim}`: {strict_vuln}"
        );
    }

    // 4. grimsel-delegation-guard: compliant policy is proved clean; missing in_scope guard violates Identity.
    let deleg_clean = check_data_perimeter(&safe_bundle, &delegation_guard.config, &cfg)
        .await
        .expect("grimsel-delegation-guard on compliant policy must succeed");
    assert!(
        deleg_clean.clean && deleg_clean.violations.is_empty(),
        "grimsel-delegation-guard must prove delegation_and_ifc.dw clean: {deleg_clean}"
    );

    let no_in_scope_src = DELEGATION_AND_IFC_DW.replace(IN_SCOPE_GUARD_RULE, "");
    let no_in_scope_bundle =
        CompiledDogwoodBundle::from_source(&no_in_scope_src, &service_schema, &policy_schema, &cfg)
            .expect("no-in-scope bundle must compile");
    let deleg_vuln = check_data_perimeter(&no_in_scope_bundle, &delegation_guard.config, &cfg)
        .await
        .expect("grimsel-delegation-guard on vulnerable policy must succeed");
    assert!(!deleg_vuln.clean);
    assert!(
        deleg_vuln.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Identity
                && v.check_id.as_deref() == Some("identity:delegation_in_scope")
                && matches!(
                    &v.outcome,
                    CheckOutcome::Counterexample { witness }
                        if witness.status == WitnessStatus::VerifiedReplay
                )
        }),
        "grimsel-delegation-guard must report VerifiedReplay identity:delegation_in_scope violation: {deleg_vuln}"
    );
}

#[tokio::test]
async fn delegation_and_ifc_safe_vs_vulnerable_acceptance() {
    let (policy_schema, service_schema) = load_grimsel_schemas();
    let cfg = AnalysisConfig::default();
    let grimsel_standard = get_preset("grimsel-standard").expect("grimsel-standard preset");
    let delegation_guard =
        get_preset("grimsel-delegation-guard").expect("grimsel-delegation-guard preset");

    // 1. Safe delegation_and_ifc.dw: validate, analyze, check_data_perimeter (grimsel-standard & grimsel-delegation-guard), and self check_implies (LiveUpdate).
    let safe_bundle = CompiledDogwoodBundle::from_source(
        DELEGATION_AND_IFC_DW,
        &service_schema,
        &policy_schema,
        &cfg,
    )
    .expect("delegation_and_ifc.dw must compile cleanly with grimsel schema snapshot");

    let safe_findings = run_static_defect_checks(&safe_bundle, None, &cfg)
        .await
        .expect("static defect check on safe delegation_and_ifc.dw must succeed");
    let safe_validate = ValidateReport::from_findings(safe_findings, Vec::new());
    assert!(
        safe_validate.clean,
        "safe delegation_and_ifc.dw must have zero High/Medium defects: {safe_validate}"
    );

    let budget = AccessSummaryBudget {
        max_dims: 4,
        max_queries: 32,
        ..AccessSummaryBudget::default()
    };
    let summaries = summarize_access(&safe_bundle, SigmaKind::Zero, &budget, &cfg)
        .await
        .expect("summarize_access on safe delegation_and_ifc.dw must succeed");
    assert!(
        !summaries.is_empty(),
        "summarize_access must produce RequestEnv summaries"
    );

    let safe_std_perim = check_data_perimeter(&safe_bundle, &grimsel_standard.config, &cfg)
        .await
        .expect("grimsel-standard perimeter check on safe delegation_and_ifc.dw must succeed");
    assert!(
        safe_std_perim.clean && safe_std_perim.violations.is_empty(),
        "safe delegation_and_ifc.dw must be clean under grimsel-standard: {safe_std_perim}"
    );

    let safe_deleg_perim = check_data_perimeter(&safe_bundle, &delegation_guard.config, &cfg)
        .await
        .expect(
            "grimsel-delegation-guard perimeter check on safe delegation_and_ifc.dw must succeed",
        );
    assert!(
        safe_deleg_perim.clean && safe_deleg_perim.violations.is_empty(),
        "safe delegation_and_ifc.dw must be clean under grimsel-delegation-guard: {safe_deleg_perim}"
    );

    let self_implies = check_implies(
        &safe_bundle,
        &safe_bundle,
        DeploymentSchedule::LiveUpdate { switch_at: 1 },
        &cfg,
    )
    .await
    .expect("self check_implies (LiveUpdate) must succeed");
    assert!(
        self_implies.passed,
        "safe delegation_and_ifc.dw must imply itself under LiveUpdate: {self_implies:?}"
    );

    // 2. Exact same deleted-in_scope variant: LiveUpdate check_implies AND both grimsel-delegation-guard and grimsel-standard perimeter checks detect the vulnerability with VerifiedReplay.
    assert!(
        DELEGATION_AND_IFC_DW.contains(IN_SCOPE_GUARD_RULE),
        "embedded delegation_and_ifc.dw must contain delegation_out_of_scope rule"
    );
    let vuln_no_in_scope_src = DELEGATION_AND_IFC_DW.replace(IN_SCOPE_GUARD_RULE, "");
    assert!(!vuln_no_in_scope_src.contains("delegation_out_of_scope"));

    let vuln_no_in_scope = CompiledDogwoodBundle::from_source(
        &vuln_no_in_scope_src,
        &service_schema,
        &policy_schema,
        &cfg,
    )
    .expect("vulnerable no-in-scope variant must compile");

    let live_diff = check_implies(
        &vuln_no_in_scope,
        &safe_bundle,
        DeploymentSchedule::LiveUpdate { switch_at: 1 },
        &cfg,
    )
    .await
    .expect("check_implies (LiveUpdate) comparing vulnerable -> safe must succeed");
    assert!(
        !live_diff.passed,
        "deleting delegation_out_of_scope must expand access relative to safe policy"
    );
    let has_verified_replay_cex = live_diff.env_outcomes.iter().any(|entry| {
        matches!(
            &entry.outcome,
            CheckOutcome::Counterexample { witness } if witness.status == WitnessStatus::VerifiedReplay
        )
    });
    assert!(
        has_verified_replay_cex,
        "vulnerable -> safe check_implies must produce a ReplayVerifier-verified TraceWitness: {live_diff:?}"
    );

    for (label, preset) in [
        ("grimsel-delegation-guard", &delegation_guard),
        ("grimsel-standard", &grimsel_standard),
    ] {
        let perim_res = check_data_perimeter(&vuln_no_in_scope, &preset.config, &cfg)
            .await
            .unwrap_or_else(|err| {
                panic!("{label} perimeter check on deleted-in_scope variant failed: {err}")
            });
        assert!(
            !perim_res.clean,
            "{label} must detect deleting delegation_out_of_scope"
        );
        assert!(
            perim_res.violations.iter().any(|v| {
                v.dimension == PerimeterDimension::Identity
                    && v.check_id.as_deref() == Some("identity:delegation_in_scope")
                    && matches!(
                        &v.outcome,
                        CheckOutcome::Counterexample { witness }
                            if witness.status == WitnessStatus::VerifiedReplay
                    )
            }),
            "{label} must report VerifiedReplay identity:delegation_in_scope violation: {perim_res}"
        );
    }

    // 2b. Secondary deletion checks:
    // - deleting delegation_risky_chain trips identity:max_risk,
    // - deleting global_ifc_conf_egress_guard trips network:egress_positive_conf_bound / target_tag / clean_integ,
    // - deleting global_taint_transition_require_clean_provenance trips flow:transition_provenance_clean.
    assert!(DELEGATION_AND_IFC_DW.contains(RISKY_CHAIN_GUARD_RULE));
    let vuln_no_risk_src = DELEGATION_AND_IFC_DW.replace(RISKY_CHAIN_GUARD_RULE, "");
    let vuln_no_risk = CompiledDogwoodBundle::from_source(
        &vuln_no_risk_src,
        &service_schema,
        &policy_schema,
        &cfg,
    )
    .expect("no-risk variant must compile");
    let no_risk_perim = check_data_perimeter(&vuln_no_risk, &grimsel_standard.config, &cfg)
        .await
        .expect("grimsel-standard on no-risk variant must succeed");
    assert!(
        no_risk_perim.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Identity
                && v.check_id.as_deref() == Some("identity:max_risk")
                && matches!(
                    &v.outcome,
                    CheckOutcome::Counterexample { witness }
                        if witness.status == WitnessStatus::VerifiedReplay
                )
        }),
        "deleting delegation_risky_chain must trip identity:max_risk: {no_risk_perim}"
    );

    assert!(DELEGATION_AND_IFC_DW.contains(CONF_EGRESS_GUARD_RULE));
    let vuln_no_egress_src = DELEGATION_AND_IFC_DW.replace(CONF_EGRESS_GUARD_RULE, "");
    let vuln_no_egress = CompiledDogwoodBundle::from_source(
        &vuln_no_egress_src,
        &service_schema,
        &policy_schema,
        &cfg,
    )
    .expect("no-egress-guard variant must compile");
    let no_egress_perim = check_data_perimeter(&vuln_no_egress, &grimsel_standard.config, &cfg)
        .await
        .expect("grimsel-standard on no-egress-guard variant must succeed");
    for (dim, cid) in [
        (
            PerimeterDimension::Network,
            "network:egress_positive_conf_bound",
        ),
        (
            PerimeterDimension::Network,
            "network:egress_conf_requires_target_tag",
        ),
        (
            PerimeterDimension::Network,
            "network:egress_conf_requires_clean_integ",
        ),
    ] {
        assert!(
            no_egress_perim.violations.iter().any(|v| {
                v.dimension == dim
                    && v.check_id.as_deref() == Some(cid)
                    && matches!(
                        &v.outcome,
                        CheckOutcome::Counterexample { witness }
                            if witness.status == WitnessStatus::VerifiedReplay
                    )
            }),
            "deleting global_ifc_conf_egress_guard must trip `{cid}` on `{dim}`: {no_egress_perim}"
        );
    }

    assert!(DELEGATION_AND_IFC_DW.contains(PROVENANCE_GUARD_RULE));
    let vuln_no_prov_src = DELEGATION_AND_IFC_DW.replace(PROVENANCE_GUARD_RULE, "");
    let vuln_no_prov = CompiledDogwoodBundle::from_source(
        &vuln_no_prov_src,
        &service_schema,
        &policy_schema,
        &cfg,
    )
    .expect("no-provenance-guard variant must compile");
    let no_prov_perim = check_data_perimeter(&vuln_no_prov, &grimsel_standard.config, &cfg)
        .await
        .expect("grimsel-standard on no-provenance-guard variant must succeed");
    assert!(
        no_prov_perim.violations.iter().any(|v| {
            v.dimension == PerimeterDimension::Flow
                && v.check_id.as_deref() == Some("flow:transition_provenance_clean")
                && matches!(
                    &v.outcome,
                    CheckOutcome::Counterexample { witness }
                        if witness.status == WitnessStatus::VerifiedReplay
                )
        }),
        "deleting global_taint_transition_require_clean_provenance must trip flow:transition_provenance_clean: {no_prov_perim}"
    );

    // 3. Vulnerable variant introducing an unconditional permit bypassing a temporal guard.
    let vuln_bypass_src = format!(
        "{DELEGATION_AND_IFC_DW}\n\n\
         @id(\"guarded_shell_spawn\")\n\
         permit (principal, action == Box::Action::\"shell:spawn\", resource)\n\
         when {{\n\
             context has dbox &&\n\
             context.dbox.integ_classes.isEmpty() &&\n\
             !(context.dbox has delegation)\n\
         }}\n\
         when temporal {{ formerly within 5m Box::Action::\"taint:endorse\"::request{{}} }};\n\n\
         permit (principal, action == Box::Action::\"shell:spawn\", resource);\n"
    );
    let vuln_bypass =
        CompiledDogwoodBundle::from_source(&vuln_bypass_src, &service_schema, &policy_schema, &cfg)
            .expect("vulnerable unconditional bypass variant must compile");

    let bypass_findings = run_static_defect_checks(&vuln_bypass, None, &cfg)
        .await
        .expect("static defect checks on vulnerable bypass variant must succeed");
    let bypass = bypass_findings
        .iter()
        .find(|f| f.kind == DefectKind::UnconditionalPermitBypassingTemporalGuard)
        .expect("vulnerable bypass variant must trigger UnconditionalPermitBypassingTemporalGuard");
    assert_eq!(bypass.severity, Severity::High);
    assert!(is_valid_sha256_hex(&bypass.finding_hash));
    assert_eq!(bypass.finding_hash, bypass.compute_hash());
    let span = bypass
        .span
        .as_ref()
        .expect("High bypass defect must populate SourceSpan");
    assert_eq!(
        &vuln_bypass_src[span.start_byte..span.end_byte],
        r#"permit (principal, action == Box::Action::"shell:spawn", resource);"#
    );
    assert!(
        bypass
            .witnesses
            .iter()
            .any(|w| w.status == WitnessStatus::VerifiedReplay),
        "High bypass defect must include a VerifiedReplay witness: {bypass}"
    );
}

fn sibling_grimsel_dir() -> Option<std::path::PathBuf> {
    let candidate = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../grimsel");
    candidate.is_dir().then_some(candidate)
}

#[tokio::test]
async fn shipped_and_example_packs_pass_validate_and_perimeter_under_default_partitioned_mode() {
    use clap::Parser;
    use grimsel_analyzer::PerimeterReport;
    use grimsel_analyzer::cli::{Cli, EXIT_FINDING, EXIT_OK, execute};
    use grimsel_symcc::EngineMode;

    let Some(grimsel_root) = sibling_grimsel_dir() else {
        eprintln!("skipping dual-repo pack acceptance test: sibling grimsel checkout not present");
        return;
    };

    let tmp_dir = std::env::temp_dir().join(format!(
        "grimsel_analyzer_shipped_pack_gate_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("create temp dir");

    // 1. Exact shipped policy pack (`deploy/dbox-server/policies/*.dw` + `registry.toml`).
    let policies_dir = grimsel_root.join("deploy/dbox-server/policies");
    let shipped_registry = grimsel_root.join("deploy/dbox-server/registry.toml");
    let mut dw_files: Vec<std::path::PathBuf> = std::fs::read_dir(&policies_dir)
        .expect("read shipped policies dir")
        .filter_map(|entry| {
            let p = entry.ok()?.path();
            (p.extension().and_then(|e| e.to_str()) == Some("dw")).then_some(p)
        })
        .collect();
    dw_files.sort();
    assert!(
        !dw_files.is_empty(),
        "shipped deploy/dbox-server/policies must contain .dw files"
    );

    let mut assembled_shipped = String::new();
    for path in &dw_files {
        let content = std::fs::read_to_string(path).expect("read shipped .dw");
        if !assembled_shipped.is_empty() {
            assembled_shipped.push_str("\n\n");
        }
        assembled_shipped.push_str(&content);
    }
    let assembled_path = tmp_dir.join("shipped_assembled.dw");
    std::fs::write(&assembled_path, &assembled_shipped).expect("write assembled shipped policy");

    let cli_val_shipped = Cli::try_parse_from([
        "grimsel-analyzer",
        "--grimsel-schema",
        "--format",
        "json",
        "validate",
        "--policy",
        assembled_path.to_str().unwrap(),
        "--registry",
        shipped_registry.to_str().unwrap(),
    ])
    .expect("parse shipped validate CLI");
    let (val_code, val_stdout) = execute(cli_val_shipped)
        .await
        .expect("shipped pack validate must execute");
    assert_eq!(
        val_code, EXIT_OK,
        "exact shipped pack must pass validate cleanly: {val_stdout}"
    );
    let val_report: ValidateReport =
        serde_json::from_str(&val_stdout).expect("decode shipped ValidateReport");
    assert!(val_report.clean && val_report.findings.is_empty());

    let cli_perim_shipped = Cli::try_parse_from([
        "grimsel-analyzer",
        "--grimsel-schema",
        "--format",
        "json",
        "perimeter",
        "--preset",
        "grimsel-standard",
        "--policy",
        assembled_path.to_str().unwrap(),
        "--registry",
        shipped_registry.to_str().unwrap(),
    ])
    .expect("parse shipped perimeter CLI");
    let (perim_code, perim_stdout) = execute(cli_perim_shipped)
        .await
        .expect("shipped pack perimeter must execute");
    assert_eq!(
        perim_code, EXIT_OK,
        "exact shipped pack must pass perimeter --preset grimsel-standard under default Partitioned mode: {perim_stdout}"
    );
    let perim_report: PerimeterReport =
        serde_json::from_str(&perim_stdout).expect("decode shipped PerimeterReport");
    assert!(perim_report.clean && perim_report.violations.is_empty());
    assert_eq!(
        perim_report
            .dimension_scopes
            .get("flow")
            .map(|s| s.engine_mode),
        Some(EngineMode::Partitioned),
        "shipped pack perimeter must default to EngineMode::Partitioned: {:?}",
        perim_report.dimension_scopes
    );

    // 2. Wildcard agent validation against the exact shipped registry.toml.
    let wc_policy_path = tmp_dir.join("wildcard_agent.dw");
    std::fs::write(
        &wc_policy_path,
        r#"permit(principal == Box::Agent::"paseo-grimsel-demo", action == Box::Action::"fs:read", resource);"#,
    )
    .expect("write wildcard policy");
    let cli_wc = Cli::try_parse_from([
        "grimsel-analyzer",
        "--grimsel-schema",
        "--format",
        "json",
        "validate",
        "--policy",
        wc_policy_path.to_str().unwrap(),
        "--registry",
        shipped_registry.to_str().unwrap(),
    ])
    .expect("parse wildcard validate");
    let (wc_code, wc_stdout) = execute(cli_wc).await.expect("wildcard validate");
    assert_eq!(
        wc_code, EXIT_OK,
        "wildcard fallback agent `paseo-grimsel-demo` must pass with 0 findings: {wc_stdout}"
    );

    let rogue_policy_path = tmp_dir.join("rogue_agent.dw");
    std::fs::write(
        &rogue_policy_path,
        r#"permit(principal == Box::Agent::"unknown-rogue", action == Box::Action::"fs:read", resource);"#,
    )
    .expect("write rogue policy");
    let cli_rogue = Cli::try_parse_from([
        "grimsel-analyzer",
        "--grimsel-schema",
        "--format",
        "json",
        "validate",
        "--policy",
        rogue_policy_path.to_str().unwrap(),
        "--registry",
        shipped_registry.to_str().unwrap(),
    ])
    .expect("parse rogue validate");
    let (rogue_code, rogue_stdout) = execute(cli_rogue).await.expect("rogue validate");
    assert_eq!(
        rogue_code, EXIT_FINDING,
        "undeclared rogue agent must fail validate: {rogue_stdout}"
    );
    assert!(
        rogue_stdout.contains("unknown-rogue"),
        "finding must identify undeclared agent `unknown-rogue`: {rogue_stdout}"
    );

    // 3. Exact example pack (`examples/delegation_and_ifc.dw` + `examples/registry.toml`).
    let example_policy = grimsel_root.join("examples/delegation_and_ifc.dw");
    let example_registry = grimsel_root.join("examples/registry.toml");

    let cli_val_ex = Cli::try_parse_from([
        "grimsel-analyzer",
        "--grimsel-schema",
        "--format",
        "json",
        "validate",
        "--policy",
        example_policy.to_str().unwrap(),
        "--registry",
        example_registry.to_str().unwrap(),
    ])
    .expect("parse example validate CLI");
    let (ex_val_code, ex_val_stdout) = execute(cli_val_ex)
        .await
        .expect("example validate must execute");
    assert_eq!(
        ex_val_code, EXIT_OK,
        "exact example pack must pass validate cleanly: {ex_val_stdout}"
    );
    let ex_val_report: ValidateReport =
        serde_json::from_str(&ex_val_stdout).expect("decode example ValidateReport");
    assert!(ex_val_report.clean && ex_val_report.findings.is_empty());

    let cli_perim_ex = Cli::try_parse_from([
        "grimsel-analyzer",
        "--grimsel-schema",
        "--format",
        "json",
        "perimeter",
        "--preset",
        "grimsel-standard",
        "--policy",
        example_policy.to_str().unwrap(),
        "--registry",
        example_registry.to_str().unwrap(),
    ])
    .expect("parse example perimeter CLI");
    let (ex_perim_code, ex_perim_stdout) = execute(cli_perim_ex)
        .await
        .expect("example perimeter must execute");
    assert_eq!(
        ex_perim_code, EXIT_OK,
        "exact example pack must pass perimeter --preset grimsel-standard under default Partitioned mode: {ex_perim_stdout}"
    );
    let ex_perim_report: PerimeterReport =
        serde_json::from_str(&ex_perim_stdout).expect("decode example PerimeterReport");
    assert!(ex_perim_report.clean && ex_perim_report.violations.is_empty());
    assert_eq!(
        ex_perim_report
            .dimension_scopes
            .get("flow")
            .map(|s| s.engine_mode),
        Some(EngineMode::Partitioned),
        "example pack perimeter must default to EngineMode::Partitioned: {:?}",
        ex_perim_report.dimension_scopes
    );

    // 4. Schema v2.1.0 snapshot parity check against dbox-server schema.rs.
    let server_schema_rs =
        std::fs::read_to_string(grimsel_root.join("crates/dbox-server/src/schema.rs"))
            .expect("read server schema.rs");
    let (snap_actions, _) = grimsel_schema_snapshot();
    for expected_decl in [
        "from_integ_classes: Set<String>",
        "removed_integ_classes: Set<String>",
        "clearance?: Set<String>",
        "res_tags?: Set<String>",
        r#"action "operation:review_status""#,
    ] {
        assert!(
            server_schema_rs.contains(expected_decl) && snap_actions.contains(expected_decl),
            "v2.1.0 schema contract token `{expected_decl}` must match between server and analyzer snapshot"
        );
    }

    let _ = std::fs::remove_dir_all(&tmp_dir);
}
