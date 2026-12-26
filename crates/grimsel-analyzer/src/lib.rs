//! `grimsel-analyzer`: Five-dimensional stratified abstraction, four-dimensional data perimeter
//! verification, and static defect diagnostics for Dogwood temporal policies.

pub mod cli;
pub mod perimeter;
pub mod presets;
pub mod report;
pub mod sa;

pub use grimsel_symcc;

pub use perimeter::{
    AgentMatchKind, BundleDocumentSpan, BundleFieldImpactSummary, BundlePolicyBindings,
    BundlePolicyDocument, BundleRuntimeControls, CanonicalBundleInputs,
    DEFAULT_MAX_SEALED_CONTEXT_BYTES, DEFAULT_PRIVATE_SUSPEND_TIMEOUT_MS,
    DirectRoleTransitionRule, FlowPerimeter, GlobApproxMode, IdentityPerimeter,
    MAX_PRIVATE_SUSPEND_TIMEOUT_MS, MIN_PRIVATE_SUSPEND_TIMEOUT_MS, NetworkPerimeter,
    PerimeterConfig, PrivatePlaneCheckEvaluation, QuotaRuleConfig, RegistryAgentEntry,
    RegistryAgentPlane, RegistryConsistencyConfig, RegistryEndpointSpec, RegistryResourceEntry,
    RegistryRoleEntry, RegistryRolesDecl, RequiredContextAttrRule, ResolvedAgentRoles,
    ResourcePerimeter, SinkClearanceTarget, StaticExemptionDecl, TransitionGuardConfig,
    annotate_findings_with_document_spans, annotate_perimeter_report_with_document_spans,
    annotate_span_with_document_spans, canonical_bundle_inputs_digest,
    canonicalize_effective_roles, check_cross_partition_state_bleed, check_data_perimeter,
    check_data_perimeter_with_cached_private_plane, check_policy_bindings_consistency_findings,
    check_policy_bindings_consistency_into_perimeter, check_policy_registry_consistency_findings,
    check_response_based_rate_limit_race, check_shadowed_forbid, check_temporal_guard_degeneracy,
    check_unconditional_permit_bypass, compile_registry_glob_term,
    evaluate_private_plane_consistency, evaluate_private_plane_consistency_with_exemptions,
    is_wildcard_agent_id, registry_glob_match, run_static_defect_checks,
    run_static_defect_checks_with_cached_private_plane,
};
pub use presets::{
    BundleSchemaCompatibility, GRIMSEL_ACTIONS_CEDARSCHEMA_SNAPSHOT,
    GRIMSEL_EVENTS_DWSCHEMA_SNAPSHOT, GRIMSEL_SCHEMA_VERSION, PerimeterPreset, builtin_presets,
    canonicalize_cedar_schema_for_digest, canonicalize_event_schema_for_digest,
    cedar_schemas_equivalent, check_bundle_schema_compatibility, event_schemas_equivalent,
    get_preset, grimsel_schema_snapshot, is_grimsel_action_schema,
};
pub use report::{
    AnalyzeReport, ComparisonKind, ComparisonReport, DefectFinding, DefectKind,
    EnvComparisonOutcome, GreenlightVerdict, PerimeterDimension, PerimeterReport,
    PerimeterViolation, Severity, SourceLineIndex, SourceSpan, ValidateReport,
    comparison_greenlight_verdicts, compute_finding_hash, compute_finding_hash_with_discriminator,
    compute_perimeter_violation_hash, format_comparison_text, map_validation_entry_error,
    outcome_greenlight_verdict, validation_error_finding,
};
pub use sa::{
    AccessSummaryBudget, AccessSummaryResult, AxisFamily, BfsStepTrace, CeilingExportOptions,
    CompiledPredicateTerm, CubeStatus, DimPriority, DimensionTrace, DualOracle, EnvLatticeBundle,
    EnvTrace, LatticeNode, LatticeNodeTrace, MinimalityCertificate, MinimalityDeletionGuarantee,
    MinimalityIrredundancyCert, MinimalityMode, ProjectionReport, RefineDecision, SaTraceReport,
    SigmaKind, SummaryCube, TOP_LABEL, TemporalLattice, TemporalLatticeKind,
    ancestor_lift_candidates, build_dim_exclusion_assumptions, compute_deepest_coords,
    compute_dual_mode_cube_exclusivity_term, deepest_node_in_dim, export_ceiling,
    export_ceiling_with_options, export_ceiling_with_schema, export_static_projection_ceiling,
    export_static_projection_ceiling_with_schema, m1_keep_maximal_antichain,
    m2_serial_prune_redundant, m2_serial_prune_with_bundle, m2_serial_prune_with_mode,
    project_cond_to_may, select_refine_dims_from_core, summarize_access,
    summarize_access_with_trace, summarize_all_tiers, summarize_all_tiers_with_trace,
};
