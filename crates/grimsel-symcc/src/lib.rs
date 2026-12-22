//! `grimsel-symcc`：Dogwood 策略的符号编译、四级可判定求解、SMT 代理桥接与原生重放门禁核心库。

pub mod bundle;
pub mod classifier;
pub mod config;
pub mod encoder;
pub mod queries;
pub mod session;
pub mod sexpr;
pub mod solver;
pub mod tier;
pub mod verifier;
pub mod witness;

#[cfg(test)]
mod tests;

/// Deserializes `u128` fields safely even inside serde internally-tagged enums
/// (`#[serde(tag = "...")]`), where serde's private `Content` buffer rejects
/// direct `deserialize_u128`.
pub(crate) fn deserialize_u128_compat<'de, D>(
    deserializer: D,
) -> std::result::Result<u128, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct U128CompatVisitor;

    impl serde::de::Visitor<'_> for U128CompatVisitor {
        type Value = u128;

        fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            formatter.write_str("a non-negative integer or decimal string representing u128")
        }

        fn visit_u64<E>(self, v: u64) -> std::result::Result<Self::Value, E> {
            Ok(u128::from(v))
        }

        fn visit_i64<E>(self, v: i64) -> std::result::Result<Self::Value, E>
        where
            E: serde::de::Error,
        {
            u128::try_from(v).map_err(|_| E::custom(format!("expected non-negative u128, got {v}")))
        }

        fn visit_u128<E>(self, v: u128) -> std::result::Result<Self::Value, E> {
            Ok(v)
        }

        fn visit_str<E>(self, v: &str) -> std::result::Result<Self::Value, E>
        where
            E: serde::de::Error,
        {
            v.parse::<u128>()
                .map_err(|err| E::custom(format!("invalid u128 string '{v}': {err}")))
        }
    }

    deserializer.deserialize_any(U128CompatVisitor)
}

pub use bundle::{
    CompiledDogwoodBundle, CompiledEnvBundle, CompiledRule, ExecutableTemporalLeaf,
    LeafScopeConstraint, SourceCompileContext, compute_horizon_secs, normalize_unorder_timepoints,
    validate_temporal_windows,
};
pub use classifier::{
    BoundCertificate, ConvexBoxAnalysis, DEFAULT_MEM0_COMPLETE_K_CAP, GreenlightVerdict,
    I64_MIN_ABS_U64, LeafPolarity, Mem0Classification, Mem0RejectReason, QueryContributionSpec,
    SoundFlatBound, compute_integer_cone_j, compute_sound_flat_bound,
    detect_policy_spelling_sensitivity, domain_was_narrowed, effective_symbolic_domain,
    map_to_greenlight_verdict,
};
pub use config::{
    AnalysisConfig, ClockDiscipline, DecisionMode, EngineMode, Error, MirrorMode, QueryDomain,
    ReplayBudget, RequestEnvSummary, Result, Tier2Config,
};
pub use queries::{
    FlowQuerySpec, QuotaRaceQuerySpec, action_parts_match_spec, action_spec_matches,
    sig_matches_action_spec, solve_cross_partition_bleed, solve_flow_perimeter_query,
    solve_quota_race_query,
};
pub use session::{
    CompiledBaseScript, CoreScopeKey, CoreValidity, EnvIncrementalSession, IncrementalCheckResult,
    LearnedCore, PlatformContractConfig, ScopedCoreCache, SessionMetrics, StepPlatformVars,
    UnsatCoreStatus, emit_platform_contract_axioms, parse_unsat_assumptions_strict,
};
pub use solver::{
    CapturedCedarBlock, Cvc5ProcessConfig, DOGWOOD_ANCHOR_PREFIX, DOGWOOD_EXT_PREFIX,
    JoinedProxySolver, ProxyCheckResult, RESERVED_SMT_SYMBOLS, SmtFrame, capture_cedar_block,
    resolve_cvc5_path, resolve_cvc5_path_with,
};
pub use tier::{
    BucketAgeRange, CheckOutcome, ComparisonKind, ComparisonReport, CustomEnvQuery,
    DecidableFragment, EnvComparisonOutcome, EnvQueryMode, MultiplicitySlotSchedule, ProofScope,
    TierCertificate, TierLevel, classify_bundle, classify_bundle_for_query, classify_bundles_pair,
    classify_bundles_pair_for_query,
};
pub use verifier::{
    CustomQuerySessionOutput, EnvCustomQuerySession, solve_env_custom_query,
    solve_env_custom_query_with_core, solve_env_custom_query_with_session,
};
pub use witness::{
    DecisionKind, DeploymentSchedule, ProviderArgPath, ProviderModelTier, ReplayRunOutcome,
    ReplaySideSpec, ReplayVerifier, SideReplayVerdict, TraceWitness, WitnessEntity, WitnessEvent,
    WitnessStatus, apply_decision_mode, normalize_provider_arg_path,
};

// ---------------------------------------------------------------------------
// 7 项高层验证 API
// ---------------------------------------------------------------------------

/// 检查 $\Theta_\Omega \land \mathrm{Err}_P$：验证策略集 $P$ 在声明域上永不触发外层或 Cedar 运行时错误。
pub async fn check_never_errors(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    verifier::check_never_errors_impl(bundle, config).await
}

/// 检查 $\Theta_\Omega \land \neg A_P$：验证策略集 $P$ 在声明域上恒允许。
pub async fn check_always_allows(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    verifier::check_always_allows_impl(bundle, config).await
}

/// 检查 $\Theta_\Omega \land A_P$：验证策略集 $P$ 在声明域上恒拒绝。
pub async fn check_always_denies(
    bundle: &CompiledDogwoodBundle,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    verifier::check_always_denies_impl(bundle, config).await
}

/// 检查 $\Theta_\Omega \land A_P \land \neg A_Q$：在两侧 `RequestEnv` 并集上逐环境验证 $P \Rightarrow Q$。
pub async fn check_implies(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<ComparisonReport> {
    verifier::compare_bundles(lhs, rhs, ComparisonKind::Implies, schedule, config).await
}

/// 检查 $\Theta_\Omega \land (A_P \oplus A_Q)$：在两侧 `RequestEnv` 并集上逐环境验证两套策略授权等价。
pub async fn check_equivalent(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<ComparisonReport> {
    verifier::compare_bundles(lhs, rhs, ComparisonKind::Equivalent, schedule, config).await
}

/// 检查 $\Theta_\Omega \land A_P \land A_Q$：在两侧 `RequestEnv` 并集上逐环境验证两套策略允许集互不相交。
pub async fn check_disjoint(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    schedule: DeploymentSchedule,
    config: &AnalysisConfig,
) -> Result<ComparisonReport> {
    verifier::compare_bundles(lhs, rhs, ComparisonKind::Disjoint, schedule, config).await
}

/// 检查 $\Theta_\Omega \land \mathrm{Reach}_{r,\ell} \land b_\ell$：验证规则 `rule_id` 中时序叶 `leaf_id` 可达且可满足。
pub async fn check_temporal_satisfiable(
    bundle: &CompiledDogwoodBundle,
    rule_id: &str,
    leaf_id: &str,
    config: &AnalysisConfig,
) -> Result<CheckOutcome> {
    verifier::check_temporal_satisfiable_impl(bundle, rule_id, leaf_id, config).await
}
