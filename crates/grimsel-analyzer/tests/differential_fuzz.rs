//! 双层差分模糊压测与四重健全性验真套件（F1–F9 全片段覆盖 + Ceiling 过近似精度评测）。
//!
//! - 第一层：默认 `cargo test` 执行的快速全片段回归套件（F1–F9 快速回归，每族含随机策略 AST 与对抗迹）。
//! - 第二层：`#[ignore]` 标记的发布级多随机种子差分压测：
//!   默认 5 组独立种子 × 9 族 × 2,250 迹 = **101,250 条**原生迹（>= 100,000 条），
//!   每条目标路由（`Tier0ZeroHistory`、`FlatMultiplicity`、`BapaDistinct`、`SmallTraceMem0`、
//!   `PropositionalClockMonitor`、`HorizonDensityBounded`、`Tier3BoundedK`、`PureCompiledSmt`、
//!   `LiveUpdate`）均通过分层随机策略生成器命中 >= 20 次，并导出 `docs/benchmarks/fuzz-summary.json`。
//!
//! 环境变量控制（支持快速 smoke 验证与自定义规模）：
//! - `FUZZ_SMOKE=1`：快速烟雾模式（1 种子、每族 30 迹、每族 2 条随机策略 AST、精简矩阵）；
//! - `FUZZ_SEEDS`：种子数（如 `1`/`5`）或逗号分隔的十进制/十六进制 `u64` 种子列表；
//! - `FUZZ_TRACES_PER_FAMILY`：每个种子下每个族群生成的随机迹数；
//! - `FUZZ_RANDOM_POLICIES_PER_FAMILY`：每个种子下每个族群生成的随机策略 AST 数；
//! - `FUZZ_SOLVER_TIMEOUT_MS`：统一求解器单次查询超时（默认 `60000` ms）；
//! - `FUZZ_MAX_THREADS`：并发工作线程上限（默认按 CPU 核数在 `2..=12` 之间自适应）；
//! - `FUZZ_SUMMARY_OUT`：覆盖摘要 JSON 输出路径（默认 `docs/benchmarks/fuzz-summary.json`）。
//!
//! 四重端到端健全性神谕与过近似精度统计：
//! 1. 无界 `Proved` 健全性：对抗随机迹上原生 `dogwood_language::Authorizer` 零违例；
//! 2. `Counterexample` 回放精确性：`WitnessStatus::VerifiedReplay` 独立重放零失配；
//! 3. 跨引擎 Cedar 红线过近似与精度：仅从 `SigmaKind::Cond` / `SigmaKind::May` 导出（严禁 `SigmaKind::Zero`），
//!    在 `DogwoodAllow` 分支核验单向健全性（`DogwoodAllow && !CedarAllow` 计为 `ceiling_soundness_mismatches`），
//!    在 `DogwoodDeny` 分支统计 `dogwood_deny_total`、`ceiling_overapprox_allow`（`DogwoodDeny && CedarAllow`）
//!    及过近似额外放行率 `ceiling_overapprox_rate = ceiling_overapprox_allow / dogwood_deny_total`；
//! 4. 跨层一致性：强制 `Tier3BoundedK(6)` 若检出原生 `VerifiedReplay` 反例，全栈 Tier-1/Tier-2 绝不可返回无界 `Proved`。

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;
use std::sync::{Arc, Mutex};
use std::time::Instant;

use cedar_policy::{
    Authorizer as CedarAuthorizer, Decision as CedarDecision, Entities as CedarEntities, EntityUid,
    PolicySet as CedarPolicySet,
};
use cedar_policy_core::ast::Policy as CorePolicy;
use cedar_policy_symcc::term::{Term, TermVar};
use cedar_policy_symcc::term_factory;
use cedar_policy_symcc::term_type::TermType;
use dogwood_language::temporal_ast::{
    AggExpr, AggExprKind, CmpOp, Condition, ConditionKind, Predicate, Term as TemporalTerm,
    WithinSpec,
};
use dogwood_language::{
    Authorizer, Event, EventPinRoot, InMemoryTemporalEngine, LoweredPolicySet, PartitionKey,
    PolicySchema, ProviderDeclarations, Rejection, ServiceSchema, TemporalBindings, TemporalEngine,
    TemporalField, Value,
};
use grimsel_analyzer::perimeter::{
    FlowPerimeter, IdentityPerimeter, NetworkPerimeter, PerimeterConfig, QuotaRuleConfig,
    ResourcePerimeter, StaticExemptionDecl, check_data_perimeter, run_static_defect_checks,
};
use grimsel_analyzer::report::{DefectKind, PerimeterDimension, Severity};
use grimsel_analyzer::sa::{
    AccessSummaryBudget, AccessSummaryResult, CubeStatus, SigmaKind, SummaryCube, TOP_LABEL,
    export_ceiling, export_static_projection_ceiling, summarize_access,
};
use grimsel_symcc::encoder::tier3::encode_tier3_bounded;
use grimsel_symcc::encoder::{
    CedarBridge, EventUniverse, SmtEmitter, assert_provider_bindings_no_error,
    build_cedar_anchor_plan, bundle_env_provider_tier, emit_dual_side_cedar_bridge,
    emit_provider_constraints, smt_and_many, smt_or_many,
};
use grimsel_symcc::session::CompiledBaseScript;
use grimsel_symcc::sexpr::{
    collect_literal_entities_from_items, index_cedar_items_with_schema, rename_cedar_block,
};
use grimsel_symcc::solver::{
    Cvc5ProcessConfig, DOGWOOD_ANCHOR_PREFIX, JoinedProxySolver, ProxyCheckResult,
    capture_cedar_block, resolve_cvc5_path,
};
use grimsel_symcc::{
    AnalysisConfig, BoundCertificate, CheckOutcome, ClockDiscipline, ComparisonReport,
    CompiledDogwoodBundle, CompiledEnvBundle, DecidableFragment, DecisionKind, DecisionMode,
    DeploymentSchedule, EngineMode, ExecutableTemporalLeaf, MirrorMode, ProofScope,
    ProviderModelTier, QueryDomain, Tier2Config, TierLevel, TraceWitness, WitnessStatus,
    apply_decision_mode, check_always_denies, check_disjoint, check_equivalent, check_implies,
    check_never_errors, classify_bundle, solve_cross_partition_bleed,
};
use serde::Serialize;
use sha2::{Digest, Sha256};

const MASTER_SEED: u64 = 0x5A5E_2026_D060_0F05;
const DEFAULT_RELEASE_SEEDS: [u64; 5] = [
    0x5A5E_2026_D060_0F05,
    0x7B31_91A4_C8E2_3D17,
    0x9C44_E2F8_13A7_6B29,
    0xBE57_341C_5E90_9A3B,
    0xDF6A_8520_A974_C84D,
];
const FUZZ_SOLVER_TIMEOUT_MS: u64 = 60_000;
const DEFAULT_RELEASE_TRACES_PER_FAMILY_PER_SEED: usize = 2_250;
const DEFAULT_RELEASE_RANDOM_POLICIES_PER_FAMILY_PER_SEED: usize = 5;

const ENTITY_TYPE_WHITELIST: [&str; 19] = [
    "Fuzz::Agent",
    "Fuzz::Account",
    "Fuzz::Org",
    "Perim::Agent",
    "Perim::Resource",
    "Perim::Org",
    "Cm::Agent",
    "Cm::Gateway",
    "Bapa::Agent",
    "Bapa::Gateway",
    "Rhai::Agent",
    "Rhai::Gateway",
    "Rhai::User",
    "Rhai::Doc",
    "Hier::User",
    "Hier::Team",
    "Hier::Org",
    "Hier::Role",
    "Hier::Resource",
];

fn effective_solver_timeout_ms() -> u64 {
    std::env::var("FUZZ_SOLVER_TIMEOUT_MS")
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(FUZZ_SOLVER_TIMEOUT_MS)
}

fn fuzz_config() -> AnalysisConfig {
    AnalysisConfig {
        solver_timeout_ms: effective_solver_timeout_ms(),
        ..AnalysisConfig::default()
    }
}

#[derive(Debug, Clone)]
struct CampaignConfig {
    seeds: Vec<u64>,
    traces_per_family_per_seed: usize,
    random_policies_per_family_per_seed: usize,
    full_matrix: bool,
    solver_timeout_ms: u64,
    max_threads: usize,
    summary_out_override: Option<PathBuf>,
    is_default_full_release: bool,
}

fn parse_seed_token(raw: &str) -> u64 {
    let s = raw.trim();
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
            .unwrap_or_else(|e| panic!("非法十六进制 FUZZ_SEEDS 项 `{s}`: {e}"))
    } else {
        s.parse::<u64>()
            .unwrap_or_else(|e| panic!("非法十进制 FUZZ_SEEDS 项 `{s}`: {e}"))
    }
}

fn parse_campaign_config() -> CampaignConfig {
    let smoke = std::env::var("FUZZ_SMOKE")
        .ok()
        .is_some_and(|v| matches!(v.trim().to_ascii_lowercase().as_str(), "1" | "true" | "yes"));

    let seeds_env = std::env::var("FUZZ_SEEDS").ok();
    let traces_env = std::env::var("FUZZ_TRACES_PER_FAMILY").ok();
    let rand_env = std::env::var("FUZZ_RANDOM_POLICIES_PER_FAMILY").ok();

    let seeds: Vec<u64> = if let Some(ref raw) = seeds_env {
        let trimmed = raw.trim();
        if !trimmed.contains(',')
            && !trimmed.starts_with("0x")
            && !trimmed.starts_with("0X")
            && let Ok(count) = trimmed.parse::<usize>()
            && (1..=64).contains(&count)
        {
            let mut out = Vec::with_capacity(count);
            let mut seed_rng = Rng(MASTER_SEED ^ 0x5EED_CAFE);
            for i in 0..count {
                if let Some(&s) = DEFAULT_RELEASE_SEEDS.get(i) {
                    out.push(s);
                } else {
                    out.push(seed_rng.next_u64());
                }
            }
            out
        } else {
            let parsed: Vec<u64> = trimmed
                .split(',')
                .filter(|t| !t.trim().is_empty())
                .map(parse_seed_token)
                .collect();
            assert!(!parsed.is_empty(), "FUZZ_SEEDS 不能为空");
            parsed
        }
    } else if smoke {
        vec![DEFAULT_RELEASE_SEEDS[0]]
    } else {
        DEFAULT_RELEASE_SEEDS.to_vec()
    };

    let traces_per_family_per_seed = traces_env
        .as_deref()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(if smoke {
            30
        } else {
            DEFAULT_RELEASE_TRACES_PER_FAMILY_PER_SEED
        });

    let random_policies_per_family_per_seed = rand_env
        .as_deref()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(if smoke {
            2
        } else {
            DEFAULT_RELEASE_RANDOM_POLICIES_PER_FAMILY_PER_SEED
        });

    let default_threads = std::thread::available_parallelism()
        .map(usize::from)
        .unwrap_or(4)
        .clamp(2, 12);
    let max_threads = std::env::var("FUZZ_MAX_THREADS")
        .ok()
        .and_then(|s| s.trim().parse::<usize>().ok())
        .filter(|&v| v > 0)
        .unwrap_or(default_threads);

    let summary_out_override = std::env::var("FUZZ_SUMMARY_OUT")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .map(PathBuf::from);

    let is_default_full_release =
        !smoke && seeds_env.is_none() && traces_env.is_none() && rand_env.is_none();

    CampaignConfig {
        seeds,
        traces_per_family_per_seed,
        random_policies_per_family_per_seed,
        full_matrix: !smoke,
        solver_timeout_ms: effective_solver_timeout_ms(),
        max_threads,
        summary_out_override,
        is_default_full_release,
    }
}

/// 固定种子 SplitMix64 伪随机数发生器（确定性可复现，零额外依赖）。
#[derive(Clone)]
struct Rng(u64);

impl Rng {
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next_u64() % n
    }

    fn range_usize(&mut self, lo: usize, hi_inclusive: usize) -> usize {
        lo + self.below((hi_inclusive - lo + 1) as u64) as usize
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len() as u64) as usize]
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum CeilingKind {
    SigmaMay,
    SigmaCondProjection,
    BudgetCappedMay,
}

impl CeilingKind {
    fn as_str(self) -> &'static str {
        match self {
            Self::SigmaMay => "sigma_may",
            Self::SigmaCondProjection => "sigma_cond_projection",
            Self::BudgetCappedMay => "budget_capped_may",
        }
    }
}

#[derive(Debug, Default, Clone, Serialize)]
struct CeilingKindStats {
    allow_checks: usize,
    deny_checks: usize,
    overapprox_allow: usize,
    overapprox_rate: Option<f64>,
}

impl CeilingKindStats {
    fn finalize(&mut self) {
        self.overapprox_rate = if self.deny_checks == 0 {
            None
        } else {
            Some(self.overapprox_allow as f64 / self.deny_checks as f64)
        };
    }

    fn merge_from(&mut self, other: &Self) {
        self.allow_checks += other.allow_checks;
        self.deny_checks += other.deny_checks;
        self.overapprox_allow += other.overapprox_allow;
        self.finalize();
    }
}

/// 基于解析/降级后的规范化 AST（Cedar 策略语义树 + 可执行时序叶 AST + Provider 签名 + 分区键）
/// 计算与空白、注释和规则书写顺序无关的 SHA-256 结构指纹。
fn canonical_bundle_ast_fingerprint(bundle: &CompiledDogwoodBundle) -> String {
    let mut policy_asts: Vec<String> = bundle
        .lowered()
        .as_cedar()
        .policies()
        .map(|p| {
            let core: &CorePolicy = p.as_ref();
            format!(
                "eff={:?}|p={:?}|a={:?}|r={:?}|c={:?}",
                core.effect(),
                core.principal_constraint(),
                core.action_constraint(),
                core.resource_constraint(),
                core.non_scope_constraints(),
            )
        })
        .collect();
    policy_asts.sort();

    let mut leaf_asts: Vec<String> = bundle
        .executable_leaves()
        .iter()
        .map(|leaf| {
            let mut acts: Vec<String> = leaf
                .target_actions
                .iter()
                .map(|a| format!("{a:?}"))
                .collect();
            acts.sort();
            format!(
                "rel={}|p={:?}|r={:?}|acts={acts:?}|cond={:?}",
                leaf.relativized, leaf.principal, leaf.resource, leaf.condition
            )
        })
        .collect();
    leaf_asts.sort();

    let mut prov_asts: Vec<String> = bundle
        .lowered()
        .provider_fields()
        .map(|pf| {
            let decl = pf.declaration.as_ref().map(|d| {
                format!(
                    "{:?}->{:?}:{:?}",
                    d.argument_types, d.output_type, d.implementation
                )
            });
            format!("{:?}|{:?}|{decl:?}", pf.invocation, pf.methods)
        })
        .collect();
    prov_asts.sort();

    let pks: Vec<String> = bundle
        .lowered()
        .partition_keys()
        .iter()
        .map(|pk| format!("{pk:?}"))
        .collect();

    let mut hasher = Sha256::new();
    for section in [policy_asts, leaf_asts, prov_asts, pks] {
        hasher.update((section.len() as u64).to_be_bytes());
        for item in section {
            hasher.update((item.len() as u64).to_be_bytes());
            hasher.update(item.as_bytes());
        }
    }
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        let _ = write!(&mut hex, "{b:02x}");
    }
    hex
}

#[derive(Debug, Default, Serialize)]
struct FamilyReport {
    id: String,
    name: String,
    unique_policy_templates: usize,
    random_policy_ast_count: usize,
    traces: usize,
    submitted_events: usize,
    solver_invocations: usize,
    analyzer_high_level_calls: usize,
    counterexamples_detected: usize,
    verified_witnesses_checked: usize,
    soundness_mismatches: usize,
    summary_coverage_checks: usize,
    cond_temporal_coverage_checks: usize,
    sa_coverage_misses: usize,
    unreproducible_witnesses: usize,
    native_submit_errors: usize,
    decision_request_errors: usize,
    unique_dogwood_deny_events: usize,
    unique_dogwood_deny_overapprox_any: usize,
    unique_deny_overapprox_rate: Option<f64>,
    ceiling_allow_checks: usize,
    ceiling_deny_checks: usize,
    dogwood_deny_total: usize,
    ceiling_overapprox_allow: usize,
    ceiling_overapprox_rate: Option<f64>,
    ceiling_by_kind: BTreeMap<String, CeilingKindStats>,
    ceiling_soundness_mismatches: usize,
    ceiling_oracle_checks: usize,
    ceiling_oracle_mismatches: usize,
    cross_tier_checks: usize,
    cross_tier_passed: usize,
    cross_tier_failed: usize,
    cross_tier_inconclusive: usize,
    cross_tier_mismatches: usize,
    per_route_hits: BTreeMap<String, usize>,
    fragment_hits: BTreeMap<String, usize>,
    elapsed_ms: u64,
    #[serde(skip)]
    template_ast_hashes: BTreeSet<String>,
    #[serde(skip)]
    random_ast_hashes: BTreeSet<String>,
}

impl FamilyReport {
    fn bump_fragment(&mut self, key: &str) {
        *self.fragment_hits.entry(key.to_string()).or_default() += 1;
        *self.per_route_hits.entry(key.to_string()).or_default() += 1;
    }

    fn record_template_bundle(&mut self, bundle: &CompiledDogwoodBundle) {
        self.template_ast_hashes
            .insert(canonical_bundle_ast_fingerprint(bundle));
        self.unique_policy_templates = self.template_ast_hashes.len();
    }

    fn record_random_bundle(&mut self, bundle: &CompiledDogwoodBundle) {
        self.random_ast_hashes
            .insert(canonical_bundle_ast_fingerprint(bundle));
        self.random_policy_ast_count = self.random_ast_hashes.len();
    }

    /// 严格依据真实求解返回的 `ProofScope` 累计实际执行路径命中计数（禁止以静态分类替代）。
    fn record_proof_scope(&mut self, scope: &ProofScope) {
        let route = match scope.tier_used {
            TierLevel::Tier0ZeroHistory => "Tier0ZeroHistory",
            TierLevel::Tier1AbstractOver => "Tier1AbstractOver",
            TierLevel::Tier2ExactDecidable => match &scope.bound_certificate {
                Some(
                    BoundCertificate::IntegerCone { .. }
                    | BoundCertificate::ConvexBox { .. }
                    | BoundCertificate::ExistsCountFinite { .. },
                ) => "FlatMultiplicity",
                Some(BoundCertificate::BapaDistinct { .. }) => "BapaDistinct",
                Some(BoundCertificate::SmallTraceMem0 { .. }) => "SmallTraceMem0",
                Some(BoundCertificate::ClockMonitorDta { .. }) => "PropositionalClockMonitor",
                Some(BoundCertificate::HorizonDensity { .. }) => "HorizonDensityBounded",
                Some(BoundCertificate::ParikhTerminal { .. }) => "ParikhTerminal",
                Some(BoundCertificate::ZeroHistory) => "Tier0ZeroHistory",
                Some(BoundCertificate::BoundedFallback { .. }) => "Tier3BoundedK",
                None => "Tier2Other",
            },
            TierLevel::Tier3BoundedK(_) => "Tier3BoundedK",
        };
        self.bump_fragment(route);
        if scope.provider_tier == ProviderModelTier::ExactKnown {
            self.bump_fragment("PureCompiledSmt");
        }
        if matches!(scope.schedule, DeploymentSchedule::LiveUpdate { switch_at } if switch_at > 0) {
            self.bump_fragment("LiveUpdate");
        }
    }

    fn record_executed_outcome(&mut self, outcome: &CheckOutcome) {
        match outcome {
            CheckOutcome::Proved { scope } | CheckOutcome::SymbolicSat { scope, .. } => {
                self.record_proof_scope(scope);
            }
            CheckOutcome::Counterexample { .. } | CheckOutcome::Unknown { .. } => {}
        }
    }

    fn record_executed_comparison(&mut self, report: &ComparisonReport) {
        self.solver_invocations += report.env_outcomes.len();
        for env_out in &report.env_outcomes {
            self.record_executed_outcome(&env_out.outcome);
        }
    }

    fn record_executed_summary(&mut self, results: &[AccessSummaryResult]) {
        self.solver_invocations += results.iter().map(|r| r.queries_used).sum::<usize>();
        for r in results {
            if let Some(scope) = &r.proof_scope {
                self.record_proof_scope(scope);
            }
        }
    }

    fn finalize_metrics(&mut self) {
        self.unique_policy_templates = self.template_ast_hashes.len();
        self.random_policy_ast_count = self.random_ast_hashes.len();
        self.cross_tier_mismatches = self.cross_tier_failed;
        self.cross_tier_checks =
            self.cross_tier_passed + self.cross_tier_failed + self.cross_tier_inconclusive;
        self.dogwood_deny_total = self.ceiling_deny_checks;
        self.ceiling_overapprox_rate = if self.ceiling_deny_checks == 0 {
            None
        } else {
            Some(self.ceiling_overapprox_allow as f64 / self.ceiling_deny_checks as f64)
        };
        self.unique_deny_overapprox_rate = if self.unique_dogwood_deny_events == 0 {
            None
        } else {
            Some(
                self.unique_dogwood_deny_overapprox_any as f64
                    / self.unique_dogwood_deny_events as f64,
            )
        };
        for st in self.ceiling_by_kind.values_mut() {
            st.finalize();
        }
    }

    fn merge_from(&mut self, other: FamilyReport) {
        self.template_ast_hashes.extend(other.template_ast_hashes);
        self.random_ast_hashes.extend(other.random_ast_hashes);
        self.traces += other.traces;
        self.submitted_events += other.submitted_events;
        self.solver_invocations += other.solver_invocations;
        self.analyzer_high_level_calls += other.analyzer_high_level_calls;
        self.counterexamples_detected += other.counterexamples_detected;
        self.verified_witnesses_checked += other.verified_witnesses_checked;
        self.soundness_mismatches += other.soundness_mismatches;
        self.summary_coverage_checks += other.summary_coverage_checks;
        self.cond_temporal_coverage_checks += other.cond_temporal_coverage_checks;
        self.sa_coverage_misses += other.sa_coverage_misses;
        self.unreproducible_witnesses += other.unreproducible_witnesses;
        self.native_submit_errors += other.native_submit_errors;
        self.decision_request_errors += other.decision_request_errors;
        self.unique_dogwood_deny_events += other.unique_dogwood_deny_events;
        self.unique_dogwood_deny_overapprox_any += other.unique_dogwood_deny_overapprox_any;
        self.ceiling_allow_checks += other.ceiling_allow_checks;
        self.ceiling_deny_checks += other.ceiling_deny_checks;
        self.dogwood_deny_total += other.dogwood_deny_total;
        self.ceiling_overapprox_allow += other.ceiling_overapprox_allow;
        for (k, st) in &other.ceiling_by_kind {
            self.ceiling_by_kind
                .entry(k.clone())
                .or_default()
                .merge_from(st);
        }
        self.ceiling_soundness_mismatches += other.ceiling_soundness_mismatches;
        self.ceiling_oracle_checks += other.ceiling_oracle_checks;
        self.ceiling_oracle_mismatches += other.ceiling_oracle_mismatches;
        self.cross_tier_passed += other.cross_tier_passed;
        self.cross_tier_failed += other.cross_tier_failed;
        self.cross_tier_inconclusive += other.cross_tier_inconclusive;
        self.elapsed_ms += other.elapsed_ms;
        for (k, v) in other.fragment_hits {
            *self.fragment_hits.entry(k.clone()).or_default() += v;
            *self.per_route_hits.entry(k).or_default() += v;
        }
        self.finalize_metrics();
    }
}

#[derive(Debug, Serialize)]
struct FuzzSummary {
    git_commit: String,
    git_dirty: bool,
    timestamp_utc: String,
    rustc_version: String,
    cvc5_version: String,
    solver_version: String,
    solver_timeout_ms: u64,
    seed: u64,
    seed_list: Vec<u64>,
    os: String,
    arch: String,
    unique_policy_templates: usize,
    random_policy_ast_count: usize,
    traces_total: usize,
    events_total: usize,
    solver_calls: usize,
    analyzer_high_level_calls: usize,
    counterexamples_replayed: usize,
    total_traces: usize,
    total_submitted_events: usize,
    total_solver_invocations: usize,
    verified_witnesses_checked: usize,
    soundness_mismatches: usize,
    summary_coverage_checks_total: usize,
    cond_temporal_coverage_checks_total: usize,
    missed_exposures: usize,
    sa_coverage_misses: usize,
    unreproducible_witnesses: usize,
    native_submit_errors: usize,
    decision_request_errors: usize,
    unique_dogwood_deny_events: usize,
    unique_dogwood_deny_overapprox_any: usize,
    unique_deny_overapprox_rate: Option<f64>,
    ceiling_allow_checks: usize,
    ceiling_deny_checks: usize,
    dogwood_deny_total: usize,
    ceiling_overapprox_allow: usize,
    ceiling_overapprox_rate: Option<f64>,
    ceiling_by_kind: BTreeMap<String, CeilingKindStats>,
    ceiling_soundness_mismatches: usize,
    ceiling_oracle_checks: usize,
    ceiling_oracle_mismatches: usize,
    cross_tier_checks: usize,
    cross_tier_passed: usize,
    cross_tier_failed: usize,
    cross_tier_inconclusive: usize,
    cross_tier_mismatches: usize,
    f1_tier1_hits: usize,
    f5_clock_monitor_hits: usize,
    f6_bapa_hits: usize,
    f7_pure_rhai_hits: usize,
    f8_live_update_hits: usize,
    f9_horizon_density_hits: usize,
    per_route_hits: BTreeMap<String, usize>,
    fragment_hits: BTreeMap<String, usize>,
    elapsed_ms: u64,
    families: Vec<FamilyReport>,
}

fn command_stdout(cmd: &mut Command) -> String {
    cmd.output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
        .unwrap_or_else(|| "unavailable".into())
}

fn git_is_dirty(repo_root: &Path) -> bool {
    Command::new("git")
        .current_dir(repo_root)
        .args(["status", "--porcelain"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| !String::from_utf8_lossy(&o.stdout).trim().is_empty())
        .unwrap_or(true)
}

// ---------------------------------------------------------------------------
// 通用编译、见证重放与四重神谕辅助函数
// ---------------------------------------------------------------------------

fn compile_inline(
    schema_src: &str,
    events_src: &str,
    policy_src: &str,
    providers_json: Option<&str>,
    cfg: &AnalysisConfig,
) -> CompiledDogwoodBundle {
    let pol = PolicySchema::from_cedarschema_str(schema_src)
        .unwrap_or_else(|e| panic!("PolicySchema 解析失败: {e}\n{schema_src}"));
    let mut b = ServiceSchema::builder().event_schema_str(events_src);
    if let Some(raw) = providers_json {
        let decls = ProviderDeclarations::from_json(raw)
            .unwrap_or_else(|e| panic!("Provider JSON 解析失败: {e}\n{raw}"));
        b = b.providers(decls);
    }
    let svc = b
        .build()
        .unwrap_or_else(|e| panic!("ServiceSchema 构建失败: {e}\n{events_src}"));
    CompiledDogwoodBundle::from_source(policy_src, &svc, &pol, cfg)
        .unwrap_or_else(|e| panic!("策略编译失败: {e}\n{policy_src}"))
}

const CORE_EVENTS_PINNED: &str = r#"
decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    pin sessionId: String = context.sessionId,
}
event <A>::response {
    ...inputs(A),
    ...outputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    pin sessionId: String = context.sessionId,
}
event <A>::notice {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    pin sessionId: String = context.sessionId,
}
"#;

const CORE_EVENTS_UNPINNED_SESSION: &str = r#"
decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    sessionId: String,
}
event <A>::response {
    ...inputs(A),
    ...outputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    sessionId: String,
}
event <A>::notice {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
    callerResource: resourceType(A),
    requestId: String,
    sessionId: String,
}
"#;

const UNPINNED_NOTICE_EVENTS: &str = r#"max_window = 24h
decision event <A>::request {
    ...inputs(A),
}
event <A>::notice {
    ...inputs(A),
}
"#;

const PINNED_PRINCIPAL_EVENTS: &str = r#"max_window = 24h
decision event <A>::request {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
}
event <A>::notice {
    ...inputs(A),
    pin callerPrincipal: principalType(A) = principal,
}
"#;

const SAME_MIRROR_SOURCE_EVENTS: &str = r#"max_window = 24h
decision event <A>::request {
    ...inputs(A),
    callerPrincipal: principalType(A),
    pin actor: principalType(A) = principal,
}
event <A>::notice {
    ...inputs(A),
    callerPrincipal: principalType(A),
    pin actor: principalType(A) = principal,
}
"#;

const CORE_SCHEMA: &str = r#"
namespace Fuzz {
    entity Agent;
    entity Account;
    action "Login" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { sessionId: String, input: { user: String } },
    };
    action "Approve" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { sessionId: String, input: { user: String, limit: Long } },
    };
    action "Revoke" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: { sessionId: String, input: { user: String } },
    };
    action "Transfer" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: {
            sessionId: String,
            input: { user: String, amount: Long, tier: String, bonus?: Long },
            output?: { status: String },
        },
    };
    action "Scan" appliesTo {
        principal: [Agent],
        resource: [Account],
        context: {
            sessionId: String,
            input: { payload: String, amount: Long },
            output?: { flagged: Bool },
        },
    };
}
"#;

const RHAI_PROVIDERS_JSON: &str = r#"{
  "availableProviders": {
    "Risk::Score": {
      "argumentTypes": [{ "paramType": "string" }],
      "outputType": {
        "paramType": "record",
        "fields": { "score": { "paramType": "decimal" } },
        "required": ["score"]
      },
      "availableMethods": {
        "at": {
          "argumentTypes": [{ "paramType": "decimal" }],
          "outputType": { "paramType": "bool" }
        }
      },
      "implementation": {
        "kind": "rhai",
        "script": "fn evaluate(payload) {\n  if type_of(payload) == \"()\" { return #{ score: parse_decimal(\"-1.0\") }; }\n  let score = if payload.contains(\"SECRET\") { parse_decimal(\"0.90\") } else if payload.contains(\"WARN\") { parse_decimal(\"0.50\") } else { parse_decimal(\"0.10\") };\n  #{ score: score }\n}\nfn at(o, target) {\n  if type_of(target) == \"()\" { return false; }\n  o.score == target\n}"
      }
    }
  }
}"#;

fn compile_core(
    policy_src: &str,
    pinned_session: bool,
    with_rhai: bool,
    cfg: &AnalysisConfig,
) -> CompiledDogwoodBundle {
    let ev_src = if pinned_session {
        CORE_EVENTS_PINNED
    } else {
        CORE_EVENTS_UNPINNED_SESSION
    };
    compile_inline(
        CORE_SCHEMA,
        ev_src,
        policy_src,
        with_rhai.then_some(RHAI_PROVIDERS_JSON),
        cfg,
    )
}

fn split_uid(raw: &str) -> (String, String) {
    let uid = EntityUid::from_str(raw).unwrap_or_else(|e| panic!("非法 EntityUid `{raw}`: {e}"));
    (
        uid.type_name().to_string(),
        uid.id().unescaped().to_string(),
    )
}

fn json_to_value(j: &serde_json::Value) -> Value {
    match j {
        serde_json::Value::Null => Value::Null,
        serde_json::Value::Bool(b) => Value::Bool(*b),
        serde_json::Value::Number(n) => Value::Int(n.as_i64().expect("见证整数在 i64 范围")),
        serde_json::Value::String(s) => {
            if let Ok(uid) = EntityUid::from_str(s) {
                let ty = uid.type_name().to_string();
                if ENTITY_TYPE_WHITELIST.contains(&ty.as_str()) {
                    return Value::Entity {
                        ty,
                        id: uid.id().unescaped().to_string(),
                    };
                }
            }
            Value::String(s.clone())
        }
        serde_json::Value::Array(xs) => Value::Array(xs.iter().map(json_to_value).collect()),
        serde_json::Value::Object(map) => Value::Object(
            map.iter()
                .map(|(k, v)| (k.clone(), json_to_value(v)))
                .collect(),
        ),
    }
}

fn rebuild_witness_events(witness: &TraceWitness) -> Vec<Event> {
    let last_idx = witness.events.len().saturating_sub(1);
    witness
        .events
        .iter()
        .enumerate()
        .map(|(idx, we)| {
            let (act_ty, act_id) = split_uid(&we.action);
            let ns: Vec<&str> = act_ty.split("::").collect();
            let mut b = Event::builder_for(&ns, &act_id, &we.kind).timestamp(we.timestamp);
            if let Some(p) = &we.principal {
                let (pty, pid) = split_uid(p);
                b = b.principal_for(&pty, &pid);
            }
            if let Some(r) = &we.resource {
                let (rty, rid) = split_uid(r);
                b = b.resource_for(&rty, &rid);
            }
            if let Some(map) = we.request_context.as_object() {
                for (k, v) in map {
                    b = b.request_context_field(k, json_to_value(v));
                }
            }
            if idx == last_idx || we.kind == "request" {
                for ent in &witness.entities {
                    let (ety, eid) = split_uid(&ent.uid);
                    let attrs: Vec<(String, Value)> = ent
                        .attrs
                        .as_object()
                        .map(|m| {
                            m.iter()
                                .map(|(k, v)| (k.clone(), json_to_value(v)))
                                .collect()
                        })
                        .unwrap_or_default();
                    b = b.entity_for(
                        &ety,
                        &eid,
                        attrs.iter().map(|(k, v)| (k.as_str(), v.clone())),
                    );
                    if !ent.parents.is_empty() {
                        let ps: Vec<(String, String)> =
                            ent.parents.iter().map(|p| split_uid(p)).collect();
                        b = b.parents_for(
                            &ety,
                            &eid,
                            ps.iter().map(|(t, i)| (t.as_str(), i.as_str())),
                        );
                    }
                }
            }
            if let Some(map) = we.logged.as_object() {
                for (k, v) in map {
                    b = b.logged_field(k, json_to_value(v));
                }
            }
            b.build()
        })
        .collect()
}

struct ReplayOutcome {
    decision: DecisionKind,
    rules: Vec<String>,
    errors: Vec<String>,
    mask: Vec<bool>,
}

fn replay_side_with_update(
    initial: &LoweredPolicySet,
    switch_to: Option<(&LoweredPolicySet, usize)>,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> Option<ReplayOutcome> {
    let mirror = cfg.mirror.as_mirror_rule();
    let mut b = Authorizer::builder(initial.clone()).mirror_rule(mirror);
    if partitioned {
        b = b.partition_temporal();
    }
    let mut az = b.build().expect("构建独立 Authorizer");
    let mut active = initial;
    let switch_point = switch_to.and_then(|(_, t)| (t < events.len()).then_some(t));
    let mut mask = Vec::with_capacity(events.len());
    let mut last_resp = None;
    for (step, ev) in events.iter().enumerate() {
        if switch_point == Some(step)
            && let Some((new_pol, _)) = switch_to
        {
            az.update_policies(new_pol.clone()).ok()?;
            active = new_pol;
        }
        match az.submit(ev) {
            Ok(None) => mask.push(true),
            Err(_) => mask.push(false),
            Ok(Some(resp)) => {
                mask.push(active.check_event_conformance(ev, mirror).is_ok());
                if step == events.len() - 1 {
                    last_resp = Some(resp);
                }
            }
        }
    }
    let resp = last_resp?;
    let (decision, errors) = apply_decision_mode(&resp, cfg.decision_mode);
    let mut rules: Vec<String> = resp
        .diagnostics()
        .reason()
        .map(|r| r.cedar_policy_id.clone())
        .collect();
    if cfg.decision_mode == DecisionMode::HostStrict && !errors.is_empty() {
        rules.clear();
    }
    Some(ReplayOutcome {
        decision,
        rules,
        errors,
        mask,
    })
}

fn replay_side(
    lowered: &LoweredPolicySet,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> Option<ReplayOutcome> {
    replay_side_with_update(lowered, None, events, partitioned, cfg)
}

fn clock_ok(events: &[Event], clock: ClockDiscipline) -> bool {
    events.windows(2).all(|w| match clock {
        ClockDiscipline::Arrival => true,
        ClockDiscipline::Nondecreasing => w[0].timestamp() <= w[1].timestamp(),
        ClockDiscipline::StrictTicks => w[0].timestamp() < w[1].timestamp(),
    })
}

fn verify_witness(
    witness: &TraceWitness,
    sides: &[(&LoweredPolicySet, bool)],
    cfg: &AnalysisConfig,
) -> bool {
    if witness.status != WitnessStatus::VerifiedReplay || sides.len() != witness.verdicts.len() {
        return false;
    }
    let events = rebuild_witness_events(witness);
    if !clock_ok(&events, cfg.clock) {
        return false;
    }
    sides.iter().enumerate().all(|(i, (lowered, part))| {
        let Some(actual) = replay_side(lowered, &events, *part, cfg) else {
            return false;
        };
        let exp = &witness.verdicts[i];
        let (mut ar, mut er) = (actual.rules, exp.determining_rules.clone());
        ar.sort();
        er.sort();
        let (mut ae, mut ee) = (actual.errors, exp.errors.clone());
        ae.sort();
        ee.sort();
        actual.decision == exp.decision && ar == er && ae == ee && actual.mask == exp.ingested_mask
    })
}

fn verify_live_update_witness(
    witness: &TraceWitness,
    new_lowered: &LoweredPolicySet,
    old_lowered: &LoweredPolicySet,
    partitioned: bool,
    switch_at: usize,
    cfg: &AnalysisConfig,
) -> bool {
    if witness.status != WitnessStatus::VerifiedReplay || witness.verdicts.len() != 2 {
        return false;
    }
    let events = rebuild_witness_events(witness);
    if !clock_ok(&events, cfg.clock) {
        return false;
    }
    let Some(live) = replay_side_with_update(
        old_lowered,
        Some((new_lowered, switch_at)),
        &events,
        partitioned,
        cfg,
    ) else {
        return false;
    };
    let Some(base) = replay_side(old_lowered, &events, partitioned, cfg) else {
        return false;
    };
    live.decision == witness.verdicts[0].decision
        && base.decision == witness.verdicts[1].decision
        && live.mask == witness.verdicts[0].ingested_mask
        && base.mask == witness.verdicts[1].ingested_mask
}

fn logged_field_val<'a>(ev: &'a Event, path: &[&str]) -> Option<&'a Value> {
    ev.logged_leaves().into_iter().find_map(|(p, v)| {
        (p.len() == path.len() && p.iter().zip(path).all(|(a, b)| a == b) && !v.is_null())
            .then_some(v)
    })
}

fn verify_bleed_witness(
    witness: &TraceWitness,
    lowered: &LoweredPolicySet,
    keys: &[&[&str]],
    cfg: &AnalysisConfig,
) -> bool {
    if witness.status != WitnessStatus::VerifiedReplay || witness.verdicts.len() != 2 {
        return false;
    }
    let events = rebuild_witness_events(witness);
    let Some(cur) = events.last() else {
        return false;
    };
    let mut iso: Vec<Event> = events[..events.len() - 1]
        .iter()
        .filter(|ev| {
            keys.iter()
                .all(|k| logged_field_val(ev, k) == logged_field_val(cur, k))
        })
        .cloned()
        .collect();
    iso.push(cur.clone());
    let part = cfg.engine_mode == EngineMode::Partitioned;
    let (Some(r_full), Some(r_iso)) = (
        replay_side(lowered, &events, part, cfg),
        replay_side(lowered, &iso, part, cfg),
    ) else {
        return false;
    };
    r_full.decision == witness.verdicts[0].decision
        && r_iso.decision == witness.verdicts[1].decision
        && r_full.decision != r_iso.decision
}

struct FuzzRecordingTemporalEngine {
    inner: InMemoryTemporalEngine,
    last_bindings: Arc<Mutex<TemporalBindings>>,
}

impl FuzzRecordingTemporalEngine {
    fn new(shared: Arc<Mutex<TemporalBindings>>) -> Self {
        Self {
            inner: InMemoryTemporalEngine::new(),
            last_bindings: shared,
        }
    }
}

impl TemporalEngine for FuzzRecordingTemporalEngine {
    fn prepare(
        &mut self,
        leaves: &[TemporalField],
        schema: &dogwood_language::cedar::Schema,
        events: &[dogwood_language::EventSignature],
    ) -> std::result::Result<(), dogwood_language::Error> {
        self.inner.prepare(leaves, schema, events)
    }

    fn observe(&mut self, event: &Event) {
        self.inner.observe(event);
    }

    fn try_observe(&mut self, event: &Event) -> std::result::Result<(), Rejection> {
        self.inner.try_observe(event)
    }

    fn set_generation(&mut self, generation: u64) {
        self.inner.set_generation(generation);
    }

    fn evaluate(&mut self) -> std::result::Result<TemporalBindings, String> {
        let bindings = self.inner.evaluate()?;
        if let Ok(mut guard) = self.last_bindings.lock() {
            *guard = bindings.clone();
        }
        Ok(bindings)
    }

    fn supports_partitioning(&self) -> bool {
        self.inner.supports_partitioning()
    }

    fn set_partition_keys(&mut self, keys: &[PartitionKey]) {
        self.inner.set_partition_keys(keys);
    }

    fn set_authored_leaves(&mut self, authored: &[TemporalField]) {
        self.inner.set_authored_leaves(authored);
    }

    fn supports_policy_update(&self) -> bool {
        self.inner.supports_policy_update()
    }
}

fn submit_all_steps(
    rep: &mut FamilyReport,
    lowered: &LoweredPolicySet,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> Vec<Option<(DecisionKind, Vec<String>)>> {
    let mut b = Authorizer::builder(lowered.clone()).mirror_rule(cfg.mirror.as_mirror_rule());
    if partitioned {
        b = b.partition_temporal();
    }
    let mut az = b.build().expect("构建逐事件 Authorizer");
    events
        .iter()
        .map(|ev| match az.submit(ev) {
            Ok(Some(resp)) => Some(apply_decision_mode(&resp, cfg.decision_mode)),
            Ok(None) => None,
            Err(_) => {
                rep.native_submit_errors += 1;
                None
            }
        })
        .collect()
}

fn submit_all_steps_with_leaves(
    rep: &mut FamilyReport,
    lowered: &LoweredPolicySet,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> Vec<Option<(DecisionKind, Vec<String>, TemporalBindings)>> {
    let shared = Arc::new(Mutex::new(TemporalBindings::new()));
    let mut b = Authorizer::builder(lowered.clone())
        .mirror_rule(cfg.mirror.as_mirror_rule())
        .temporal_engine(FuzzRecordingTemporalEngine::new(Arc::clone(&shared)));
    if partitioned {
        b = b.partition_temporal();
    }
    let mut az = b.build().expect("构建带叶值录制的逐事件 Authorizer");
    events
        .iter()
        .map(|ev| {
            if let Ok(mut guard) = shared.lock() {
                guard.clear();
            }
            match az.submit(ev) {
                Ok(Some(resp)) => {
                    let (dec, errs) = apply_decision_mode(&resp, cfg.decision_mode);
                    let snap = shared.lock().map(|g| g.clone()).unwrap_or_default();
                    Some((dec, errs, snap))
                }
                Ok(None) => None,
                Err(_) => {
                    rep.native_submit_errors += 1;
                    None
                }
            }
        })
        .collect()
}

fn submit_live_update_steps(
    rep: &mut FamilyReport,
    new_lowered: &LoweredPolicySet,
    old_lowered: &LoweredPolicySet,
    switch_at: usize,
    events: &[Event],
    partitioned: bool,
    cfg: &AnalysisConfig,
) -> Vec<Option<(DecisionKind, Vec<String>)>> {
    let mut b = Authorizer::builder(old_lowered.clone()).mirror_rule(cfg.mirror.as_mirror_rule());
    if partitioned {
        b = b.partition_temporal();
    }
    let mut az = b.build().expect("构建 LiveUpdate Authorizer");
    let switch_point = (switch_at < events.len()).then_some(switch_at);
    events
        .iter()
        .enumerate()
        .map(|(step, ev)| {
            if switch_point == Some(step) {
                az.update_policies(new_lowered.clone())
                    .expect("LiveUpdate update_policies 成功");
            }
            match az.submit(ev) {
                Ok(Some(resp)) => Some(apply_decision_mode(&resp, cfg.decision_mode)),
                Ok(None) => None,
                Err(_) => {
                    rep.native_submit_errors += 1;
                    None
                }
            }
        })
        .collect()
}

fn check_witness_recorded(
    rep: &mut FamilyReport,
    w: &TraceWitness,
    sides: &[(&LoweredPolicySet, bool)],
    cfg: &AnalysisConfig,
) {
    rep.counterexamples_detected += 1;
    if w.status == WitnessStatus::VerifiedReplay {
        rep.verified_witnesses_checked += 1;
        if !verify_witness(w, sides, cfg) {
            rep.unreproducible_witnesses += 1;
        }
    }
}

/// 校验 frozen contract #2：`passed` 仅在全部环境为无界全局证明时为 `true`；
/// 若全部环境为 `Proved` 但存在有界/域收窄/ContractOverApprox，须满足 `!passed && inconclusive`。
fn assert_comparison_contract(rep: &ComparisonReport, label: &str) {
    let all_unbounded_global = !rep.env_outcomes.is_empty()
        && rep.env_outcomes.iter().all(|e| {
            matches!(
                &e.outcome,
                CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof()
            )
        });
    assert_eq!(
        rep.passed, all_unbounded_global,
        "{label}: passed 必须严格等价于全环境无界全局证明: {rep}"
    );
    if rep.all_proved_allowing_bounded() && !all_unbounded_global {
        assert!(
            !rep.passed && rep.inconclusive,
            "{label}: 有界/域收窄/契约上界比较须置 passed=false, inconclusive=true: {rep}"
        );
    }
}

/// Oracle 3 辅助：仅从无界 `SigmaKind::May` / `SigmaKind::Cond`（严禁 `SigmaKind::Zero`）导出 Cedar 红线策略集。
fn export_sound_ceiling_pset(results: &[AccessSummaryResult]) -> Option<CedarPolicySet> {
    if results.is_empty() {
        return None;
    }
    let all_ok = results.iter().all(|r| {
        matches!(r.sigma_kind, SigmaKind::May | SigmaKind::Cond)
            && r.single_parent_axioms.is_empty()
            && r.proof_scope
                .as_ref()
                .is_none_or(ProofScope::is_unbounded_global_proof)
    });
    if !all_ok {
        return None;
    }
    let src = if results.iter().all(|r| r.sigma_kind == SigmaKind::May) {
        export_ceiling(results).expect("无界 Sigma_may 红线导出必须成功")
    } else {
        export_static_projection_ceiling(results).expect("无界 Sigma_cond 静态投影红线导出必须成功")
    };
    Some(CedarPolicySet::from_str(&src).expect("导出红线必须可解析为 Cedar PolicySet"))
}

/// Oracle 3 核验（批量防重复计数入口）：
/// - 对同一 `(lowered, ev)` 拒绝事件仅计入一次 `unique_dogwood_deny_events`，同时按红线类别
///   分别统计 `ceiling_by_kind` 与总比较分母 `ceiling_deny_checks`；
/// - `decision_request` 转换失败显式记入 `decision_request_errors`，严禁静默跳过；
/// - `DogwoodAllow` 分支保留单向健全性断言（`DogwoodAllow && !CedarAllow` 计为 `ceiling_soundness_mismatches`）。
fn check_ceiling_oracle_step(
    rep: &mut FamilyReport,
    lowered: &LoweredPolicySet,
    ev: &Event,
    dogwood_decision: DecisionKind,
    ceilings: &[(CeilingKind, &CedarPolicySet)],
    also_check_empty_entities: bool,
) {
    if ceilings.is_empty() {
        return;
    }
    let Ok((req, entities)) = lowered.decision_request(ev) else {
        rep.decision_request_errors += 1;
        return;
    };
    let auth = CedarAuthorizer::new();
    match dogwood_decision {
        DecisionKind::Allow => {
            for &(kind, ceiling_pset) in ceilings {
                rep.ceiling_allow_checks += 1;
                rep.ceiling_oracle_checks += 1;
                rep.ceiling_by_kind
                    .entry(kind.as_str().to_string())
                    .or_default()
                    .allow_checks += 1;
                if auth.is_authorized(&req, ceiling_pset, &entities).decision()
                    != CedarDecision::Allow
                {
                    rep.ceiling_oracle_mismatches += 1;
                    rep.ceiling_soundness_mismatches += 1;
                    rep.soundness_mismatches += 1;
                }
                if also_check_empty_entities {
                    rep.ceiling_oracle_checks += 1;
                    if auth
                        .is_authorized(&req, ceiling_pset, &CedarEntities::empty())
                        .decision()
                        != CedarDecision::Allow
                    {
                        rep.ceiling_oracle_mismatches += 1;
                        rep.ceiling_soundness_mismatches += 1;
                        rep.soundness_mismatches += 1;
                    }
                }
            }
        }
        DecisionKind::Deny => {
            rep.unique_dogwood_deny_events += 1;
            let mut any_overapprox = false;
            for &(kind, ceiling_pset) in ceilings {
                rep.dogwood_deny_total += 1;
                rep.ceiling_deny_checks += 1;
                rep.ceiling_oracle_checks += 1;
                let entry = rep
                    .ceiling_by_kind
                    .entry(kind.as_str().to_string())
                    .or_default();
                entry.deny_checks += 1;
                if auth.is_authorized(&req, ceiling_pset, &entities).decision()
                    == CedarDecision::Allow
                {
                    rep.ceiling_overapprox_allow += 1;
                    entry.overapprox_allow += 1;
                    any_overapprox = true;
                }
            }
            if any_overapprox {
                rep.unique_dogwood_deny_overapprox_any += 1;
            }
        }
    }
}

#[derive(Debug)]
enum ForcedTier3Outcome {
    Proved { scope: ProofScope },
    Sat,
    Inconclusive(String),
}

fn build_forced_tier3_config(full_cfg: &AnalysisConfig, bmc_k: usize) -> AnalysisConfig {
    AnalysisConfig {
        max_history_k: bmc_k,
        tier2: Tier2Config {
            lazy_slot_widening: false,
            enable_convex_box_bound: false,
            enable_bapa_distinct: false,
            enable_clock_monitor: false,
            mem0_complete_k_cap: 0,
            ..full_cfg.tier2.clone()
        },
        ..full_cfg.clone()
    }
}

fn collect_pin_context_paths_local(universe: &EventUniverse) -> BTreeSet<Vec<String>> {
    let mut paths = BTreeSet::new();
    for sig in &universe.signatures {
        for side_pins in &sig.side_pins {
            for pin in side_pins {
                if pin.root() == EventPinRoot::Context {
                    paths.insert(pin.target_path().to_vec());
                }
            }
        }
    }
    paths
}

fn render_smt_items(items: &[grimsel_symcc::sexpr::TopLevelItem]) -> String {
    let mut out = String::new();
    for item in items {
        out.push_str(&item.expr.render());
        out.push('\n');
    }
    out
}

/// 显式绕开 Tier-1 与全部 Tier-2 路由（含 FlatMultiplicity、BapaDistinct、SmallTraceMem0、
/// PropositionalClockMonitor 与 HorizonDensityBounded），直接调用 `encode_tier3_bounded`
/// 在固定历史界 `bmc_k` 上对单策略 `always_denies` 执行独立 BMC 求解。
async fn run_forced_tier3_always_denies(
    bundle: &CompiledDogwoodBundle,
    bmc_k: usize,
    full_cfg: &AnalysisConfig,
) -> (ForcedTier3Outcome, usize) {
    let bmc_cfg = build_forced_tier3_config(full_cfg, bmc_k);
    let proc_cfg = match Cvc5ProcessConfig::from_analysis_config(&bmc_cfg) {
        Ok(c) => c,
        Err(e) => return (ForcedTier3Outcome::Inconclusive(e.to_string()), 0),
    };
    let mut proxy = JoinedProxySolver::new(proc_cfg);
    let mut frames_solved = 0usize;
    let mut merged_scope: Option<ProofScope> = None;

    for env_bundle in bundle.envs() {
        if !bundle.env_has_decision_sig(env_bundle) {
            continue;
        }
        let dec_term = env_bundle.decision_term(bmc_cfg.decision_mode);
        if *dec_term == Term::from(false) {
            continue;
        }
        let provider_tier = bundle_env_provider_tier(bundle, env_bundle, &bmc_cfg);
        let universe = EventUniverse::build(&[bundle], env_bundle.env());
        if !universe.has_decision_sig() {
            continue;
        }
        let pin_ctx = collect_pin_context_paths_local(&universe);
        let mut plan =
            build_cedar_anchor_plan(bundle, env_bundle, &pin_ctx, &BTreeSet::new(), false);
        plan.asserts.push(dec_term.clone());

        let captured = match capture_cedar_block(
            env_bundle.build_query_asserts(plan.asserts.clone()),
            env_bundle.symenv(),
        )
        .await
        {
            Ok(c) => c,
            Err(e) => {
                proxy.clean_up().await;
                return (
                    ForcedTier3Outcome::Inconclusive(e.to_string()),
                    frames_solved,
                );
            }
        };
        if let Some(reason) = captured.short_circuited_unsupported {
            proxy.clean_up().await;
            return (ForcedTier3Outcome::Inconclusive(reason), frames_solved);
        }
        if captured.short_circuited_unsat {
            let sc =
                ProofScope::from_config(&bmc_cfg, provider_tier, TierLevel::Tier3BoundedK(bmc_k))
                    .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                        max_history_k: bmc_k,
                    }));
            ProofScope::merge_into(&mut merged_scope, sc);
            continue;
        }

        let mut builtins = BTreeSet::new();
        let clean_items = rename_cedar_block(&captured.items, "", &mut builtins);
        let cedar_index =
            index_cedar_items_with_schema(&clean_items, bundle.augmented_schema().as_ref());
        let prefix = render_smt_items(&clean_items);
        let compiled_base = match CompiledBaseScript::compile(&prefix) {
            Ok(b) => b,
            Err(e) => {
                proxy.clean_up().await;
                return (
                    ForcedTier3Outcome::Inconclusive(e.to_string()),
                    frames_solved,
                );
            }
        };

        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        let bridge = CedarBridge::build(&plan, &cedar_index, &mut em);
        let _meta = encode_tier3_bounded(
            &[(bundle, &bridge)],
            &universe,
            bmc_k,
            DeploymentSchedule::ColdStart,
            &bmc_cfg,
            &mut em,
        );
        let bindings =
            emit_provider_constraints(&[(bundle, &bridge, &cedar_index)], None, &bmc_cfg, &mut em);
        assert_provider_bindings_no_error(&bindings, &mut em);
        if !em.unsupported_reasons.is_empty() {
            proxy.clean_up().await;
            return (
                ForcedTier3Outcome::Inconclusive(em.unsupported_reasons.join("; ")),
                frames_solved,
            );
        }
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        frames_solved += 1;
        match proxy.execute_compiled_frame(&compiled_base, &frame).await {
            Ok(ProxyCheckResult::Unsat { .. }) => {
                let sc = ProofScope::from_config(
                    &bmc_cfg,
                    provider_tier,
                    TierLevel::Tier3BoundedK(bmc_k),
                )
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: bmc_k,
                }));
                ProofScope::merge_into(&mut merged_scope, sc);
            }
            Ok(ProxyCheckResult::Sat { .. }) => {
                proxy.clean_up().await;
                return (ForcedTier3Outcome::Sat, frames_solved);
            }
            Ok(ProxyCheckResult::Unknown { reason }) => {
                proxy.clean_up().await;
                return (ForcedTier3Outcome::Inconclusive(reason), frames_solved);
            }
            Err(e) => {
                proxy.clean_up().await;
                return (
                    ForcedTier3Outcome::Inconclusive(e.to_string()),
                    frames_solved,
                );
            }
        }
    }

    proxy.clean_up().await;
    let scope = merged_scope.unwrap_or_else(|| {
        ProofScope::from_config(
            &bmc_cfg,
            ProviderModelTier::None,
            TierLevel::Tier3BoundedK(bmc_k),
        )
        .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
            max_history_k: bmc_k,
        }))
    });
    (ForcedTier3Outcome::Proved { scope }, frames_solved)
}

/// 显式绕开 Tier-1 与全部 Tier-2 路由，直接调用 `encode_tier3_bounded` 在固定历史界 `bmc_k`
/// 上对双策略 `lhs => rhs` 执行独立 BMC 求解。
async fn run_forced_tier3_implies(
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    schedule: DeploymentSchedule,
    bmc_k: usize,
    full_cfg: &AnalysisConfig,
) -> (ForcedTier3Outcome, usize) {
    let bmc_cfg = build_forced_tier3_config(full_cfg, bmc_k);
    let proc_cfg = match Cvc5ProcessConfig::from_analysis_config(&bmc_cfg) {
        Ok(c) => c,
        Err(e) => return (ForcedTier3Outcome::Inconclusive(e.to_string()), 0),
    };
    let mut proxy = JoinedProxySolver::new(proc_cfg);
    let mut frames_solved = 0usize;
    let mut merged_scope: Option<ProofScope> = None;

    for lhs_env in lhs.envs() {
        let Some(rhs_env) = rhs.env_for(lhs_env.env()) else {
            continue;
        };
        if !lhs.env_has_decision_sig(lhs_env) && !rhs.env_has_decision_sig(rhs_env) {
            continue;
        }
        let lhs_dec = lhs_env.decision_term(bmc_cfg.decision_mode);
        if *lhs_dec == Term::from(false) {
            continue;
        }
        let provider_tier = match (
            bundle_env_provider_tier(lhs, lhs_env, &bmc_cfg),
            bundle_env_provider_tier(rhs, rhs_env, &bmc_cfg),
        ) {
            (ProviderModelTier::ContractOverApprox, _)
            | (_, ProviderModelTier::ContractOverApprox) => ProviderModelTier::ContractOverApprox,
            (ProviderModelTier::UninterpretedCongruence, _)
            | (_, ProviderModelTier::UninterpretedCongruence) => {
                ProviderModelTier::UninterpretedCongruence
            }
            (ProviderModelTier::PointRefined, _) | (_, ProviderModelTier::PointRefined) => {
                ProviderModelTier::PointRefined
            }
            (ProviderModelTier::ExactKnown, _) | (_, ProviderModelTier::ExactKnown) => {
                ProviderModelTier::ExactKnown
            }
            (ProviderModelTier::None, ProviderModelTier::None) => ProviderModelTier::None,
        };
        let universe = EventUniverse::build(&[lhs, rhs], lhs_env.env());
        if !universe.has_decision_sig() {
            continue;
        }
        let pin_ctx = collect_pin_context_paths_local(&universe);
        let mut lhs_plan = build_cedar_anchor_plan(lhs, lhs_env, &pin_ctx, &BTreeSet::new(), true);
        let mut rhs_plan = build_cedar_anchor_plan(rhs, rhs_env, &pin_ctx, &BTreeSet::new(), true);
        let lhs_dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}dec_lhs");
        let rhs_dec_id = format!("{DOGWOOD_ANCHOR_PREFIX}dec_rhs");
        lhs_plan.asserts.push(term_factory::eq(
            Term::Var(TermVar {
                id: lhs_dec_id.as_str().into(),
                ty: TermType::Bool,
            }),
            lhs_dec.clone(),
        ));
        rhs_plan.asserts.push(term_factory::eq(
            Term::Var(TermVar {
                id: rhs_dec_id.as_str().into(),
                ty: TermType::Bool,
            }),
            rhs_env.decision_term(bmc_cfg.decision_mode).clone(),
        ));

        let lhs_cap = match capture_cedar_block(
            lhs_env.build_query_asserts(lhs_plan.asserts.clone()),
            lhs_env.symenv(),
        )
        .await
        {
            Ok(c) => c,
            Err(e) => {
                proxy.clean_up().await;
                return (
                    ForcedTier3Outcome::Inconclusive(e.to_string()),
                    frames_solved,
                );
            }
        };
        let rhs_cap = match capture_cedar_block(
            rhs_env.build_query_asserts(rhs_plan.asserts.clone()),
            rhs_env.symenv(),
        )
        .await
        {
            Ok(c) => c,
            Err(e) => {
                proxy.clean_up().await;
                return (
                    ForcedTier3Outcome::Inconclusive(e.to_string()),
                    frames_solved,
                );
            }
        };
        if let Some(reason) = lhs_cap
            .short_circuited_unsupported
            .or(rhs_cap.short_circuited_unsupported)
        {
            proxy.clean_up().await;
            return (ForcedTier3Outcome::Inconclusive(reason), frames_solved);
        }
        if lhs_cap.short_circuited_unsat || rhs_cap.short_circuited_unsat {
            let sc =
                ProofScope::from_config(&bmc_cfg, provider_tier, TierLevel::Tier3BoundedK(bmc_k))
                    .with_schedule(schedule)
                    .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                        max_history_k: bmc_k,
                    }));
            ProofScope::merge_into(&mut merged_scope, sc);
            continue;
        }

        let mut builtins = BTreeSet::new();
        let lhs_items = rename_cedar_block(&lhs_cap.items, "", &mut builtins);
        let rhs_items = rename_cedar_block(&rhs_cap.items, "rhs_", &mut builtins);
        let lhs_index = index_cedar_items_with_schema(&lhs_items, lhs.augmented_schema().as_ref());
        let rhs_index = index_cedar_items_with_schema(&rhs_items, rhs.augmented_schema().as_ref());
        let mut literal_entities = collect_literal_entities_from_items(&lhs_items, &lhs_index);
        literal_entities.extend(collect_literal_entities_from_items(&rhs_items, &rhs_index));
        let combined_prefix = format!(
            "{}{}",
            render_smt_items(&lhs_items),
            render_smt_items(&rhs_items)
        );
        let compiled_base = match CompiledBaseScript::compile(&combined_prefix) {
            Ok(b) => b,
            Err(e) => {
                proxy.clean_up().await;
                return (
                    ForcedTier3Outcome::Inconclusive(e.to_string()),
                    frames_solved,
                );
            }
        };
        let Some((lhs_dec_smt, _)) = lhs_index.var_smt(&lhs_dec_id) else {
            proxy.clean_up().await;
            return (
                ForcedTier3Outcome::Inconclusive("missing lhs decision anchor".into()),
                frames_solved,
            );
        };
        let Some((rhs_dec_smt, _)) = rhs_index.var_smt(&rhs_dec_id) else {
            proxy.clean_up().await;
            return (
                ForcedTier3Outcome::Inconclusive("missing rhs decision anchor".into()),
                frames_solved,
            );
        };

        let mut frame = proxy.begin_frame();
        let mut em = SmtEmitter::new(frame.frame_id);
        let lhs_bridge = CedarBridge::build(&lhs_plan, &lhs_index, &mut em);
        let rhs_bridge = CedarBridge::build(&rhs_plan, &rhs_index, &mut em);
        emit_dual_side_cedar_bridge(
            lhs_env,
            &lhs_plan,
            &lhs_index,
            &lhs_bridge,
            rhs_env,
            &rhs_plan,
            &rhs_index,
            &rhs_bridge,
            &literal_entities,
            &mut em,
        );
        let _meta = encode_tier3_bounded(
            &[(lhs, &lhs_bridge), (rhs, &rhs_bridge)],
            &universe,
            bmc_k,
            schedule,
            &bmc_cfg,
            &mut em,
        );
        let bindings = emit_provider_constraints(
            &[
                (lhs, &lhs_bridge, &lhs_index),
                (rhs, &rhs_bridge, &rhs_index),
            ],
            None,
            &bmc_cfg,
            &mut em,
        );
        let side_err = |side: usize| -> String {
            let errs: Vec<&str> = bindings
                .iter()
                .filter(|b| b.side_idx == side && !b.out_is_optional)
                .filter_map(|b| b.out_err_smt.as_deref())
                .filter(|&e| e != "false")
                .collect();
            smt_or_many(&errs)
        };
        let lhs_err = side_err(0);
        let rhs_err = side_err(1);
        let eff_lhs = if lhs_err == "false" {
            lhs_dec_smt.to_string()
        } else {
            smt_and_many(&[lhs_dec_smt, &format!("(not {lhs_err})")])
        };
        let eff_rhs = if rhs_err == "false" {
            rhs_dec_smt.to_string()
        } else {
            smt_and_many(&[rhs_dec_smt, &format!("(not {rhs_err})")])
        };
        em.assert(format!("(and {eff_lhs} (not {eff_rhs}))"));
        if !em.unsupported_reasons.is_empty() {
            proxy.clean_up().await;
            return (
                ForcedTier3Outcome::Inconclusive(em.unsupported_reasons.join("; ")),
                frames_solved,
            );
        }
        frame.extension_script = em.lines;
        frame.value_queries = em.value_queries;
        frames_solved += 1;
        match proxy.execute_compiled_frame(&compiled_base, &frame).await {
            Ok(ProxyCheckResult::Unsat { .. }) => {
                let sc = ProofScope::from_config(
                    &bmc_cfg,
                    provider_tier,
                    TierLevel::Tier3BoundedK(bmc_k),
                )
                .with_schedule(schedule)
                .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
                    max_history_k: bmc_k,
                }));
                ProofScope::merge_into(&mut merged_scope, sc);
            }
            Ok(ProxyCheckResult::Sat { .. }) => {
                proxy.clean_up().await;
                return (ForcedTier3Outcome::Sat, frames_solved);
            }
            Ok(ProxyCheckResult::Unknown { reason }) => {
                proxy.clean_up().await;
                return (ForcedTier3Outcome::Inconclusive(reason), frames_solved);
            }
            Err(e) => {
                proxy.clean_up().await;
                return (
                    ForcedTier3Outcome::Inconclusive(e.to_string()),
                    frames_solved,
                );
            }
        }
    }

    proxy.clean_up().await;
    let scope = merged_scope.unwrap_or_else(|| {
        ProofScope::from_config(
            &bmc_cfg,
            ProviderModelTier::None,
            TierLevel::Tier3BoundedK(bmc_k),
        )
        .with_schedule(schedule)
        .with_bound_certificate(Some(BoundCertificate::BoundedFallback {
            max_history_k: bmc_k,
        }))
    });
    (ForcedTier3Outcome::Proved { scope }, frames_solved)
}

/// Oracle 4 辅助（单策略 `always_denies`）：显式强制进入固定 K `Tier3BoundedK(6)` 编码路径，
/// 断言对比侧 UNSAT 结论的 `ProofScope` 确为 `Tier3BoundedK(6)`，并精确归入
/// `cross_tier_passed` / `cross_tier_failed` / `cross_tier_inconclusive`（绝不忽略错误）。
async fn check_cross_tier_always_denies(
    rep: &mut FamilyReport,
    bundle: &CompiledDogwoodBundle,
    full_outcome: &CheckOutcome,
    full_cfg: &AnalysisConfig,
) {
    const BMC_K: usize = 6;
    let (bmc_res, frames) = run_forced_tier3_always_denies(bundle, BMC_K, full_cfg).await;
    rep.solver_invocations += frames;
    match bmc_res {
        ForcedTier3Outcome::Proved { scope } => {
            assert_eq!(
                scope.tier_used,
                TierLevel::Tier3BoundedK(BMC_K),
                "跨层对比侧 ProofScope 必须确为 Tier3BoundedK({BMC_K}): {scope:?}"
            );
            assert!(
                matches!(
                    scope.bound_certificate,
                    Some(BoundCertificate::BoundedFallback { max_history_k }) if max_history_k == BMC_K
                ),
                "跨层对比侧必须携带 BoundedFallback({BMC_K}) 证书: {scope:?}"
            );
            rep.record_proof_scope(&scope);
            match full_outcome {
                CheckOutcome::Counterexample { witness }
                    if witness.status == WitnessStatus::VerifiedReplay
                        && witness.events.len() <= BMC_K + 1 =>
                {
                    rep.cross_tier_failed += 1;
                    rep.cross_tier_mismatches += 1;
                    rep.soundness_mismatches += 1;
                }
                CheckOutcome::Unknown { .. } => {
                    rep.cross_tier_inconclusive += 1;
                }
                _ => {
                    rep.cross_tier_passed += 1;
                }
            }
        }
        ForcedTier3Outcome::Sat => match full_outcome {
            CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof() => {
                rep.cross_tier_failed += 1;
                rep.cross_tier_mismatches += 1;
                rep.soundness_mismatches += 1;
            }
            CheckOutcome::Unknown { .. } => {
                rep.cross_tier_inconclusive += 1;
            }
            _ => {
                rep.cross_tier_passed += 1;
            }
        },
        ForcedTier3Outcome::Inconclusive(_reason) => {
            rep.cross_tier_inconclusive += 1;
        }
    }
    rep.cross_tier_checks =
        rep.cross_tier_passed + rep.cross_tier_failed + rep.cross_tier_inconclusive;
}

/// Oracle 4 辅助（双策略 `implies`）：显式强制进入固定 K `Tier3BoundedK(6)` 编码路径，
/// 断言对比侧 UNSAT 结论的 `ProofScope` 确为 `Tier3BoundedK(6)`，并精确归入
/// `cross_tier_passed` / `cross_tier_failed` / `cross_tier_inconclusive`。
async fn check_cross_tier_implies(
    rep: &mut FamilyReport,
    lhs: &CompiledDogwoodBundle,
    rhs: &CompiledDogwoodBundle,
    schedule: DeploymentSchedule,
    full_report: &ComparisonReport,
    full_cfg: &AnalysisConfig,
) {
    const BMC_K: usize = 6;
    let (bmc_res, frames) = run_forced_tier3_implies(lhs, rhs, schedule, BMC_K, full_cfg).await;
    rep.solver_invocations += frames;
    let full_has_short_ce = full_report.env_outcomes.iter().any(|e| {
        matches!(
            &e.outcome,
            CheckOutcome::Counterexample { witness }
                if witness.status == WitnessStatus::VerifiedReplay
                    && witness.events.len() <= BMC_K + 1
        )
    });
    match bmc_res {
        ForcedTier3Outcome::Proved { scope } => {
            assert_eq!(
                scope.tier_used,
                TierLevel::Tier3BoundedK(BMC_K),
                "双策略跨层对比侧 ProofScope 必须确为 Tier3BoundedK({BMC_K}): {scope:?}"
            );
            assert!(
                matches!(
                    scope.bound_certificate,
                    Some(BoundCertificate::BoundedFallback { max_history_k }) if max_history_k == BMC_K
                ),
                "双策略跨层对比侧必须携带 BoundedFallback({BMC_K}) 证书: {scope:?}"
            );
            rep.record_proof_scope(&scope);
            if full_has_short_ce {
                rep.cross_tier_failed += 1;
                rep.cross_tier_mismatches += 1;
                rep.soundness_mismatches += 1;
            } else if full_report.inconclusive {
                rep.cross_tier_inconclusive += 1;
            } else {
                rep.cross_tier_passed += 1;
            }
        }
        ForcedTier3Outcome::Sat => {
            if full_report.passed {
                rep.cross_tier_failed += 1;
                rep.cross_tier_mismatches += 1;
                rep.soundness_mismatches += 1;
            } else if full_report.inconclusive {
                rep.cross_tier_inconclusive += 1;
            } else {
                rep.cross_tier_passed += 1;
            }
        }
        ForcedTier3Outcome::Inconclusive(_reason) => {
            rep.cross_tier_inconclusive += 1;
        }
    }
    rep.cross_tier_checks =
        rep.cross_tier_passed + rep.cross_tier_failed + rep.cross_tier_inconclusive;
}

const PRINCIPALS: [&str; 4] = ["alice", "bob", "carol", "vip"];
const RESOURCES: [&str; 2] = ["acct-a", "acct-b"];
const SESSIONS: [&str; 3] = ["s0", "s1", "s2"];
const TIERS: [&str; 3] = ["gold", "silver", "guest"];
const PAYLOADS: [&str; 5] = [
    "SECRET token",
    "WARN draft",
    "benign note",
    "SECRET report",
    "",
];
const AMOUNTS: [i64; 8] = [0, 100, 250, 499, 500, 999, 1000, 5000];
const EXTREME_AMOUNTS: [i64; 5] = [i64::MAX, i64::MIN, i64::MAX - 5, -17, 1];

#[derive(Clone, Copy)]
struct TraceGenOpts {
    min_len: usize,
    max_len: usize,
    clock: ClockDiscipline,
    mirror: MirrorMode,
    extreme_amounts: bool,
    end_action: &'static str,
    step_span: u64,
    include_scan: bool,
}

#[allow(clippy::too_many_arguments)]
fn make_core_event(
    ts: i64,
    action: &str,
    kind: &str,
    principal: &str,
    logged_principal: &str,
    resource: &str,
    session: &str,
    input: Value,
    output: Option<Value>,
    omit_ctx_session: bool,
    seq: usize,
) -> Event {
    let mut b = Event::builder_for(&["Fuzz", "Action"], action, kind)
        .timestamp(ts)
        .principal_for("Fuzz::Agent", principal)
        .resource_for("Fuzz::Account", resource);
    if !omit_ctx_session || kind == "request" {
        b = b.request_context_field("sessionId", Value::String(session.into()));
    }
    if kind == "request" {
        b = b.request_context_field("input", input.clone());
    }
    b = b
        .logged_field("input", input)
        .logged_field(
            "callerPrincipal",
            Value::Entity {
                ty: "Fuzz::Agent".into(),
                id: logged_principal.into(),
            },
        )
        .logged_field(
            "callerResource",
            Value::Entity {
                ty: "Fuzz::Account".into(),
                id: resource.into(),
            },
        )
        .logged_field("requestId", Value::String(format!("req-{seq}")))
        .logged_field("sessionId", Value::String(session.into()));
    if let Some(out) = output {
        b = b.logged_field("output", out);
    }
    b.build()
}

fn next_timestamp(rng: &mut Rng, prev: i64, idx: usize, clock: ClockDiscipline, span: u64) -> i64 {
    match clock {
        ClockDiscipline::Arrival => rng.below(span.saturating_mul(4).max(10)) as i64,
        ClockDiscipline::Nondecreasing => {
            if idx == 0 {
                rng.below(50) as i64
            } else {
                prev + rng.below(span + 1) as i64
            }
        }
        ClockDiscipline::StrictTicks => {
            if idx == 0 {
                rng.below(50) as i64
            } else {
                prev + 1 + rng.below(span.max(1)) as i64
            }
        }
    }
}

fn gen_core_trace(rng: &mut Rng, opts: TraceGenOpts) -> Vec<Event> {
    let len = rng.range_usize(opts.min_len, opts.max_len);
    let mut events = Vec::with_capacity(len);
    let mut ts = 0i64;
    let mut seq = 0usize;
    while events.len() < len {
        let is_last = events.len() + 1 == len;
        ts = next_timestamp(rng, ts, events.len(), opts.clock, opts.step_span);
        let p = *rng.pick(&PRINCIPALS);
        let lp = if !is_last && opts.mirror == MirrorMode::Unchecked && rng.below(3) == 0 {
            *rng.pick(&PRINCIPALS)
        } else {
            p
        };
        let r = *rng.pick(&RESOURCES);
        let s = *rng.pick(&SESSIONS);
        let omit_sess = opts.mirror == MirrorMode::Current && rng.below(3) == 0;
        let amt = if opts.extreme_amounts && rng.below(3) == 0 {
            *rng.pick(&EXTREME_AMOUNTS)
        } else {
            *rng.pick(&AMOUNTS)
        };
        let (action, kind, input, emit_resp) = if is_last {
            if opts.end_action == "Scan" {
                let pl = *rng.pick(&PAYLOADS);
                let inp = Value::Object(BTreeMap::from([
                    ("payload".into(), Value::String(pl.into())),
                    ("amount".into(), Value::Int(amt)),
                ]));
                ("Scan", "request", inp, false)
            } else {
                let mut m = BTreeMap::from([
                    ("user".into(), Value::String(p.into())),
                    ("amount".into(), Value::Int(amt)),
                    ("tier".into(), Value::String((*rng.pick(&TIERS)).into())),
                ]);
                if rng.below(2) == 0 {
                    m.insert("bonus".into(), Value::Int(amt));
                }
                ("Transfer", "request", Value::Object(m), false)
            }
        } else {
            let pick = rng.below(if opts.include_scan { 6 } else { 5 });
            match pick {
                0 => (
                    "Login",
                    "notice",
                    Value::Object(BTreeMap::from([("user".into(), Value::String(p.into()))])),
                    false,
                ),
                1 => (
                    "Approve",
                    "notice",
                    Value::Object(BTreeMap::from([
                        ("user".into(), Value::String(p.into())),
                        ("limit".into(), Value::Int(*rng.pick(&AMOUNTS))),
                    ])),
                    false,
                ),
                2 => (
                    "Revoke",
                    "notice",
                    Value::Object(BTreeMap::from([("user".into(), Value::String(p.into()))])),
                    false,
                ),
                3 => (
                    "Approve",
                    "request",
                    Value::Object(BTreeMap::from([
                        ("user".into(), Value::String(p.into())),
                        ("limit".into(), Value::Int(*rng.pick(&AMOUNTS))),
                    ])),
                    false,
                ),
                4 => {
                    let mut m = BTreeMap::from([
                        ("user".into(), Value::String(p.into())),
                        ("amount".into(), Value::Int(amt)),
                        ("tier".into(), Value::String((*rng.pick(&TIERS)).into())),
                    ]);
                    if rng.below(2) == 0 {
                        m.insert("bonus".into(), Value::Int(amt));
                    }
                    (
                        "Transfer",
                        "request",
                        Value::Object(m),
                        events.len() + 2 < len && rng.below(2) == 0,
                    )
                }
                _ => {
                    let pl = *rng.pick(&PAYLOADS);
                    (
                        "Scan",
                        "request",
                        Value::Object(BTreeMap::from([
                            ("payload".into(), Value::String(pl.into())),
                            ("amount".into(), Value::Int(amt)),
                        ])),
                        events.len() + 2 < len && rng.below(2) == 0,
                    )
                }
            }
        };
        events.push(make_core_event(
            ts,
            action,
            kind,
            p,
            lp,
            r,
            s,
            input.clone(),
            None,
            omit_sess,
            seq,
        ));
        if emit_resp {
            ts = next_timestamp(rng, ts, events.len(), opts.clock, opts.step_span.min(10));
            let out = if action == "Scan" {
                Value::Object(BTreeMap::from([("flagged".into(), Value::Bool(false))]))
            } else {
                Value::Object(BTreeMap::from([(
                    "status".into(),
                    Value::String("ok".into()),
                )]))
            };
            events.push(make_core_event(
                ts,
                action,
                "response",
                p,
                lp,
                r,
                s,
                input,
                Some(out),
                omit_sess,
                seq,
            ));
        }
        seq += 1;
    }
    events
}

// ---------------------------------------------------------------------------
// 全家族 SA 覆盖校验器（同时校验静态四族坐标 + 第五族时序坐标 `temporal_predicates`）
// ---------------------------------------------------------------------------

fn has_duplicate_cubes(results: &[AccessSummaryResult]) -> bool {
    for r in results {
        let mut seen = BTreeSet::new();
        for c in &r.cubes {
            if !seen.insert((c.static_predicates.clone(), c.temporal_predicates.clone())) {
                return true;
            }
        }
    }
    false
}

#[derive(Debug, Clone)]
struct TemporalAggLeafSpec {
    leaf_id: String,
    op: CmpOp,
    lit: i64,
}

#[derive(Debug, Clone)]
struct TemporalWinLeafSpec {
    leaf_id: String,
    window_secs: u64,
    negated: bool,
}

#[derive(Debug, Clone)]
enum TemporalDimSpec {
    AggInterval(Vec<TemporalAggLeafSpec>),
    Window(Vec<TemporalWinLeafSpec>),
    DirectLeaf(String),
}

fn strip_leading_nots_local(mut cond: &Condition) -> (&Condition, bool) {
    let mut neg = false;
    while let ConditionKind::Not { inner } = &cond.kind {
        cond = inner.as_ref();
        neg = !neg;
    }
    (cond, neg)
}

fn eval_int_cmp_local(lhs: i128, op: CmpOp, rhs: i128) -> bool {
    match op {
        CmpOp::Eq => lhs == rhs,
        CmpOp::NotEq => lhs != rhs,
        CmpOp::Lt => lhs < rhs,
        CmpOp::Le => lhs <= rhs,
        CmpOp::Gt => lhs > rhs,
        CmpOp::Ge => lhs >= rhs,
    }
}

fn flip_cmp_local(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Lt => CmpOp::Gt,
        CmpOp::Le => CmpOp::Ge,
        CmpOp::Gt => CmpOp::Lt,
        CmpOp::Ge => CmpOp::Le,
        other => other,
    }
}

fn negate_cmp_local(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::NotEq,
        CmpOp::NotEq => CmpOp::Eq,
        CmpOp::Lt => CmpOp::Ge,
        CmpOp::Le => CmpOp::Gt,
        CmpOp::Gt => CmpOp::Le,
        CmpOp::Ge => CmpOp::Lt,
    }
}

fn within_concrete_u64_local(within: &WithinSpec) -> Option<u64> {
    let WithinSpec::Concrete(iv) = within else {
        return None;
    };
    let secs = iv.checked_seconds()?;
    (secs > 0).then(|| u64::try_from(secs).ok()).flatten()
}

fn match_agg_eq_var_local<'a>(cond: &'a Condition, var_name: &str) -> Option<&'a AggExpr> {
    let ConditionKind::Comparison {
        op: CmpOp::Eq,
        left,
        right,
    } = &cond.kind
    else {
        return None;
    };
    match (left, right) {
        (TemporalTerm::Agg(a), TemporalTerm::Var(v)) if v == var_name => Some(a.as_ref()),
        (TemporalTerm::Var(v), TemporalTerm::Agg(a)) if v == var_name => Some(a.as_ref()),
        _ => None,
    }
}

fn match_var_cmp_int_local(cond: &Condition, var_name: &str) -> Option<(CmpOp, i64)> {
    let ConditionKind::Comparison { op, left, right } = &cond.kind else {
        return None;
    };
    match (left, right) {
        (TemporalTerm::Var(v), TemporalTerm::Integer(n)) if v == var_name => Some((*op, *n)),
        (TemporalTerm::Integer(n), TemporalTerm::Var(v)) if v == var_name => {
            Some((flip_cmp_local(*op), *n))
        }
        _ => None,
    }
}

fn extract_agg_cmp_local(cond: &Condition) -> Option<(&AggExpr, CmpOp, i64)> {
    match &cond.kind {
        ConditionKind::Comparison { op, left, right } => match (left, right) {
            (TemporalTerm::Agg(agg), TemporalTerm::Integer(n)) => Some((agg, *op, *n)),
            (TemporalTerm::Integer(n), TemporalTerm::Agg(agg)) => {
                Some((agg, flip_cmp_local(*op), *n))
            }
            _ => None,
        },
        ConditionKind::Exists { var, body } => {
            let ConditionKind::And { left, right } = &body.kind else {
                return None;
            };
            let name = var.name();
            if let (Some(agg), Some((op, lit))) = (
                match_agg_eq_var_local(left, name),
                match_var_cmp_int_local(right, name),
            ) {
                Some((agg, op, lit))
            } else if let (Some(agg), Some((op, lit))) = (
                match_agg_eq_var_local(right, name),
                match_var_cmp_int_local(left, name),
            ) {
                Some((agg, op, lit))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn lookup_alpha_var_local(env: &[String], name: &str) -> String {
    env.iter()
        .rposition(|bound| bound == name)
        .map_or_else(|| name.to_string(), |idx| format!("_bv{idx}"))
}

fn canonical_agg_sig_local(agg: &AggExpr, env: &mut Vec<String>) -> String {
    match &agg.kind {
        AggExprKind::Count { for_vars, body } => {
            let base = env.len();
            let mut vs = Vec::with_capacity(for_vars.len());
            for (offset, v) in for_vars.iter().enumerate() {
                env.push(v.name().to_string());
                vs.push(format!("_bv{}:{}", base + offset, v.ty.render()));
            }
            let body_sig = canonical_cond_sig_local(body, env);
            env.truncate(base);
            format!("cnt[{}]({})", vs.join(","), body_sig)
        }
        AggExprKind::Sum {
            bound_var,
            for_vars,
            body,
        } => {
            let base = env.len();
            let mut vs = Vec::with_capacity(for_vars.len());
            for (offset, v) in for_vars.iter().enumerate() {
                env.push(v.name().to_string());
                vs.push(format!("_bv{}:{}", base + offset, v.ty.render()));
            }
            let bv_sig = lookup_alpha_var_local(env, bound_var.name());
            let body_sig = canonical_cond_sig_local(body, env);
            env.truncate(base);
            format!("sum({bv_sig})[{}]({body_sig})", vs.join(","))
        }
        AggExprKind::Call(c) => format!("call({})", c.name),
    }
}

fn canonical_pred_sig_local(p: &Predicate, env: &mut Vec<String>) -> String {
    let mut args: Vec<String> = p
        .args
        .iter()
        .map(|a| format!("{}={}", a.name, canonical_term_sig_local(&a.value, env)))
        .collect();
    args.sort();
    format!(
        "{}::{}::{}[{}]",
        p.namespace.join("::"),
        p.action,
        p.kind,
        args.join(",")
    )
}

fn canonical_term_sig_local(term: &TemporalTerm, env: &mut Vec<String>) -> String {
    match term {
        TemporalTerm::Var(name) => format!("Var({})", lookup_alpha_var_local(env, name)),
        TemporalTerm::Array(items) => {
            let elems: Vec<String> = items
                .iter()
                .map(|it| canonical_term_sig_local(it, env))
                .collect();
            format!("[{}]", elems.join(","))
        }
        TemporalTerm::Agg(agg) => canonical_agg_sig_local(agg, env),
        TemporalTerm::Arith { op, left, right } => format!(
            "({op:?} {} {})",
            canonical_term_sig_local(left, env),
            canonical_term_sig_local(right, env)
        ),
        other => format!("{other:?}"),
    }
}

fn canonical_cond_sig_local(cond: &Condition, env: &mut Vec<String>) -> String {
    match &cond.kind {
        ConditionKind::Predicate(p) => canonical_pred_sig_local(p, env),
        ConditionKind::And { left, right } => format!(
            "(&& {} {})",
            canonical_cond_sig_local(left, env),
            canonical_cond_sig_local(right, env)
        ),
        ConditionKind::Or { left, right } => format!(
            "(|| {} {})",
            canonical_cond_sig_local(left, env),
            canonical_cond_sig_local(right, env)
        ),
        ConditionKind::Not { inner } => format!("(! {})", canonical_cond_sig_local(inner, env)),
        ConditionKind::Formerly { within, body } => format!(
            "(F {:?} {})",
            within_concrete_u64_local(within),
            canonical_cond_sig_local(body, env)
        ),
        ConditionKind::Previous { within, body } => format!(
            "(P {:?} {})",
            within_concrete_u64_local(within),
            canonical_cond_sig_local(body, env)
        ),
        ConditionKind::Since {
            left,
            within,
            right,
        } => format!(
            "(S {:?} {} {})",
            within_concrete_u64_local(within),
            canonical_cond_sig_local(left, env),
            canonical_cond_sig_local(right, env)
        ),
        ConditionKind::Comparison { op, left, right } => format!(
            "({op:?} {} {})",
            canonical_term_sig_local(left, env),
            canonical_term_sig_local(right, env)
        ),
        ConditionKind::Tp { var } => format!("(tp {})", lookup_alpha_var_local(env, var.name())),
        ConditionKind::Exists { var, body } => {
            let idx = env.len();
            env.push(var.name().to_string());
            let body_sig = canonical_cond_sig_local(body, env);
            env.pop();
            format!("(E _bv{idx}:{} {body_sig})", var.ty.render())
        }
        other => format!("{other:?}"),
    }
}

fn short_cond_label_local(cond: &Condition) -> String {
    match &cond.kind {
        ConditionKind::Predicate(p) => format!("{}::{}", p.action, p.kind),
        ConditionKind::Formerly { within, body } => {
            let w = within_concrete_u64_local(within).unwrap_or(0);
            format!("{}@{w}s", short_cond_label_local(body))
        }
        ConditionKind::And { left, right } => {
            if matches!(left.kind, ConditionKind::Tp { .. }) {
                short_cond_label_local(right)
            } else if matches!(right.kind, ConditionKind::Tp { .. }) {
                short_cond_label_local(left)
            } else {
                format!(
                    "{}&&{}",
                    short_cond_label_local(left),
                    short_cond_label_local(right)
                )
            }
        }
        ConditionKind::Not { inner } => format!("!{}", short_cond_label_local(inner)),
        _ => "cond".to_string(),
    }
}

fn short_agg_label_local(agg: &AggExpr) -> String {
    match &agg.kind {
        AggExprKind::Count { body, .. } => format!("count({})", short_cond_label_local(body)),
        AggExprKind::Sum {
            bound_var, body, ..
        } => format!(
            "sum({}, {})",
            bound_var.name(),
            short_cond_label_local(body)
        ),
        AggExprKind::Call(c) => c.name.clone(),
    }
}

/// 镜像 `sa/temporal_lattice.rs` 的分组与键去重规则，将每个第五族时序维度键精确回溯至底层可执行时序叶集合。
fn build_env_temporal_dim_specs(
    bundle: &CompiledDogwoodBundle,
    env_bundle: &CompiledEnvBundle,
    clock: ClockDiscipline,
) -> BTreeMap<String, TemporalDimSpec> {
    let TermType::Record { rty } = env_bundle.symenv().request.context.type_of() else {
        return BTreeMap::new();
    };
    let mut agg_groups: BTreeMap<String, (String, Vec<TemporalAggLeafSpec>)> = BTreeMap::new();
    let mut win_groups: BTreeMap<String, (String, Vec<TemporalWinLeafSpec>)> = BTreeMap::new();
    let mut fallback: Vec<&ExecutableTemporalLeaf> = Vec::new();

    for leaf in bundle.executable_leaves() {
        if !rty.contains_key(leaf.id.as_str()) {
            continue;
        }
        let (cond, neg) = strip_leading_nots_local(&leaf.condition);
        if let Some((agg, mut op, lit)) = extract_agg_cmp_local(cond) {
            if neg {
                op = negate_cmp_local(op);
            }
            let agg_key = canonical_agg_sig_local(agg, &mut Vec::new());
            let label = short_agg_label_local(agg);
            agg_groups
                .entry(agg_key)
                .or_insert_with(|| (label, Vec::new()))
                .1
                .push(TemporalAggLeafSpec {
                    leaf_id: leaf.id.clone(),
                    op,
                    lit,
                });
            continue;
        }
        let allow_mono_ordered = clock != ClockDiscipline::Arrival || !leaf.relativized;
        let win_match = match &cond.kind {
            ConditionKind::Formerly { within, body } => {
                within_concrete_u64_local(within).map(|w| {
                    (
                        format!("F|{}", canonical_cond_sig_local(body, &mut Vec::new())),
                        format!("formerly({})", short_cond_label_local(body)),
                        w,
                    )
                })
            }
            ConditionKind::Previous { within, body } if allow_mono_ordered => {
                within_concrete_u64_local(within).map(|w| {
                    (
                        format!("P|{}", canonical_cond_sig_local(body, &mut Vec::new())),
                        format!("previous({})", short_cond_label_local(body)),
                        w,
                    )
                })
            }
            ConditionKind::Since {
                left,
                within,
                right,
            } if allow_mono_ordered => within_concrete_u64_local(within).map(|w| {
                (
                    format!(
                        "S|{}|{}",
                        canonical_cond_sig_local(left, &mut Vec::new()),
                        canonical_cond_sig_local(right, &mut Vec::new())
                    ),
                    format!(
                        "since({},{})",
                        short_cond_label_local(left),
                        short_cond_label_local(right)
                    ),
                    w,
                )
            }),
            _ => None,
        };
        if let Some((gkey, prefix, w)) = win_match {
            win_groups
                .entry(gkey)
                .or_insert_with(|| (prefix, Vec::new()))
                .1
                .push(TemporalWinLeafSpec {
                    leaf_id: leaf.id.clone(),
                    window_secs: w,
                    negated: neg,
                });
            continue;
        }
        fallback.push(leaf);
    }

    let mut ordered: Vec<(String, TemporalDimSpec)> = Vec::new();
    for (_, (label, items)) in agg_groups {
        ordered.push((
            format!("temporal:{label}"),
            TemporalDimSpec::AggInterval(items),
        ));
    }
    for (_, (prefix, items)) in win_groups {
        let distinct_wins: BTreeSet<u64> = items.iter().map(|i| i.window_secs).collect();
        let key = if distinct_wins.len() >= 2 {
            format!("temporal:{prefix}")
        } else {
            let w = *distinct_wins.iter().next().unwrap_or(&0);
            format!("temporal:{prefix}@{w}s")
        };
        ordered.push((key, TemporalDimSpec::Window(items)));
    }
    for leaf in fallback {
        ordered.push((
            format!("temporal:{}", leaf.id),
            TemporalDimSpec::DirectLeaf(leaf.id.clone()),
        ));
    }

    let mut used = BTreeSet::new();
    let mut next_suffix: BTreeMap<String, usize> = BTreeMap::new();
    let mut out = BTreeMap::new();
    for (mut key, spec) in ordered {
        if !used.insert(key.clone()) {
            let base = key.clone();
            let counter = next_suffix.entry(base.clone()).or_insert(2);
            let mut cand = format!("{base}#{counter}");
            while !used.insert(cand.clone()) {
                *counter += 1;
                cand = format!("{base}#{counter}");
            }
            *counter += 1;
            key = cand;
        }
        out.insert(key, spec);
    }
    out
}

fn compile_temporal_pred_checks(
    key: &str,
    label: &str,
    specs: &BTreeMap<String, TemporalDimSpec>,
) -> Vec<(String, bool)> {
    if label == TOP_LABEL || label == "any" {
        return Vec::new();
    }
    let spec = specs.get(key).unwrap_or_else(|| {
        panic!(
            "未能在策略可执行时序叶中定位第五族时序维度 `{key}` (label=`{label}`, known={:?})",
            specs.keys().collect::<Vec<_>>()
        )
    });
    match spec {
        TemporalDimSpec::DirectLeaf(lid) => match label {
            "true" => vec![(lid.clone(), true)],
            "false" => vec![(lid.clone(), false)],
            other => panic!("未识别 DirectLeaf 时序标签 `{key}` -> `{other}`"),
        },
        TemporalDimSpec::Window(items) => {
            let (want_pos, win_str) = if let Some(rest) = label.strip_prefix("!within ") {
                (false, rest)
            } else if let Some(rest) = label.strip_prefix("within ") {
                (true, rest)
            } else {
                panic!("未识别窗口链时序标签 `{key}` -> `{label}`");
            };
            let w: u64 = win_str
                .strip_suffix('s')
                .and_then(|s| s.parse::<u64>().ok())
                .unwrap_or_else(|| panic!("无法解析窗口秒数 `{key}` -> `{label}`"));
            let matched: Vec<(String, bool)> = items
                .iter()
                .filter(|it| it.window_secs == w)
                .map(|it| {
                    let expected = if want_pos { !it.negated } else { it.negated };
                    (it.leaf_id.clone(), expected)
                })
                .collect();
            assert!(
                !matched.is_empty(),
                "窗口链 `{key}` 中未找到窗口 {w}s 对应的时序叶: {items:?}"
            );
            matched
        }
        TemporalDimSpec::AggInterval(items) => {
            let first_branch = label.split(" || ").next().unwrap_or(label).trim();
            let sample: i128 = if let Some(h) = first_branch.strip_prefix("< ") {
                h.parse::<i128>()
                    .unwrap_or_else(|e| panic!("解析区间上界失败 `{first_branch}`: {e}"))
                    - 1
            } else if let Some(l) = first_branch.strip_prefix(">= ") {
                l.parse::<i128>()
                    .unwrap_or_else(|e| panic!("解析区间下界失败 `{first_branch}`: {e}"))
            } else if let Some(v) = first_branch.strip_prefix("== ") {
                v.parse::<i128>()
                    .unwrap_or_else(|e| panic!("解析区间等值失败 `{first_branch}`: {e}"))
            } else if let Some(body) = first_branch
                .strip_prefix('[')
                .and_then(|s| s.strip_suffix(')'))
            {
                let (lo, _hi) = body
                    .split_once(", ")
                    .unwrap_or_else(|| panic!("解析半开区间失败 `{first_branch}`"));
                lo.parse::<i128>()
                    .unwrap_or_else(|e| panic!("解析半开区间左端失败 `{first_branch}`: {e}"))
            } else {
                panic!("未识别整数区间时序标签 `{key}` -> `{label}`");
            };
            items
                .iter()
                .map(|it| {
                    (
                        it.leaf_id.clone(),
                        eval_int_cmp_local(sample, it.op, i128::from(it.lit)),
                    )
                })
                .collect()
        }
    }
}

struct CompiledCubeMatcher {
    static_pset: CedarPolicySet,
    temporal_checks: Vec<(String, bool)>,
}

struct CompiledSummaryMatcher {
    by_action: BTreeMap<String, Vec<CompiledCubeMatcher>>,
}

impl CompiledSummaryMatcher {
    fn compile(
        bundle: &CompiledDogwoodBundle,
        results: &[AccessSummaryResult],
        cfg: &AnalysisConfig,
    ) -> Self {
        let mut by_action: BTreeMap<String, Vec<CompiledCubeMatcher>> = BTreeMap::new();
        for res in results {
            let env_bundle = bundle.envs().iter().find(|e| *e.env_summary() == res.env);
            let temporal_specs = env_bundle
                .map(|eb| build_env_temporal_dim_specs(bundle, eb, cfg.clock))
                .unwrap_or_default();
            let entry = by_action.entry(res.env.action.clone()).or_default();
            for cube in &res.cubes {
                let single_res = AccessSummaryResult {
                    env: res.env.clone(),
                    sigma_kind: SigmaKind::May,
                    dimensions: res.dimensions.clone(),
                    cubes: vec![SummaryCube {
                        temporal_predicates: BTreeMap::new(),
                        ..cube.clone()
                    }],
                    queries_used: 0,
                    truncated: false,
                    global_minimality_certified: true,
                    proof_scope: Some(ProofScope::from_config(
                        cfg,
                        ProviderModelTier::None,
                        TierLevel::Tier0ZeroHistory,
                    )),
                    single_parent_axioms: Vec::new(),
                    required_entity_attr_has_tests: Vec::new(),
                    minimality_cert: None,
                };
                let static_src = export_ceiling(&[single_res]).unwrap_or_else(|e| {
                    panic!(
                        "编译单立方体静态匹配器失败 (env={}, cube={cube:?}): {e}",
                        res.env
                    )
                });
                let static_pset = CedarPolicySet::from_str(&static_src)
                    .expect("单立方体静态匹配器必须可解析为 Cedar PolicySet");

                let mut temporal_checks = Vec::new();
                for (tk, tl) in &cube.temporal_predicates {
                    temporal_checks.extend(compile_temporal_pred_checks(tk, tl, &temporal_specs));
                }
                entry.push(CompiledCubeMatcher {
                    static_pset,
                    temporal_checks,
                });
            }
        }
        Self { by_action }
    }

    fn covers(
        &self,
        lowered: &LoweredPolicySet,
        ev: &Event,
        leaf_bindings: &TemporalBindings,
        rep: &mut FamilyReport,
    ) -> (bool, bool) {
        let Ok((req, entities)) = lowered.decision_request(ev) else {
            rep.decision_request_errors += 1;
            return (false, false);
        };
        let action_uid = if ev.namespace().is_empty() {
            ev.action().to_string()
        } else {
            format!("{}::\"{}\"", ev.namespace().join("::"), ev.action())
        };
        let Some(cubes) = self.by_action.get(&action_uid) else {
            return (false, false);
        };
        let auth = CedarAuthorizer::new();
        let has_temporal_predicates = cubes.iter().any(|c| !c.temporal_checks.is_empty());
        let covered = cubes.iter().any(|c| {
            auth.is_authorized(&req, &c.static_pset, &entities)
                .decision()
                == CedarDecision::Allow
                && c.temporal_checks
                    .iter()
                    .all(|(lid, exp)| leaf_bindings.get(lid).copied() == Some(*exp))
        });
        (covered, has_temporal_predicates)
    }
}

struct SummaryCoveragePack {
    bundle: CompiledDogwoodBundle,
    zero_matcher: CompiledSummaryMatcher,
    may_matcher: CompiledSummaryMatcher,
    cond_matcher: CompiledSummaryMatcher,
    cap_matcher: Option<CompiledSummaryMatcher>,
    may_ceil: CedarPolicySet,
    cond_ceil: CedarPolicySet,
    cap_ceil: Option<CedarPolicySet>,
    also_check_empty_entities: bool,
}

impl SummaryCoveragePack {
    async fn build(
        rep: &mut FamilyReport,
        bundle: CompiledDogwoodBundle,
        budget: &AccessSummaryBudget,
        capped_budget: Option<&AccessSummaryBudget>,
        cfg: &AnalysisConfig,
        also_check_empty_entities: bool,
        label: &str,
    ) -> Self {
        let (z, m, c) = tokio::join!(
            summarize_access(&bundle, SigmaKind::Zero, budget, cfg),
            summarize_access(&bundle, SigmaKind::May, budget, cfg),
            summarize_access(&bundle, SigmaKind::Cond, budget, cfg),
        );
        let z = z.unwrap_or_else(|e| panic!("{label} Sigma_zero 失败: {e}"));
        let m = m.unwrap_or_else(|e| panic!("{label} Sigma_may 失败: {e}"));
        let c = c.unwrap_or_else(|e| panic!("{label} Sigma_cond 失败: {e}"));
        assert!(
            export_ceiling(&z).is_err(),
            "{label}: export_ceiling 必须拒绝 SigmaKind::Zero"
        );
        assert!(
            export_static_projection_ceiling(&z).is_err(),
            "{label}: export_static_projection_ceiling 必须拒绝 SigmaKind::Zero"
        );
        for grp in [&z, &m, &c] {
            rep.record_executed_summary(grp);
            if has_duplicate_cubes(grp) {
                rep.soundness_mismatches += 1;
            }
        }
        let may_ceil = export_sound_ceiling_pset(&m)
            .unwrap_or_else(|| panic!("{label}: Sigma_may 必须可导出红线"));
        let cond_ceil = export_sound_ceiling_pset(&c)
            .unwrap_or_else(|| panic!("{label}: Sigma_cond 必须可导出静态投影红线"));

        let (cap_matcher, cap_ceil) = if let Some(cbud) = capped_budget {
            let mc = summarize_access(&bundle, SigmaKind::May, cbud, cfg)
                .await
                .unwrap_or_else(|e| panic!("{label} BudgetCapped Sigma_may 失败: {e}"));
            rep.record_executed_summary(&mc);
            if has_duplicate_cubes(&mc) {
                rep.soundness_mismatches += 1;
            }
            assert!(
                mc.iter().any(|r| r.truncated
                    && r.cubes
                        .iter()
                        .any(|cb| cb.status == CubeStatus::BudgetCappedOverApprox)),
                "{label}: BudgetCapped 必须触发 BudgetCappedOverApprox"
            );
            let pset = export_sound_ceiling_pset(&mc)
                .unwrap_or_else(|| panic!("{label}: BudgetCapped Sigma_may 必须可导出红线"));
            let matcher = CompiledSummaryMatcher::compile(&bundle, &mc, cfg);
            (Some(matcher), Some(pset))
        } else {
            (None, None)
        };

        let zero_matcher = CompiledSummaryMatcher::compile(&bundle, &z, cfg);
        let may_matcher = CompiledSummaryMatcher::compile(&bundle, &m, cfg);
        let cond_matcher = CompiledSummaryMatcher::compile(&bundle, &c, cfg);
        Self {
            bundle,
            zero_matcher,
            may_matcher,
            cond_matcher,
            cap_matcher,
            may_ceil,
            cond_ceil,
            cap_ceil,
            also_check_empty_entities,
        }
    }

    fn verify_step(
        &self,
        rep: &mut FamilyReport,
        ev: &Event,
        idx: usize,
        dec: DecisionKind,
        leaf_bindings: &TemporalBindings,
    ) {
        if dec == DecisionKind::Allow {
            rep.summary_coverage_checks += 1;
            let (may_ok, _) =
                self.may_matcher
                    .covers(self.bundle.lowered(), ev, leaf_bindings, rep);
            if !may_ok {
                rep.sa_coverage_misses += 1;
            }

            rep.summary_coverage_checks += 1;
            let (cond_ok, checked_temporal) =
                self.cond_matcher
                    .covers(self.bundle.lowered(), ev, leaf_bindings, rep);
            if checked_temporal {
                rep.cond_temporal_coverage_checks += 1;
            }
            if !cond_ok {
                rep.sa_coverage_misses += 1;
            }

            if let Some(ref cap_m) = self.cap_matcher {
                rep.summary_coverage_checks += 1;
                let (cap_ok, _) = cap_m.covers(self.bundle.lowered(), ev, leaf_bindings, rep);
                if !cap_ok {
                    rep.sa_coverage_misses += 1;
                }
            }

            if idx == 0 {
                rep.summary_coverage_checks += 1;
                let (zero_ok, _) =
                    self.zero_matcher
                        .covers(self.bundle.lowered(), ev, leaf_bindings, rep);
                if !zero_ok {
                    rep.sa_coverage_misses += 1;
                }
            }
        }

        let mut ceilings: Vec<(CeilingKind, &CedarPolicySet)> = vec![
            (CeilingKind::SigmaMay, &self.may_ceil),
            (CeilingKind::SigmaCondProjection, &self.cond_ceil),
        ];
        if let Some(ref cp) = self.cap_ceil {
            ceilings.push((CeilingKind::BudgetCappedMay, cp));
        }
        check_ceiling_oracle_step(
            rep,
            self.bundle.lowered(),
            ev,
            dec,
            &ceilings,
            self.also_check_empty_entities,
        );
    }

    fn verify_trace(
        &self,
        rep: &mut FamilyReport,
        evs: &[Event],
        partitioned: bool,
        cfg: &AnalysisConfig,
    ) {
        for (idx, step_opt) in
            submit_all_steps_with_leaves(rep, self.bundle.lowered(), evs, partitioned, cfg)
                .into_iter()
                .enumerate()
        {
            if let Some((dec, _, leaves)) = step_opt {
                self.verify_step(rep, &evs[idx], idx, dec, &leaves);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// F1–F9 核心族群实现（分层随机策略 AST 生成 + 多随机种子 >= 100,000 迹压测）
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct FamilyRunOpts {
    seed: u64,
    traces: usize,
    random_policies: usize,
    full_matrix: bool,
    max_switch_at: usize,
    run_template_smt: bool,
}

async fn run_f1_formerly_clocks_mirrors_and_sa(opts: FamilyRunOpts) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F1".into(),
        name: "Tier-0/1 静态 + 多窗口 formerly + forbid 遮蔽（3x3 时钟×镜像）+ SA 红线精度".into(),
        ..FamilyReport::default()
    };
    let tight_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 5m Fuzz::Action::"Approve"::notice{} };
        forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount >= 1000 };
        forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount >= 5000 };
    "#;
    let loose_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 15m Fuzz::Action::"Approve"::notice{} };
    "#;
    let equiv_a = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            formerly within 5m Fuzz::Action::"Approve"::notice{}
            && formerly within 15m Fuzz::Action::"Approve"::notice{}
        };
    "#;
    let equiv_b = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 5m Fuzz::Action::"Approve"::notice{} };
    "#;
    let disj_rhs = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount >= 1000 };
    "#;
    let ovf_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount + 9223372036854775807 > 0 };
    "#;
    let mut rng = Rng(opts.seed);

    let combos: Vec<(ClockDiscipline, MirrorMode)> = if opts.full_matrix {
        vec![
            (ClockDiscipline::Arrival, MirrorMode::Strict),
            (ClockDiscipline::Arrival, MirrorMode::Current),
            (ClockDiscipline::Arrival, MirrorMode::Unchecked),
            (ClockDiscipline::Nondecreasing, MirrorMode::Strict),
            (ClockDiscipline::Nondecreasing, MirrorMode::Current),
            (ClockDiscipline::Nondecreasing, MirrorMode::Unchecked),
            (ClockDiscipline::StrictTicks, MirrorMode::Strict),
            (ClockDiscipline::StrictTicks, MirrorMode::Current),
            (ClockDiscipline::StrictTicks, MirrorMode::Unchecked),
        ]
    } else {
        vec![
            (ClockDiscipline::Nondecreasing, MirrorMode::Strict),
            (ClockDiscipline::Arrival, MirrorMode::Current),
            (ClockDiscipline::StrictTicks, MirrorMode::Unchecked),
        ]
    };

    let sa_traces = (opts.traces / 4).max(1);
    let matrix_traces = opts.traces.saturating_sub(sa_traces);
    let base_per_combo = matrix_traces / combos.len();
    let rem = matrix_traces % combos.len();

    for (combo_idx, (clock, mirror)) in combos.into_iter().enumerate() {
        let cfg = AnalysisConfig {
            clock,
            mirror,
            ..fuzz_config()
        };
        let tight = compile_core(tight_src, true, false, &cfg);
        let loose = compile_core(loose_src, true, false, &cfg);
        let ea = compile_core(equiv_a, true, false, &cfg);
        let eb = compile_core(equiv_b, true, false, &cfg);
        let dr = compile_core(disj_rhs, true, false, &cfg);
        let ovf = compile_core(ovf_src, true, false, &cfg);
        if combo_idx == 0 {
            for b in [&tight, &loose, &ea, &eb, &dr, &ovf] {
                rep.record_template_bundle(b);
            }
        }
        if opts.run_template_smt {
            let (r_imp, r_rev, r_eq, r_disj, r_safe, r_err) = tokio::join!(
                check_implies(&tight, &loose, DeploymentSchedule::ColdStart, &cfg),
                check_implies(&loose, &tight, DeploymentSchedule::ColdStart, &cfg),
                check_equivalent(&ea, &eb, DeploymentSchedule::ColdStart, &cfg),
                check_disjoint(&tight, &dr, DeploymentSchedule::ColdStart, &cfg),
                check_never_errors(&tight, &cfg),
                check_never_errors(&ovf, &cfg),
            );
            let (r_imp, r_rev, r_eq, r_disj, r_safe, r_err) = (
                r_imp.expect("F1 imp"),
                r_rev.expect("F1 rev"),
                r_eq.expect("F1 eq"),
                r_disj.expect("F1 disj"),
                r_safe.expect("F1 safe"),
                r_err.expect("F1 err"),
            );
            rep.record_executed_comparison(&r_imp);
            rep.record_executed_comparison(&r_rev);
            rep.record_executed_comparison(&r_eq);
            rep.record_executed_comparison(&r_disj);
            rep.solver_invocations += 2;
            rep.record_executed_outcome(&r_safe);
            rep.record_executed_outcome(&r_err);
            assert_comparison_contract(&r_imp, "F1 imp");
            assert_comparison_contract(&r_eq, "F1 eq");
            assert_comparison_contract(&r_disj, "F1 disj");
            assert!(
                r_imp.passed && r_eq.passed && r_disj.passed,
                "F1 ({clock},{mirror}) 应无界 Proved"
            );
            assert!(!r_rev.passed, "F1 ({clock},{mirror}) 反向应产反例");
            assert!(matches!(r_safe, CheckOutcome::Proved { .. }));
            for e in &r_rev.env_outcomes {
                if let CheckOutcome::Counterexample { witness } = &e.outcome {
                    check_witness_recorded(
                        &mut rep,
                        witness,
                        &[(loose.lowered(), false), (tight.lowered(), false)],
                        &cfg,
                    );
                }
            }
            if let CheckOutcome::Counterexample { witness } = r_err {
                check_witness_recorded(&mut rep, &witness, &[(ovf.lowered(), false)], &cfg);
            } else {
                panic!("F1 ovf 应产出错误反例");
            }
            if combo_idx == 0 {
                check_cross_tier_implies(
                    &mut rep,
                    &tight,
                    &loose,
                    DeploymentSchedule::ColdStart,
                    &r_imp,
                    &cfg,
                )
                .await;
            }
        }
        let n_traces = base_per_combo + usize::from(combo_idx < rem);
        for _ in 0..n_traces {
            let evs = gen_core_trace(
                &mut rng,
                TraceGenOpts {
                    min_len: 3,
                    max_len: 12,
                    clock,
                    mirror,
                    extreme_amounts: false,
                    end_action: "Transfer",
                    step_span: 240,
                    include_scan: false,
                },
            );
            rep.traces += 1;
            rep.submitted_events += evs.len();
            let st = submit_all_steps(&mut rep, tight.lowered(), &evs, false, &cfg);
            let sl = submit_all_steps(&mut rep, loose.lowered(), &evs, false, &cfg);
            let sea = submit_all_steps(&mut rep, ea.lowered(), &evs, false, &cfg);
            let seb = submit_all_steps(&mut rep, eb.lowered(), &evs, false, &cfg);
            let sdr = submit_all_steps(&mut rep, dr.lowered(), &evs, false, &cfg);
            for i in 0..evs.len() {
                if let (Some((dt, et)), Some((dl, _))) = (&st[i], &sl[i])
                    && (!et.is_empty()
                        || (*dt == DecisionKind::Allow && *dl != DecisionKind::Allow))
                {
                    rep.soundness_mismatches += 1;
                }
                if let (Some((da, _)), Some((db, _))) = (&sea[i], &seb[i])
                    && da != db
                {
                    rep.soundness_mismatches += 1;
                }
                if let (Some((dt, _)), Some((dd, _))) = (&st[i], &sdr[i])
                    && *dt == DecisionKind::Allow
                    && *dd == DecisionKind::Allow
                {
                    rep.soundness_mismatches += 1;
                }
            }
        }
    }

    // 分层随机策略 AST 生成器：Tier0ZeroHistory 静态策略对 + Tier1AbstractOver 单调性专项 + FlatMultiplicity 随机 formerly 策略对
    let sa_cfg = fuzz_config();
    let mut rand_pairs: Vec<(CompiledDogwoodBundle, CompiledDogwoodBundle)> = Vec::new();
    let mut rand_t1_unsat: Vec<CompiledDogwoodBundle> = Vec::new();
    let mut rand_sa_pack: Option<SummaryCoveragePack> = None;
    for ridx in 0..opts.random_policies {
        let tier = *rng.pick(&["gold", "silver"]);
        let vip = *rng.pick(&["vip", "alice", "bob"]);
        let lo_cap = 150 + (rng.below(6) as i64) * 50;
        let hi_cap = lo_cap + 250 + (rng.below(6) as i64) * 100;
        let forb_cap = hi_cap + 200;
        let t0_tight_src = format!(
            r#"
            permit(principal == Fuzz::Agent::"{vip}", action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.amount < {lo_cap} }};
            permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.tier == "{tier}" && context.input.amount < {lo_cap} }};
            forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.amount >= {forb_cap} }};
            "#
        );
        let t0_loose_src = format!(
            r#"
            permit(principal == Fuzz::Agent::"{vip}", action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.amount < {hi_cap} }};
            permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.tier == "{tier}" && context.input.amount < {hi_cap} }};
            "#
        );
        let b_t0_t = compile_core(&t0_tight_src, true, false, &sa_cfg);
        let b_t0_l = compile_core(&t0_loose_src, true, false, &sa_cfg);
        rep.record_random_bundle(&b_t0_t);
        rep.record_random_bundle(&b_t0_l);
        let cert_t0 = classify_bundle(&b_t0_t, &sa_cfg).expect("F1 rand Tier0 classify");
        assert_eq!(cert_t0.tier, TierLevel::Tier0ZeroHistory);
        let r_t0 = check_implies(&b_t0_t, &b_t0_l, DeploymentSchedule::ColdStart, &sa_cfg)
            .await
            .expect("F1 rand Tier0 implies");
        rep.record_executed_comparison(&r_t0);
        assert_comparison_contract(&r_t0, "F1 rand Tier0 implies");
        assert!(r_t0.passed, "F1 随机静态策略紧缩须无界成立: {r_t0}");
        rand_pairs.push((b_t0_t, b_t0_l));

        let ev_act = *rng.pick(&["Approve", "Login"]);
        let w_t = 60 + rng.below(6) * 60;
        let w_l = w_t + 120 + rng.below(5) * 60;

        // Tier-1 专项：跨叶窗口单调性矛盾，验证真实执行路径命中 `Tier1AbstractOver`
        let t1_unsat_src = format!(
            r#"
            permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.tier == "{tier}" && context.input.amount < {hi_cap} }}
            when temporal {{ formerly within {w_t}s Fuzz::Action::"{ev_act}"::notice{{}} }}
            unless temporal {{ formerly within {w_l}s Fuzz::Action::"{ev_act}"::notice{{}} }};
            "#
        );
        let b_t1_u = compile_core(&t1_unsat_src, true, false, &sa_cfg);
        rep.record_random_bundle(&b_t1_u);
        let o_t1 = check_always_denies(&b_t1_u, &sa_cfg)
            .await
            .expect("F1 rand Tier1 unsat");
        rep.solver_invocations += 1;
        match &o_t1 {
            CheckOutcome::Proved { scope } => {
                assert_eq!(
                    scope.tier_used,
                    TierLevel::Tier1AbstractOver,
                    "F1 窗口单调性矛盾必须由 Tier1AbstractOver 证毕，实际: {scope:?}"
                );
                assert!(scope.is_unbounded_global_proof());
                rep.record_proof_scope(scope);
            }
            other => panic!("F1 Tier1 单调性矛盾策略须无界 Proved: {other:?}"),
        }
        rand_t1_unsat.push(b_t1_u);

        let fm_tight_src = format!(
            r#"
            permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.tier == "{tier}" && context.input.amount < {hi_cap} }}
            when temporal {{ formerly within {w_t}s Fuzz::Action::"{ev_act}"::notice{{}} }};
            forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.amount >= {lo_cap} && principal != Fuzz::Agent::"{vip}" }};
            "#
        );
        let fm_loose_src = format!(
            r#"
            permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.tier == "{tier}" && context.input.amount < {forb_cap} }}
            when temporal {{ formerly within {w_l}s Fuzz::Action::"{ev_act}"::notice{{}} }};
            "#
        );
        let b_fm_t = compile_core(&fm_tight_src, true, false, &sa_cfg);
        let b_fm_l = compile_core(&fm_loose_src, true, false, &sa_cfg);
        rep.record_random_bundle(&b_fm_t);
        rep.record_random_bundle(&b_fm_l);
        let cert_fm = classify_bundle(&b_fm_t, &sa_cfg).expect("F1 rand Flat classify");
        assert!(matches!(
            cert_fm.fragment,
            Some(DecidableFragment::FlatMultiplicity)
        ));
        let r_fm = check_implies(&b_fm_t, &b_fm_l, DeploymentSchedule::ColdStart, &sa_cfg)
            .await
            .expect("F1 rand Flat implies");
        rep.record_executed_comparison(&r_fm);
        assert_comparison_contract(&r_fm, "F1 rand Flat implies");
        assert!(r_fm.passed, "F1 随机 formerly 紧缩须无界成立: {r_fm}");
        if ridx == 0 {
            let r_bud = AccessSummaryBudget {
                max_dims: 5,
                max_queries: 64,
                ..AccessSummaryBudget::default()
            };
            rand_sa_pack = Some(
                SummaryCoveragePack::build(
                    &mut rep,
                    b_fm_t.clone(),
                    &r_bud,
                    None,
                    &sa_cfg,
                    true,
                    "F1 rand SA",
                )
                .await,
            );
        }
        rand_pairs.push((b_fm_t, b_fm_l));
    }

    // 保留 SA 分层抽象 + BudgetCappedOverApprox + SigmaKind::Zero 拒绝 + 第五族时序坐标覆盖 + Oracle 3 红线精度核验。
    let full = AccessSummaryBudget {
        max_dims: 6,
        max_queries: 128,
        ..AccessSummaryBudget::default()
    };
    let capped = AccessSummaryBudget {
        max_dims: 6,
        max_queries: 3,
        ..AccessSummaryBudget::default()
    };
    let sa_pol = r#"
        permit(principal == Fuzz::Agent::"vip", action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.tier == "gold" && context.input.amount < 1000 };
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.tier == "silver" }
        when temporal { formerly within 10m Fuzz::Action::"Approve"::notice{} };
        forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount >= 500 && principal != Fuzz::Agent::"vip" };
    "#;
    let sa_bundle = compile_core(sa_pol, true, false, &sa_cfg);
    rep.record_template_bundle(&sa_bundle);
    let tmpl_sa_pack = if opts.run_template_smt {
        Some(
            SummaryCoveragePack::build(
                &mut rep,
                sa_bundle.clone(),
                &full,
                Some(&capped),
                &sa_cfg,
                true,
                "F1 template SA",
            )
            .await,
        )
    } else {
        None
    };

    for t in 0..sa_traces {
        let evs = gen_core_trace(
            &mut rng,
            TraceGenOpts {
                min_len: 3,
                max_len: 12,
                clock: ClockDiscipline::Nondecreasing,
                mirror: MirrorMode::Strict,
                extreme_amounts: false,
                end_action: "Transfer",
                step_span: 360,
                include_scan: false,
            },
        );
        rep.traces += 1;
        rep.submitted_events += evs.len();
        if let Some(ref pack) = tmpl_sa_pack {
            pack.verify_trace(&mut rep, &evs, false, &sa_cfg);
        }
        if !rand_pairs.is_empty() {
            let (bt, bl) = &rand_pairs[t % rand_pairs.len()];
            let rt = submit_all_steps(&mut rep, bt.lowered(), &evs, false, &sa_cfg);
            let rl = submit_all_steps(&mut rep, bl.lowered(), &evs, false, &sa_cfg);
            for i in 0..evs.len() {
                if let (Some((dt, _)), Some((dl, _))) = (&rt[i], &rl[i])
                    && *dt == DecisionKind::Allow
                    && *dl != DecisionKind::Allow
                {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        if !rand_t1_unsat.is_empty() {
            let bu = &rand_t1_unsat[t % rand_t1_unsat.len()];
            for r in submit_all_steps(&mut rep, bu.lowered(), &evs, false, &sa_cfg)
                .into_iter()
                .flatten()
            {
                if r.0 != DecisionKind::Deny {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        if let Some(ref rpack) = rand_sa_pack {
            rpack.verify_trace(&mut rep, &evs, false, &sa_cfg);
        }
    }

    rep.finalize_metrics();
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

async fn run_f2_tier2_count_sum_partition(opts: FamilyRunOpts) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F2".into(),
        name: "Tier-2 FlatMultiplicity (ConvexBox/IntegerCone) + Global/Partitioned + 跨分区串扰"
            .into(),
        ..FamilyReport::default()
    };
    let cnt4 = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (n: Long). (
                (count for (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{} && tp(t))
                )) == n && n >= 4
            )
        };
    "#;
    let cnt2 = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (n: Long). (
                (count for (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{} && tp(t))
                )) == n && n >= 2
            )
        };
    "#;
    let sum_le500 = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (total: Long). (
                (sum a for (a: Long), (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{ input.amount: a } && tp(t))
                )) == total && total <= 500
            )
        };
    "#;
    let sum_le1000 = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (total: Long). (
                (sum a for (a: Long), (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{ input.amount: a } && tp(t))
                )) == total && total <= 1000
            )
        };
    "#;
    let sum_ge1000 = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (total: Long). (
                (sum a for (a: Long), (t: Timepoint). where (
                    formerly within 1h (Fuzz::Action::"Transfer"::request{ input.amount: a } && tp(t))
                )) == total && total >= 1000
            )
        };
    "#;
    let bleed_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 1h Fuzz::Action::"Approve"::notice{} };
    "#;
    let def_cfg = fuzz_config();
    let buggy = compile_core(bleed_src, false, false, &def_cfg);
    let fixed = compile_core(bleed_src, true, false, &def_cfg);
    rep.record_template_bundle(&buggy);
    rep.record_template_bundle(&fixed);
    if opts.run_template_smt {
        let iso_keys = vec![vec!["callerPrincipal".into()], vec!["sessionId".into()]];
        let buggy_env = buggy
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .unwrap();
        let fixed_env = fixed
            .envs()
            .iter()
            .find(|e| e.env_summary().action.contains("Transfer"))
            .unwrap();
        let (rb_bad, rb_ok) = tokio::join!(
            solve_cross_partition_bleed(&buggy, buggy_env, &iso_keys, &def_cfg),
            solve_cross_partition_bleed(&fixed, fixed_env, &iso_keys, &def_cfg),
        );
        rep.solver_invocations += 2;
        let rb_bad = rb_bad.expect("F2 bleed bad");
        let rb_ok = rb_ok.expect("F2 bleed ok");
        rep.record_executed_outcome(&rb_bad);
        rep.record_executed_outcome(&rb_ok);
        match rb_bad {
            CheckOutcome::Counterexample { witness } => {
                rep.counterexamples_detected += 1;
                rep.verified_witnesses_checked += 1;
                if !verify_bleed_witness(
                    &witness,
                    buggy.lowered(),
                    &[&["callerPrincipal"], &["sessionId"]],
                    &def_cfg,
                ) {
                    rep.unreproducible_witnesses += 1;
                }
            }
            other => panic!("F2 未 pin sessionId 应检出跨分区泄漏: {other:?}"),
        }
        assert!(matches!(rb_ok, CheckOutcome::Proved { .. }));
    }

    let mut rng = Rng(opts.seed);
    let sa_bud = AccessSummaryBudget {
        max_dims: 4,
        max_queries: 64,
        ..AccessSummaryBudget::default()
    };
    let sum_sa_pack = if opts.run_template_smt {
        let sum_b_ceil = compile_core(sum_le500, true, false, &def_cfg);
        Some(
            SummaryCoveragePack::build(
                &mut rep,
                sum_b_ceil,
                &sa_bud,
                None,
                &def_cfg,
                true,
                "F2 template sum SA",
            )
            .await,
        )
    } else {
        None
    };

    // 分层随机 FlatMultiplicity (count / sum + 静态守卫 + 绕开 Tier-1 的单叶计数/求和矛盾) 策略生成器
    let mut rand_f2_pairs: Vec<(CompiledDogwoodBundle, CompiledDogwoodBundle)> = Vec::new();
    let mut rand_f2_unsat: Vec<CompiledDogwoodBundle> = Vec::new();
    let mut rand_f2_sa_pack: Option<SummaryCoveragePack> = None;
    for ridx in 0..opts.random_policies {
        let win_mins = 10 + rng.below(6) * 10;
        let win_long = win_mins + 10 + rng.below(4) * 10;
        let tier = *rng.pick(&["gold", "silver"]);
        let forb_amt = 500 + (rng.below(4) as i64) * 250;
        let (t_src, l_src, u_src) = if ridx % 2 == 0 {
            let lo = 200 + (rng.below(5) as i64) * 100;
            let hi = lo + 250 + (rng.below(4) as i64) * 150;
            (
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.tier == "{tier}" }}
                    when temporal {{
                        exists (total: Long). (
                            (sum a for (a: Long), (t: Timepoint). where (
                                formerly within {win_mins}m (Fuzz::Action::"Transfer"::request{{ input.amount: a }} && tp(t))
                            )) == total && total <= {lo}
                        )
                    }};
                    forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.amount >= {forb_amt} }};
                    "#
                ),
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.tier == "{tier}" }}
                    when temporal {{
                        exists (total: Long). (
                            (sum a for (a: Long), (t: Timepoint). where (
                                formerly within {win_mins}m (Fuzz::Action::"Transfer"::request{{ input.amount: a }} && tp(t))
                            )) == total && total <= {hi}
                        )
                    }};
                    "#
                ),
                // 过滤子集 Approve(input.limit == lim) 计数 >= 2 且同窗超集 Approve 计数 <= 1（纯整数、不同 body_key 绕开 Tier-1），
                // 强制由 Tier-2 FlatMultiplicity（IntegerCone / ExistsCountFinite）毫秒级无界证毕
                {
                    let lim = *rng.pick(&[100i64, 250, 500, 1000]);
                    format!(
                        r#"
                        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                        when {{ context.input.tier == "{tier}" && context.input.amount < {forb_amt} }}
                        when temporal {{
                            (exists (c1: Long). (
                                (count for (t: Timepoint). where (
                                    formerly within {win_mins}m (Fuzz::Action::"Approve"::notice{{ input.limit: {lim} }} && tp(t))
                                )) == c1 && c1 >= 2
                            ))
                            && (exists (c2: Long). (
                                (count for (t: Timepoint). where (
                                    formerly within {win_mins}m (Fuzz::Action::"Approve"::notice{{}} && tp(t))
                                )) == c2 && c2 <= 1
                            ))
                        }};
                        "#
                    )
                },
            )
        } else {
            let lo_n = 1 + rng.below(3) as i64;
            let hi_n = lo_n + 1 + rng.below(2) as i64;
            let lim = *rng.pick(&[100i64, 250, 500, 1000]);
            (
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.tier == "{tier}" && context.input.amount < {forb_amt} }}
                    when temporal {{
                        exists (n: Long). (
                            (count for (t: Timepoint). where (
                                formerly within {win_mins}m (Fuzz::Action::"Transfer"::request{{}} && tp(t))
                            )) == n && n >= {hi_n}
                        )
                    }};
                    "#
                ),
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.tier == "{tier}" && context.input.amount < {forb_amt} }}
                    when temporal {{
                        exists (n: Long). (
                            (count for (t: Timepoint). where (
                                formerly within {win_mins}m (Fuzz::Action::"Transfer"::request{{}} && tp(t))
                            )) == n && n >= {lo_n}
                        )
                    }};
                    "#
                ),
                // 过滤子集 Approve(input.limit == lim) 计数 >= 1 且长窗超集 !(formerly Approve)（不同 body_key 绕开 Tier-1），
                // 强制由 Tier-2 FlatMultiplicity 无界证毕
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.tier == "{tier}" && context.input.amount < {forb_amt} }}
                    when temporal {{
                        (exists (n1: Long). (
                            (count for (t: Timepoint). where (
                                formerly within {win_mins}m (Fuzz::Action::"Approve"::notice{{ input.limit: {lim} }} && tp(t))
                            )) == n1 && n1 >= 1
                        ))
                        && !(formerly within {win_long}m Fuzz::Action::"Approve"::notice{{}})
                    }};
                    "#
                ),
            )
        };
        let bt = compile_core(&t_src, true, false, &def_cfg);
        let bl = compile_core(&l_src, true, false, &def_cfg);
        let bu = compile_core(&u_src, true, false, &def_cfg);
        rep.record_random_bundle(&bt);
        rep.record_random_bundle(&bl);
        rep.record_random_bundle(&bu);
        let cert = classify_bundle(&bt, &def_cfg).expect("F2 rand classify");
        assert!(matches!(
            cert.fragment,
            Some(DecidableFragment::FlatMultiplicity)
        ));
        let cert_u = classify_bundle(&bu, &def_cfg).expect("F2 rand unsat classify");
        assert!(matches!(
            cert_u.fragment,
            Some(DecidableFragment::FlatMultiplicity)
        ));
        let (r_imp, o_u) = tokio::join!(
            check_implies(&bt, &bl, DeploymentSchedule::ColdStart, &def_cfg),
            check_always_denies(&bu, &def_cfg),
        );
        let r_imp = r_imp.expect("F2 rand implies");
        let o_u = o_u.expect("F2 rand FlatMultiplicity unsat");
        rep.record_executed_comparison(&r_imp);
        rep.solver_invocations += 1;
        rep.record_executed_outcome(&o_u);
        assert_comparison_contract(&r_imp, "F2 rand implies");
        assert!(r_imp.passed, "F2 随机 count/sum 紧缩须无界成立: {r_imp}");
        assert!(
            matches!(
                &o_u,
                CheckOutcome::Proved { scope }
                    if scope.tier_used == TierLevel::Tier2ExactDecidable
                        && scope.is_unbounded_global_proof()
                        && matches!(
                            scope.bound_certificate,
                            Some(
                                BoundCertificate::IntegerCone { .. }
                                    | BoundCertificate::ConvexBox { .. }
                                    | BoundCertificate::ExistsCountFinite { .. }
                            )
                        )
            ),
            "F2 随机单叶 count/sum 矛盾须由 FlatMultiplicity 实际执行无界证毕: {o_u:?}"
        );
        if ridx == 0 {
            rand_f2_sa_pack = Some(
                SummaryCoveragePack::build(
                    &mut rep,
                    bt.clone(),
                    &sa_bud,
                    None,
                    &def_cfg,
                    true,
                    "F2 rand SA",
                )
                .await,
            );
        }
        rand_f2_pairs.push((bt, bl));
        rand_f2_unsat.push(bu);
    }

    let clock_list: &[ClockDiscipline] = if opts.full_matrix {
        &[
            ClockDiscipline::Nondecreasing,
            ClockDiscipline::StrictTicks,
            ClockDiscipline::Arrival,
        ]
    } else {
        &[ClockDiscipline::Nondecreasing, ClockDiscipline::StrictTicks]
    };
    let per_clock = opts.traces / clock_list.len();
    let rem = opts.traces % clock_list.len();
    let clocks: Vec<(ClockDiscipline, usize)> = clock_list
        .iter()
        .enumerate()
        .map(|(i, &c)| (c, per_clock + usize::from(i < rem)))
        .collect();
    for (ci, (clock, n_traces)) in clocks.into_iter().enumerate() {
        let g_cfg = AnalysisConfig {
            clock,
            engine_mode: EngineMode::Global,
            ..fuzz_config()
        };
        let p_cfg = AnalysisConfig {
            clock,
            engine_mode: EngineMode::Partitioned,
            ..fuzz_config()
        };
        let (c4g, c2g) = (
            compile_core(cnt4, true, false, &g_cfg),
            compile_core(cnt2, true, false, &g_cfg),
        );
        let c4p = compile_core(cnt4, true, false, &p_cfg);
        let (s5g, s10g, sg10) = (
            compile_core(sum_le500, true, false, &g_cfg),
            compile_core(sum_le1000, true, false, &g_cfg),
            compile_core(sum_ge1000, true, false, &g_cfg),
        );
        let (s5p, s10p) = (
            compile_core(sum_le500, true, false, &p_cfg),
            compile_core(sum_le1000, true, false, &p_cfg),
        );
        if ci == 0 {
            for b in [&c4g, &c2g, &s5g, &s10g, &sg10] {
                rep.record_template_bundle(b);
            }
        }
        if opts.run_template_smt {
            assert_eq!(
                classify_bundle(&s5g, &g_cfg).unwrap().tier,
                TierLevel::Tier2ExactDecidable
            );

            let (rc_ok, rc_rev, rc_eq, rs_ok, rs_ok_p, rs_rev, rs_disj) = tokio::join!(
                check_implies(&c4g, &c2g, DeploymentSchedule::ColdStart, &g_cfg),
                check_implies(&c2g, &c4g, DeploymentSchedule::ColdStart, &g_cfg),
                check_equivalent(&c4g, &c4p, DeploymentSchedule::ColdStart, &g_cfg),
                check_implies(&s5g, &s10g, DeploymentSchedule::ColdStart, &g_cfg),
                check_implies(&s5p, &s10p, DeploymentSchedule::ColdStart, &p_cfg),
                check_implies(&s10g, &s5g, DeploymentSchedule::ColdStart, &g_cfg),
                check_disjoint(&s5g, &sg10, DeploymentSchedule::ColdStart, &g_cfg),
            );
            let (rc_ok, rc_rev, rc_eq, rs_ok, rs_ok_p, rs_rev, rs_disj) = (
                rc_ok.unwrap(),
                rc_rev.unwrap(),
                rc_eq.unwrap(),
                rs_ok.unwrap(),
                rs_ok_p.unwrap(),
                rs_rev.unwrap(),
                rs_disj.unwrap(),
            );
            for r in [&rc_ok, &rc_rev, &rc_eq, &rs_ok, &rs_ok_p, &rs_rev, &rs_disj] {
                rep.record_executed_comparison(r);
            }
            assert!(
                rc_ok.passed && rc_eq.passed,
                "F2 clock={clock:?} rc_ok={rc_ok}\nrc_eq={rc_eq}"
            );
            assert!(rs_ok.passed && rs_ok_p.passed && rs_disj.passed);
            if ci == 0 {
                check_cross_tier_implies(
                    &mut rep,
                    &s5g,
                    &s10g,
                    DeploymentSchedule::ColdStart,
                    &rs_ok,
                    &g_cfg,
                )
                .await;
            }
            for e in &rc_rev.env_outcomes {
                if let CheckOutcome::Counterexample { witness } = &e.outcome {
                    check_witness_recorded(
                        &mut rep,
                        witness,
                        &[(c2g.lowered(), false), (c4g.lowered(), false)],
                        &g_cfg,
                    );
                }
            }
            for e in &rs_rev.env_outcomes {
                if let CheckOutcome::Counterexample { witness } = &e.outcome {
                    check_witness_recorded(
                        &mut rep,
                        witness,
                        &[(s10g.lowered(), false), (s5g.lowered(), false)],
                        &g_cfg,
                    );
                }
            }
        }
        for t in 0..n_traces {
            let evs = gen_core_trace(
                &mut rng,
                TraceGenOpts {
                    min_len: 3,
                    max_len: 12,
                    clock,
                    mirror: MirrorMode::Strict,
                    extreme_amounts: false,
                    end_action: "Transfer",
                    step_span: 900,
                    include_scan: false,
                },
            );
            rep.traces += 1;
            rep.submitted_events += evs.len();
            let a_c4g = submit_all_steps(&mut rep, c4g.lowered(), &evs, false, &g_cfg);
            let a_c4p = submit_all_steps(&mut rep, c4p.lowered(), &evs, true, &p_cfg);
            let a_c2g = submit_all_steps(&mut rep, c2g.lowered(), &evs, false, &g_cfg);
            let a_s5g = submit_all_steps(&mut rep, s5g.lowered(), &evs, false, &g_cfg);
            let a_s5p = submit_all_steps(&mut rep, s5p.lowered(), &evs, true, &p_cfg);
            let a_s10 = submit_all_steps(&mut rep, s10g.lowered(), &evs, false, &g_cfg);
            let a_sg10 = submit_all_steps(&mut rep, sg10.lowered(), &evs, false, &g_cfg);
            for i in 0..evs.len() {
                if let (Some((d4g, _)), Some((d4p, _)), Some((d2, _))) =
                    (&a_c4g[i], &a_c4p[i], &a_c2g[i])
                    && (d4g != d4p || (*d4g == DecisionKind::Allow && *d2 != DecisionKind::Allow))
                {
                    rep.soundness_mismatches += 1;
                }
                if let (Some((d5g, _)), Some((d5p, _)), Some((d10, _)), Some((dg, _))) =
                    (&a_s5g[i], &a_s5p[i], &a_s10[i], &a_sg10[i])
                    && (d5g != d5p
                        || (*d5g == DecisionKind::Allow && *d10 != DecisionKind::Allow)
                        || (*d5g == DecisionKind::Allow && *dg == DecisionKind::Allow))
                {
                    rep.soundness_mismatches += 1;
                }
            }
            if ci == 0 {
                if let Some(ref spack) = sum_sa_pack {
                    spack.verify_trace(&mut rep, &evs, false, &def_cfg);
                }
                if !rand_f2_pairs.is_empty() {
                    let (bt, bl) = &rand_f2_pairs[t % rand_f2_pairs.len()];
                    let rt = submit_all_steps(&mut rep, bt.lowered(), &evs, false, &def_cfg);
                    let rl = submit_all_steps(&mut rep, bl.lowered(), &evs, false, &def_cfg);
                    for i in 0..evs.len() {
                        if let (Some((dt, _)), Some((dl, _))) = (&rt[i], &rl[i])
                            && *dt == DecisionKind::Allow
                            && *dl != DecisionKind::Allow
                        {
                            rep.soundness_mismatches += 1;
                        }
                    }
                }
                if !rand_f2_unsat.is_empty() {
                    let bu = &rand_f2_unsat[t % rand_f2_unsat.len()];
                    for r in submit_all_steps(&mut rep, bu.lowered(), &evs, false, &def_cfg)
                        .into_iter()
                        .flatten()
                    {
                        if r.0 != DecisionKind::Deny {
                            rep.soundness_mismatches += 1;
                        }
                    }
                }
                if let Some(ref rpack) = rand_f2_sa_pack {
                    rpack.verify_trace(&mut rep, &evs, false, &def_cfg);
                }
            }
            let cur = evs.last().unwrap();
            let iso: Vec<Event> = evs
                .iter()
                .filter(|ev| {
                    logged_field_val(ev, &["callerPrincipal"])
                        == logged_field_val(cur, &["callerPrincipal"])
                        && logged_field_val(ev, &["sessionId"])
                            == logged_field_val(cur, &["sessionId"])
                })
                .cloned()
                .collect();
            let full_d = replay_side(fixed.lowered(), &evs, false, &def_cfg).map(|r| r.decision);
            let iso_d = replay_side(fixed.lowered(), &iso, false, &def_cfg).map(|r| r.decision);
            if full_d != iso_d {
                rep.soundness_mismatches += 1;
            }
        }
    }
    rep.finalize_metrics();
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

async fn run_f3_mem0_previous_since_binder(opts: FamilyRunOpts) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F3".into(),
        name: "SmallTraceMem0 浅层 previous/since + exists 值绑定 + 有界 K 门禁 + 红线精度".into(),
        ..FamilyReport::default()
    };
    let reopen_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (u: String). exists (lim: Long). (
                formerly within 1h Fuzz::Action::"Login"::notice{ input.user: u }
                && formerly within 1h Fuzz::Action::"Approve"::notice{ input.user: u, input.limit: lim }
                && formerly within 1h Fuzz::Action::"Revoke"::notice{ input.user: u }
                && context.input.user == u && context.input.amount <= lim
                && (!Fuzz::Action::"Revoke"::notice{ input.user: u }
                    since within 1h Fuzz::Action::"Approve"::notice{ input.user: u, input.limit: lim })
            )
        };
    "#;
    let guarded_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (u: String). exists (lim: Long). (
                formerly within 1h Fuzz::Action::"Approve"::notice{ input.user: u, input.limit: lim }
                && context.input.user == u && context.input.amount <= lim
                && (!Fuzz::Action::"Revoke"::notice{ input.user: u }
                    since within 1h Fuzz::Action::"Approve"::notice{ input.user: u, input.limit: lim })
            )
        };
    "#;
    let plain_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            formerly within 1h Fuzz::Action::"Approve"::notice{ input.user: context.input.user }
        };
    "#;
    let prev_app = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { previous within 30s Fuzz::Action::"Approve"::notice{} };
    "#;
    let form_app = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal { formerly within 1m Fuzz::Action::"Approve"::notice{} };
    "#;
    let prev_tx = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            previous within 30s Fuzz::Action::"Transfer"::request{ input.amount: context.input.amount }
        };
    "#;
    let k2 = AnalysisConfig {
        max_history_k: 2,
        ..fuzz_config()
    };
    let k3 = AnalysisConfig {
        max_history_k: 3,
        ..fuzz_config()
    };
    let k4 = AnalysisConfig {
        max_history_k: 4,
        ..fuzz_config()
    };
    let k4_part = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        ..k4.clone()
    };
    let arr_k3 = AnalysisConfig {
        clock: ClockDiscipline::Arrival,
        max_history_k: 3,
        ..fuzz_config()
    };
    let arr_k3_part = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        ..arr_k3.clone()
    };

    let b_re2 = compile_core(reopen_src, true, false, &k2);
    let b_re4 = compile_core(reopen_src, true, false, &k4);
    let b_grd = compile_core(guarded_src, true, false, &k4);
    let b_pln = compile_core(plain_src, true, false, &k4);
    let b_pa = compile_core(prev_app, true, false, &k4);
    let b_fa = compile_core(form_app, true, false, &k4);
    let b_ptg = compile_core(prev_tx, true, false, &k4);
    let b_ptp = compile_core(prev_tx, true, false, &k4_part);
    let b_atg = compile_core(prev_tx, true, false, &arr_k3);
    let b_atp = compile_core(prev_tx, true, false, &arr_k3_part);
    for b in [&b_re2, &b_grd, &b_pln, &b_pa, &b_fa, &b_ptg] {
        rep.record_template_bundle(b);
    }

    if opts.run_template_smt {
        let (r_k2, r_k4, r_gp, r_pg, r_pf, r_fp, r_eq_nd, r_eq_arr) = tokio::join!(
            check_always_denies(&b_re2, &k2),
            check_always_denies(&b_re4, &k4),
            check_implies(&b_grd, &b_pln, DeploymentSchedule::ColdStart, &k4),
            check_implies(&b_pln, &b_grd, DeploymentSchedule::ColdStart, &k4),
            check_implies(&b_pa, &b_fa, DeploymentSchedule::ColdStart, &k4),
            check_implies(&b_fa, &b_pa, DeploymentSchedule::ColdStart, &k4),
            check_equivalent(&b_ptg, &b_ptp, DeploymentSchedule::ColdStart, &k4),
            check_equivalent(&b_atg, &b_atp, DeploymentSchedule::ColdStart, &arr_k3),
        );
        let (r_k2, r_k4, r_gp, r_pg, r_pf, r_fp, r_eq_nd, r_eq_arr) = (
            r_k2.unwrap(),
            r_k4.unwrap(),
            r_gp.unwrap(),
            r_pg.unwrap(),
            r_pf.unwrap(),
            r_fp.unwrap(),
            r_eq_nd.unwrap(),
            r_eq_arr.unwrap(),
        );
        rep.solver_invocations += 2;
        rep.record_executed_outcome(&r_k2);
        rep.record_executed_outcome(&r_k4);
        for r in [&r_gp, &r_pg, &r_pf, &r_fp, &r_eq_nd, &r_eq_arr] {
            rep.record_executed_comparison(r);
        }
        if let CheckOutcome::Proved { ref scope } = r_k2 {
            assert_eq!(scope.tier_used, TierLevel::Tier3BoundedK(2));
            assert!(!scope.is_unbounded_global_proof());
        }
        match r_k4 {
            CheckOutcome::Counterexample { witness } => {
                assert!(witness.events.len() >= 4, "重开 since 至少需 4 事件");
                check_witness_recorded(&mut rep, &witness, &[(b_re4.lowered(), false)], &k4);
            }
            other => panic!("F3 reopen k=4 应产反例: {other:?}"),
        }
        assert_comparison_contract(&r_gp, "F3 guarded => plain");
        assert_comparison_contract(&r_pf, "F3 previous => formerly");
        assert_comparison_contract(&r_eq_nd, "F3 prev_tx global == part");
        assert!(
            r_gp.all_proved_allowing_bounded()
                && r_pf.all_proved_allowing_bounded()
                && r_eq_nd.all_proved_allowing_bounded(),
            "F3 蕴含/等价须全部在声明或有界范围内成立"
        );
        assert!(
            r_pf.passed,
            "F3 previous within 30s => formerly within 1m 须无界成立"
        );

        check_cross_tier_always_denies(&mut rep, &b_re2, &r_k2, &k4).await;

        for e in &r_pg.env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                check_witness_recorded(
                    &mut rep,
                    witness,
                    &[(b_pln.lowered(), false), (b_grd.lowered(), false)],
                    &k4,
                );
            }
        }
        for e in &r_fp.env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                check_witness_recorded(
                    &mut rep,
                    witness,
                    &[(b_fa.lowered(), false), (b_pa.lowered(), false)],
                    &k4,
                );
            }
        }
        assert!(
            !r_eq_arr.passed,
            "Arrival 乱序下 previous 双引擎必须检出分歧"
        );
        for e in &r_eq_arr.env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                check_witness_recorded(
                    &mut rep,
                    witness,
                    &[(b_atg.lowered(), false), (b_atp.lowered(), true)],
                    &arr_k3,
                );
            }
        }
    }

    // 分层随机策略生成器：SmallTraceMem0（含可导出 Cedar ceiling 子集与不可被 Tier-1 短路的真 Mem0 证明）+ Tier3BoundedK 随机策略
    let mut rng = Rng(opts.seed);
    let sa_bud = AccessSummaryBudget {
        max_dims: 5,
        max_queries: 64,
        ..AccessSummaryBudget::default()
    };
    let mut rand_mem0_pairs: Vec<(CompiledDogwoodBundle, CompiledDogwoodBundle)> = Vec::new();
    let mut rand_mem0_unsat: Vec<CompiledDogwoodBundle> = Vec::new();
    let mut mem0_sa_pack: Option<SummaryCoveragePack> = None;
    for ridx in 0..opts.random_policies {
        let tier = *rng.pick(&["gold", "silver"]);
        let vip = *rng.pick(&["vip", "alice"]);
        let amt_cap = 500 + (rng.below(4) as i64) * 250;
        let forb_cap = 250 + (rng.below(3) as i64) * 250;
        let w_t = 15 + rng.below(5) * 15;
        let w_l = w_t + 30 + rng.below(4) * 30;
        let (m_tight_src, m_loose_src) = match ridx % 3 {
            0 => (
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.tier == "{tier}" && context.input.amount < {amt_cap} }}
                    when temporal {{ previous within {w_t}s Fuzz::Action::"Approve"::notice{{}} }};
                    forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.amount >= {forb_cap} && principal != Fuzz::Agent::"{vip}" }};
                    "#
                ),
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.tier == "{tier}" && context.input.amount < {amt_cap} }}
                    when temporal {{ formerly within {w_l}s Fuzz::Action::"Approve"::notice{{}} }};
                    "#
                ),
            ),
            1 => (
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.tier == "{tier}" && context.input.amount < {amt_cap} }}
                    when temporal {{
                        !(Fuzz::Action::"Revoke"::notice{{}})
                        since within {w_t}s
                        Fuzz::Action::"Approve"::notice{{}}
                    }};
                    forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.amount >= {forb_cap} && principal != Fuzz::Agent::"{vip}" }};
                    "#
                ),
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.tier == "{tier}" && context.input.amount < {amt_cap} }}
                    when temporal {{ formerly within {w_l}s Fuzz::Action::"Approve"::notice{{}} }};
                    "#
                ),
            ),
            _ => (
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.amount < {amt_cap} }}
                    when temporal {{
                        previous within {w_t}s Fuzz::Action::"Approve"::notice{{}}
                        && formerly within {w_l}s Fuzz::Action::"Login"::notice{{}}
                    }};
                    "#
                ),
                format!(
                    r#"
                    permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                    when {{ context.input.amount < {amt_cap} }}
                    when temporal {{ formerly within {w_l}s Fuzz::Action::"Approve"::notice{{}} }};
                    "#
                ),
            ),
        };
        let bm_t = compile_core(&m_tight_src, true, false, &k4);
        let bm_l = compile_core(&m_loose_src, true, false, &k4);
        rep.record_random_bundle(&bm_t);
        rep.record_random_bundle(&bm_l);
        let cert = classify_bundle(&bm_t, &k4).expect("F3 rand SmallTraceMem0 classify");
        assert!(
            matches!(
                cert.fragment,
                Some(DecidableFragment::SmallTraceMem0 { .. })
            ),
            "F3 随机策略必须命中 SmallTraceMem0，实际: {cert:?}"
        );
        let r_imp = check_implies(&bm_t, &bm_l, DeploymentSchedule::ColdStart, &k4)
            .await
            .expect("F3 rand SmallTraceMem0 implies");
        rep.record_executed_comparison(&r_imp);
        assert_comparison_contract(&r_imp, "F3 rand SmallTraceMem0 implies");
        assert!(
            r_imp.passed,
            "F3 随机 SmallTraceMem0 紧缩须无界成立: {r_imp}"
        );

        // 专项不可由 Tier-1 短路的 SmallTraceMem0 互斥前驱策略：紧邻前一条事件不可同时为 Approve 与 Login。
        let mem0_u_src = format!(
            r#"
            permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.tier == "{tier}" && context.input.amount < {amt_cap} }}
            when temporal {{ previous within {w_t}s Fuzz::Action::"Approve"::notice{{}} }}
            when temporal {{ previous within {w_l}s Fuzz::Action::"Login"::notice{{}} }};
            "#
        );
        let bm_u = compile_core(&mem0_u_src, true, false, &k4);
        rep.record_random_bundle(&bm_u);
        let o_mu = check_always_denies(&bm_u, &k4)
            .await
            .expect("F3 rand SmallTraceMem0 unsat");
        rep.solver_invocations += 1;
        match &o_mu {
            CheckOutcome::Proved { scope } => {
                assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
                assert!(
                    matches!(
                        scope.bound_certificate,
                        Some(BoundCertificate::SmallTraceMem0 { .. })
                    ),
                    "F3 互斥前驱策略必须真实经由 SmallTraceMem0 证毕，实际: {scope:?}"
                );
                assert!(scope.is_unbounded_global_proof());
                rep.record_proof_scope(scope);
            }
            other => panic!("F3 SmallTraceMem0 互斥前驱策略须无界 Proved: {other:?}"),
        }
        rand_mem0_unsat.push(bm_u);

        if ridx == 0 {
            mem0_sa_pack = Some(
                SummaryCoveragePack::build(
                    &mut rep,
                    bm_t.clone(),
                    &sa_bud,
                    None,
                    &k4,
                    true,
                    "F3 SmallTraceMem0 SA",
                )
                .await,
            );
        }
        rand_mem0_pairs.push((bm_t, bm_l));

        // 同步生成随机 Tier3BoundedK 跨事件绑定策略（记录紧缩与宽松双侧 AST），确保 Tier3BoundedK 真实执行命中
        let t3_w = 60 + rng.below(5) * 60;
        let t3_tight_src = format!(
            r#"
            permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.tier == "{tier}" && context.input.amount < {amt_cap} }}
            when temporal {{
                exists (u: String). (
                    formerly within {t3_w}s Fuzz::Action::"Approve"::notice{{ input.user: u }}
                    && context.input.user == u
                    && (!Fuzz::Action::"Revoke"::notice{{ input.user: u }}
                        since within {t3_w}s Fuzz::Action::"Approve"::notice{{ input.user: u }})
                )
            }};
            "#
        );
        let t3_loose_src = format!(
            r#"
            permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
            when {{ context.input.tier == "{tier}" && context.input.amount < {amt_cap} }}
            when temporal {{
                formerly within {t3_w}s Fuzz::Action::"Approve"::notice{{ input.user: context.input.user }}
            }};
            "#
        );
        let bt3_t = compile_core(&t3_tight_src, true, false, &k3);
        let bt3_l = compile_core(&t3_loose_src, true, false, &k3);
        rep.record_random_bundle(&bt3_t);
        rep.record_random_bundle(&bt3_l);
        let cert_t3 = classify_bundle(&bt3_t, &k3).expect("F3 rand Tier3 classify");
        assert_eq!(cert_t3.tier, TierLevel::Tier3BoundedK(3));
        let r_t3 = check_implies(&bt3_t, &bt3_l, DeploymentSchedule::ColdStart, &k3)
            .await
            .expect("F3 rand Tier3 implies");
        rep.record_executed_comparison(&r_t3);
        assert_comparison_contract(&r_t3, "F3 rand Tier3 implies");
        assert!(r_t3.all_proved_allowing_bounded());
    }

    for t in 0..opts.traces {
        let (min_len, max_len) = if t * 3 < opts.traces {
            (3, 3)
        } else if t * 3 < opts.traces * 2 {
            (4, 6)
        } else {
            (7, 12)
        };
        let mut evs = gen_core_trace(
            &mut rng,
            TraceGenOpts {
                min_len,
                max_len,
                clock: ClockDiscipline::Nondecreasing,
                mirror: MirrorMode::Strict,
                extreme_amounts: false,
                end_action: "Transfer",
                step_span: 25,
                include_scan: false,
            },
        );
        // 混入 25% 满足 previous/since 窗口的定向合法迹，确保 F3 红线同时核验 Allow 健全性与 Deny 精度
        if t % 4 == 0 && evs.len() >= 2 {
            let last_ts = evs[evs.len() - 2].timestamp() + 5;
            let p = *rng.pick(&["vip", "alice"]);
            let tier = *rng.pick(&["gold", "silver"]);
            let r = "acct-a";
            let s = "s0";
            let app_in = Value::Object(BTreeMap::from([
                ("user".into(), Value::String(p.into())),
                ("limit".into(), Value::Int(1000)),
            ]));
            let tx_in = Value::Object(BTreeMap::from([
                ("user".into(), Value::String(p.into())),
                ("amount".into(), Value::Int(100)),
                ("tier".into(), Value::String(tier.into())),
            ]));
            let n = evs.len();
            evs[n - 2] = make_core_event(
                last_ts,
                "Approve",
                "notice",
                p,
                p,
                r,
                s,
                app_in,
                None,
                false,
                9000 + t,
            );
            evs[n - 1] = make_core_event(
                last_ts + 5,
                "Transfer",
                "request",
                p,
                p,
                r,
                s,
                tx_in,
                None,
                false,
                9001 + t,
            );
        }
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let sre = submit_all_steps(&mut rep, b_re2.lowered(), &evs, false, &k2);
        let sgr = submit_all_steps(&mut rep, b_grd.lowered(), &evs, false, &k4);
        let spl = submit_all_steps(&mut rep, b_pln.lowered(), &evs, false, &k4);
        let spa = submit_all_steps(&mut rep, b_pa.lowered(), &evs, false, &k4);
        let sfa = submit_all_steps(&mut rep, b_fa.lowered(), &evs, false, &k4);
        let stg = submit_all_steps(&mut rep, b_ptg.lowered(), &evs, false, &k4);
        let stp = submit_all_steps(&mut rep, b_ptp.lowered(), &evs, true, &k4_part);
        for i in 0..evs.len() {
            if i <= 2 && matches!(sre[i], Some((DecisionKind::Allow, _))) {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dg, _)), Some((dp, _))) = (&sgr[i], &spl[i])
                && *dg == DecisionKind::Allow
                && *dp != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dpa, _)), Some((dfa, _))) = (&spa[i], &sfa[i])
                && *dpa == DecisionKind::Allow
                && *dfa != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dg, _)), Some((dp, _))) = (&stg[i], &stp[i])
                && dg != dp
            {
                rep.soundness_mismatches += 1;
            }
        }
        if !rand_mem0_pairs.is_empty() {
            let (bt, bl) = &rand_mem0_pairs[t % rand_mem0_pairs.len()];
            let rt = submit_all_steps(&mut rep, bt.lowered(), &evs, false, &k4);
            let rl = submit_all_steps(&mut rep, bl.lowered(), &evs, false, &k4);
            for i in 0..evs.len() {
                if let (Some((dt, _)), Some((dl, _))) = (&rt[i], &rl[i])
                    && *dt == DecisionKind::Allow
                    && *dl != DecisionKind::Allow
                {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        if !rand_mem0_unsat.is_empty() {
            let bu = &rand_mem0_unsat[t % rand_mem0_unsat.len()];
            for r in submit_all_steps(&mut rep, bu.lowered(), &evs, false, &k4)
                .into_iter()
                .flatten()
            {
                if r.0 != DecisionKind::Deny {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        if let Some(ref mpack) = mem0_sa_pack {
            mpack.verify_trace(&mut rep, &evs, false, &k4);
        }
    }
    assert!(
        rep.fragment_hits
            .get("SmallTraceMem0")
            .copied()
            .unwrap_or(0)
            > 0,
        "F3 SmallTraceMem0 触发计数必须 > 0"
    );
    rep.finalize_metrics();
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

const PERIM_SCHEMA: &str = r#"
namespace Perim {
    entity Agent = { org: String };
    entity Resource = { owner: String };
    action "Read" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: {
            sessionId: String,
            vpc: String,
            sourceIp: ipaddr,
            input: { doc: String },
        },
    };
    action "ExternalRead" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: {
            sessionId: String,
            vpc: String,
            sourceIp: ipaddr,
            input: { url: String },
        },
    };
    action "Cleanse" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: {
            sessionId: String,
            vpc: String,
            sourceIp: ipaddr,
            input: { doc: String },
        },
    };
    action "Exfil" appliesTo {
        principal: [Agent],
        resource: [Resource],
        context: {
            sessionId: String,
            vpc: String,
            sourceIp: ipaddr,
            input: { doc: String, amount: Long },
            output?: { ok: Bool },
        },
    };
}
"#;

fn compile_perim(
    src: &str,
    pinned_session: bool,
    with_rhai: bool,
    cfg: &AnalysisConfig,
) -> CompiledDogwoodBundle {
    let ev_src = if pinned_session {
        CORE_EVENTS_PINNED
    } else {
        CORE_EVENTS_UNPINNED_SESSION
    };
    compile_inline(
        PERIM_SCHEMA,
        ev_src,
        src,
        with_rhai.then_some(RHAI_PROVIDERS_JSON),
        cfg,
    )
}

fn hardened_perimeter_cfg() -> PerimeterConfig {
    PerimeterConfig {
        identity: IdentityPerimeter {
            trusted_orgs: vec!["acme".into()],
            trusted_org_attr: Some("org".into()),
            delegation_actions: Vec::new(),
            ..Default::default()
        },
        resource: ResourcePerimeter {
            trusted_owners: vec!["acme".into()],
            readonly_public_exemptions: vec![(
                r#"Perim::Action::"Read""#.into(),
                r#"Perim::Resource::"pub""#.into(),
            )],
            ..Default::default()
        },
        network: NetworkPerimeter {
            expected_vpcs: vec!["vpc-prod".into()],
            expected_cidrs: vec!["10.0.0.0/8".into()],
            source_ip_attr: Some("sourceIp".into()),
            vpc_attr: Some("vpc".into()),
            trusted_providers: Vec::new(),
            block_all_providers: true,
            ..Default::default()
        },
        flow: FlowPerimeter {
            untrusted_sources: vec![r#"Perim::Action::"ExternalRead"::notice"#.into()],
            sensitive_sinks: vec![r#"Perim::Action::"Exfil""#.into()],
            trusted_approvals: vec![r#"Perim::Action::"Cleanse"::notice"#.into()],
            critical_params: BTreeMap::from([(
                r#"Perim::Action::"Exfil""#.into(),
                vec!["context.input.doc".into()],
            )]),
            approval_lifetime_secs: Some(600),
            ..Default::default()
        },
        expected_isolation_keys: vec![vec!["callerPrincipal".into()], vec!["sessionId".into()]],
        quota_rules: vec![QuotaRuleConfig {
            request_action: r#"Perim::Action::"Exfil""#.into(),
            completion_action: r#"Perim::Action::"Exfil"::response"#.into(),
            intended_limit: 2,
            window_secs: 3600,
            weight_field: None,
        }],
        static_exemptions: Vec::new(),
        registry: None,
    }
}

async fn run_f4_decision_mode_decimal_rhai_and_perimeter(opts: FamilyRunOpts) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F4".into(),
        name: "HostStrict/CedarRaw 溢出 + Decimal Rhai CEGAR + 四维周界/6 类缺陷 + 空实体红线精度"
            .into(),
        ..FamilyReport::default()
    };
    let old_perm_ovf = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount + 9223372036854775807 > 0 };
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
    "#;
    let opt_forbid_ovf = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
        forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input has bonus && context.input.bonus * 2 == 9999999 };
    "#;
    let new_safe = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account);
    "#;
    let rhai_euf_contra = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
        when guardrails {
            Risk::Score(context.input.payload).at(decimal("0.90")) == true
            && Risk::Score(context.input.payload).at(decimal("0.90")) == false
        };
    "#;
    let rhai_tight = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
        when { context.input.payload == "SECRET token" }
        when temporal { formerly within 5m Fuzz::Action::"Approve"::notice{} }
        when guardrails { Risk::Score(context.input.payload).at(decimal("0.90")) == true };
    "#;
    let rhai_loose = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
        when { context.input.payload like "*SECRET*" }
        when temporal { formerly within 15m Fuzz::Action::"Approve"::notice{} }
        when guardrails { Risk::Score(context.input.payload).at(decimal("0.90")) == true };
    "#;
    let rhai_blocked = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
        when { context.input.payload == "benign note" }
        when guardrails { Risk::Score(context.input.payload).at(decimal("0.90")) == true };
    "#;
    let strict = fuzz_config();
    let raw = AnalysisConfig {
        decision_mode: DecisionMode::CedarRaw,
        ..fuzz_config()
    };
    let (bo_s, bf_s, bn_s) = (
        compile_core(old_perm_ovf, true, false, &strict),
        compile_core(opt_forbid_ovf, true, false, &strict),
        compile_core(new_safe, true, false, &strict),
    );
    let (bo_r, bf_r, bn_r) = (
        compile_core(old_perm_ovf, true, false, &raw),
        compile_core(opt_forbid_ovf, true, false, &raw),
        compile_core(new_safe, true, false, &raw),
    );
    let (bc, bt, bl, bblk) = (
        compile_core(rhai_euf_contra, true, true, &strict),
        compile_core(rhai_tight, true, true, &strict),
        compile_core(rhai_loose, true, true, &strict),
        compile_core(rhai_blocked, true, true, &strict),
    );
    for b in [&bo_s, &bf_s, &bn_s, &bc, &bt, &bl, &bblk] {
        rep.record_template_bundle(b);
    }

    if opts.run_template_smt {
        let (e_old, e_new, imp_s, imp_r, f_imp_s, f_imp_r, p_contra, p_imp, p_sat, p_blk) = tokio::join!(
            check_never_errors(&bo_s, &strict),
            check_never_errors(&bn_s, &strict),
            check_implies(&bn_s, &bo_s, DeploymentSchedule::ColdStart, &strict),
            check_implies(&bn_r, &bo_r, DeploymentSchedule::ColdStart, &raw),
            check_implies(&bn_s, &bf_s, DeploymentSchedule::ColdStart, &strict),
            check_implies(&bn_r, &bf_r, DeploymentSchedule::ColdStart, &raw),
            check_always_denies(&bc, &strict),
            check_implies(&bt, &bl, DeploymentSchedule::ColdStart, &strict),
            check_always_denies(&bl, &strict),
            check_always_denies(&bblk, &strict),
        );
        let (e_old, e_new, imp_s, imp_r, f_imp_s, f_imp_r, p_contra, p_imp, p_sat, p_blk) = (
            e_old.unwrap(),
            e_new.unwrap(),
            imp_s.unwrap(),
            imp_r.unwrap(),
            f_imp_s.unwrap(),
            f_imp_r.unwrap(),
            p_contra.unwrap(),
            p_imp.unwrap(),
            p_sat.unwrap(),
            p_blk.unwrap(),
        );
        rep.solver_invocations += 5;
        for o in [&e_old, &e_new, &p_contra, &p_sat, &p_blk] {
            rep.record_executed_outcome(o);
        }
        for r in [&imp_s, &imp_r, &f_imp_s, &f_imp_r, &p_imp] {
            rep.record_executed_comparison(r);
        }

        if let CheckOutcome::Counterexample { witness } = e_old {
            assert!(!witness.verdicts[0].errors.is_empty());
            check_witness_recorded(&mut rep, &witness, &[(bo_s.lowered(), false)], &strict);
        } else {
            panic!("F4 old_perm_ovf 应产出溢出反例");
        }
        assert!(matches!(e_new, CheckOutcome::Proved { .. }));
        assert!(!imp_s.passed);
        for e in &imp_s.env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                check_witness_recorded(
                    &mut rep,
                    witness,
                    &[(bn_s.lowered(), false), (bo_s.lowered(), false)],
                    &strict,
                );
            }
        }
        assert!(imp_r.passed);
        assert!(!f_imp_s.passed);
        for e in &f_imp_s.env_outcomes {
            if let CheckOutcome::Counterexample { witness } = &e.outcome {
                check_witness_recorded(
                    &mut rep,
                    witness,
                    &[(bn_s.lowered(), false), (bf_s.lowered(), false)],
                    &strict,
                );
            }
        }
        assert!(f_imp_r.passed);

        assert!(matches!(
            p_contra,
            CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::UninterpretedCongruence
        ));
        assert!(p_imp.passed);
        match p_sat {
            CheckOutcome::Counterexample { witness } => {
                check_witness_recorded(&mut rep, &witness, &[(bl.lowered(), false)], &strict);
            }
            other => panic!("F4 rhai_loose 应产出 VerifiedReplay: {other:?}"),
        }
        match p_blk {
            CheckOutcome::Proved { scope }
                if matches!(
                    scope.provider_tier,
                    ProviderModelTier::PointRefined | ProviderModelTier::ExactKnown
                ) => {}
            CheckOutcome::Unknown { .. } => {}
            other => panic!("F4 rhai_blocked 不可产出伪反例: {other:?}"),
        }
    }

    // 负极性 `has` 守卫红线导出对拍（完整实体存储 + `Entities::empty()` + 全三类 SA 覆盖）。
    let banned_schema = r#"
        namespace Rhai {
            entity User = { is_banned: Bool };
            entity Doc;
            action "Read" appliesTo { principal: [User], resource: [Doc], context: { input: {} } };
        }
    "#;
    let banned_pol = r#"
        permit(principal is Rhai::User, action == Rhai::Action::"Read", resource is Rhai::Doc);
        forbid(principal is Rhai::User, action == Rhai::Action::"Read", resource is Rhai::Doc)
        when { principal has is_banned && principal.is_banned };
    "#;
    let b_banned = compile_inline(
        banned_schema,
        UNPINNED_NOTICE_EVENTS,
        banned_pol,
        None,
        &strict,
    );
    rep.record_template_bundle(&b_banned);
    let ban_sa_pack = SummaryCoveragePack::build(
        &mut rep,
        b_banned.clone(),
        &AccessSummaryBudget::default(),
        None,
        &strict,
        true,
        "F4 negated-has banned SA",
    )
    .await;
    if opts.run_template_smt {
        let ghost_ev = Event::builder_for(&["Rhai", "Action"], "Read", "request")
            .timestamp(1)
            .principal_for("Rhai::User", "ghost")
            .resource_for("Rhai::Doc", "d1")
            .request_context_field("input", Value::Object(BTreeMap::new()))
            .logged_field("input", Value::Object(BTreeMap::new()))
            .build();
        let ghost_dec = replay_side(
            b_banned.lowered(),
            std::slice::from_ref(&ghost_ev),
            false,
            &strict,
        )
        .expect("ghost replay")
        .decision;
        assert_eq!(ghost_dec, DecisionKind::Allow);
        ban_sa_pack.verify_step(&mut rep, &ghost_ev, 0, ghost_dec, &TemporalBindings::new());

        // 保留四维周界与 6 类静态缺陷正负样本校验（不手工估算 solver_invocations，单独记入 analyzer_high_level_calls）。
        let p_cfg = AnalysisConfig {
            max_history_k: 4,
            ..fuzz_config()
        };
        let perim = hardened_perimeter_cfg();
        let bad_perim_src = r#"
            permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
            when { context.input.doc like "*SECRET*" }
            when guardrails { Risk::Score(context.input.doc).at(decimal("0.90")) == true };
        "#;
        let bad_perim = compile_perim(bad_perim_src, true, true, &p_cfg);
        rep.record_template_bundle(&bad_perim);
        let bad_rep = check_data_perimeter(&bad_perim, &perim, &p_cfg)
            .await
            .expect("F4 bad perimeter");
        rep.analyzer_high_level_calls += 1;
        rep.solver_invocations += bad_rep.violations.len() + bad_rep.dimension_scopes.len();
        for sc in bad_rep.dimension_scopes.values() {
            rep.record_proof_scope(sc);
        }
        assert!(!bad_rep.clean);
        let hit_dims: Vec<PerimeterDimension> =
            bad_rep.violations.iter().map(|v| v.dimension).collect();
        for d in [
            PerimeterDimension::Identity,
            PerimeterDimension::Resource,
            PerimeterDimension::Network,
            PerimeterDimension::Flow,
        ] {
            assert!(hit_dims.contains(&d), "F4 周界正样本缺 {d:?}: {hit_dims:?}");
        }
        let defect_src = r#"
            @id("unsat_r")
            permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
            when temporal {
                formerly within 5m Perim::Action::"Cleanse"::notice{}
                && !(formerly within 1h Perim::Action::"Cleanse"::notice{})
            };
            @id("red_r")
            permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
            when temporal { formerly within 10m Perim::Action::"Exfil"::request{} };
            @id("bypass_r")
            permit(principal == Perim::Agent::"a1", action == Perim::Action::"Exfil", resource is Perim::Resource);
            @id("f_outer")
            forbid(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
            when { context.input.amount >= 1000 };
            @id("f_shadow")
            forbid(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
            when { context.input.amount >= 2000 };
        "#;
        let bleed_race_src = r#"
            @id("guarded_quota")
            permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Perim::Action::"Exfil"::response{} && tp(t))
                    )) == n && n < 2
                )
            };
            @id("admin_bypass")
            permit(principal == Perim::Agent::"a1", action == Perim::Action::"Exfil", resource is Perim::Resource);
        "#;
        let b_dg = compile_perim(defect_src, true, false, &p_cfg);
        let b_br = compile_perim(bleed_race_src, false, false, &p_cfg);
        rep.record_template_bundle(&b_dg);
        rep.record_template_bundle(&b_br);
        let (fd_g, fd_br) = tokio::join!(
            run_static_defect_checks(&b_dg, None, &p_cfg),
            run_static_defect_checks(&b_br, Some(&perim), &p_cfg),
        );
        let fd_g = fd_g.expect("F4 defects g");
        let fd_br = fd_br.expect("F4 defects br");
        rep.analyzer_high_level_calls += 2;
        for f in fd_g.iter().chain(fd_br.iter()) {
            if let Some(sc) = &f.proof_scope {
                rep.record_proof_scope(sc);
            }
        }
        let found_kinds: Vec<DefectKind> = fd_g
            .into_iter()
            .chain(fd_br.into_iter())
            .map(|f| f.kind)
            .collect();
        for expected in [
            DefectKind::UnsatisfiableTemporalGuard,
            DefectKind::RedundantTemporalGuard,
            DefectKind::CrossPartitionStateBleed,
            DefectKind::UnconditionalPermitBypassingTemporalGuard,
            DefectKind::ShadowedForbid,
            DefectKind::ResponseBasedRateLimitRace,
        ] {
            assert!(
                found_kinds.contains(&expected),
                "F4 缺少静态缺陷 {expected:?}"
            );
        }
        let exempt_src = r#"
            @id("req_quota")
            permit(principal is Perim::Agent, action == Perim::Action::"Exfil", resource is Perim::Resource)
            when temporal {
                exists (n: Long). (
                    (count for (t: Timepoint). where (
                        formerly within 1h (Perim::Action::"Exfil"::request{} && tp(t))
                    )) == n && n <= 2
                )
            };
            @id("vip_exempt")
            permit(principal == Perim::Agent::"a1", action == Perim::Action::"Exfil", resource is Perim::Resource)
            when { context.input.amount < 100 };
        "#;
        let b_ex = compile_perim(exempt_src, true, false, &p_cfg);
        rep.record_template_bundle(&b_ex);
        let mut ex_perim = perim.clone();
        ex_perim.quota_rules.clear();
        ex_perim.static_exemptions.push(StaticExemptionDecl {
            guarded_policy_id: "req_quota".into(),
            exempt_policy_ids: vec!["vip_exempt".into()],
        });
        let fd_ex = run_static_defect_checks(&b_ex, Some(&ex_perim), &p_cfg)
            .await
            .expect("F4 exempt");
        rep.analyzer_high_level_calls += 1;
        for f in &fd_ex {
            if let Some(sc) = &f.proof_scope {
                rep.record_proof_scope(sc);
            }
        }
        assert!(fd_ex.iter().all(|f| f.severity == Severity::Info));
    }

    // 分层随机策略生成器：Decimal Rhai 紧缩对
    let mut rng = Rng(opts.seed);
    let mut rand_f4_pairs: Vec<(CompiledDogwoodBundle, CompiledDogwoodBundle)> = Vec::new();
    for _ in 0..opts.random_policies {
        let (kw, exact_pl, dec_s) = if rng.below(2) == 0 {
            ("SECRET", "SECRET token", "0.90")
        } else {
            ("WARN", "WARN draft", "0.50")
        };
        let w_t = 60 + rng.below(5) * 60;
        let w_l = w_t + 120 + rng.below(5) * 60;
        let cap_lo = 250 + (rng.below(4) as i64) * 150;
        let cap_hi = cap_lo + 250 + (rng.below(4) as i64) * 250;
        let rt_src = format!(
            r#"
            permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
            when {{ context.input.payload == "{exact_pl}" && context.input.amount < {cap_lo} }}
            when temporal {{ formerly within {w_t}s Fuzz::Action::"Approve"::notice{{}} }}
            when guardrails {{ Risk::Score(context.input.payload).at(decimal("{dec_s}")) == true }};
            "#
        );
        let rl_src = format!(
            r#"
            permit(principal is Fuzz::Agent, action == Fuzz::Action::"Scan", resource is Fuzz::Account)
            when {{ context.input.payload like "*{kw}*" && context.input.amount < {cap_hi} }}
            when temporal {{ formerly within {w_l}s Fuzz::Action::"Approve"::notice{{}} }}
            when guardrails {{ Risk::Score(context.input.payload).at(decimal("{dec_s}")) == true }};
            "#
        );
        let brt = compile_core(&rt_src, true, true, &strict);
        let brl = compile_core(&rl_src, true, true, &strict);
        rep.record_random_bundle(&brt);
        rep.record_random_bundle(&brl);
        let r_imp = check_implies(&brt, &brl, DeploymentSchedule::ColdStart, &strict)
            .await
            .expect("F4 rand rhai implies");
        rep.record_executed_comparison(&r_imp);
        assert!(r_imp.passed, "F4 随机 Decimal Rhai 紧缩须成立: {r_imp}");
        rand_f4_pairs.push((brt, brl));
    }

    for t in 0..opts.traces {
        let evs = gen_core_trace(
            &mut rng,
            TraceGenOpts {
                min_len: 3,
                max_len: 12,
                clock: ClockDiscipline::Nondecreasing,
                mirror: MirrorMode::Strict,
                extreme_amounts: true,
                end_action: if t % 2 == 0 { "Transfer" } else { "Scan" },
                step_span: 240,
                include_scan: true,
            },
        );
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let so_s = submit_all_steps(&mut rep, bo_s.lowered(), &evs, false, &strict);
        let so_r = submit_all_steps(&mut rep, bo_r.lowered(), &evs, false, &raw);
        let sf_s = submit_all_steps(&mut rep, bf_s.lowered(), &evs, false, &strict);
        let sf_r = submit_all_steps(&mut rep, bf_r.lowered(), &evs, false, &raw);
        let sn_s = submit_all_steps(&mut rep, bn_s.lowered(), &evs, false, &strict);
        let sc = submit_all_steps(&mut rep, bc.lowered(), &evs, false, &strict);
        let st = submit_all_steps(&mut rep, bt.lowered(), &evs, false, &strict);
        let sl = submit_all_steps(&mut rep, bl.lowered(), &evs, false, &strict);
        for i in 0..evs.len() {
            if let Some((d, e)) = &so_s[i]
                && !e.is_empty()
                && *d != DecisionKind::Deny
            {
                rep.soundness_mismatches += 1;
            }
            if let Some((d, e)) = &sf_s[i]
                && !e.is_empty()
                && *d != DecisionKind::Deny
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dn, en)), Some((dor, _)), Some((dfr, _))) = (&sn_s[i], &so_r[i], &sf_r[i])
                && (!en.is_empty()
                    || (*dn == DecisionKind::Allow
                        && (*dor != DecisionKind::Allow || *dfr != DecisionKind::Allow)))
            {
                rep.soundness_mismatches += 1;
            }
            if let Some((dc, _)) = &sc[i]
                && *dc != DecisionKind::Deny
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dt, _)), Some((dl, _))) = (&st[i], &sl[i])
                && *dt == DecisionKind::Allow
                && *dl != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
        }
        if !rand_f4_pairs.is_empty() {
            let (rt_b, rl_b) = &rand_f4_pairs[t % rand_f4_pairs.len()];
            let rt_s = submit_all_steps(&mut rep, rt_b.lowered(), &evs, false, &strict);
            let rl_s = submit_all_steps(&mut rep, rl_b.lowered(), &evs, false, &strict);
            for i in 0..evs.len() {
                if let (Some((dt, _)), Some((dl, _))) = (&rt_s[i], &rl_s[i])
                    && *dt == DecisionKind::Allow
                    && *dl != DecisionKind::Allow
                {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        // 同步抽检满实体 vs 裸实体 SA 覆盖与红线精度
        let banned_val = rng.below(2) == 0;
        let is_bare = rng.below(3) == 0;
        let mut eb = Event::builder_for(&["Rhai", "Action"], "Read", "request")
            .timestamp(t as i64)
            .principal_for("Rhai::User", if is_bare { "ghost" } else { "u1" })
            .resource_for("Rhai::Doc", "d1")
            .request_context_field("input", Value::Object(BTreeMap::new()))
            .logged_field("input", Value::Object(BTreeMap::new()));
        if !is_bare {
            eb = eb.entity_for("Rhai::User", "u1", [("is_banned", Value::Bool(banned_val))]);
        }
        let rev = eb.build();
        if let Some(r) = replay_side(
            b_banned.lowered(),
            std::slice::from_ref(&rev),
            false,
            &strict,
        ) {
            if r.decision == DecisionKind::Allow {
                rep.summary_coverage_checks += 1;
                let (may_ok, _) = ban_sa_pack.may_matcher.covers(
                    b_banned.lowered(),
                    &rev,
                    &TemporalBindings::new(),
                    &mut rep,
                );
                rep.summary_coverage_checks += 1;
                let (cond_ok, _) = ban_sa_pack.cond_matcher.covers(
                    b_banned.lowered(),
                    &rev,
                    &TemporalBindings::new(),
                    &mut rep,
                );
                rep.summary_coverage_checks += 1;
                let (zero_ok, _) = ban_sa_pack.zero_matcher.covers(
                    b_banned.lowered(),
                    &rev,
                    &TemporalBindings::new(),
                    &mut rep,
                );
                if !may_ok || !cond_ok || !zero_ok {
                    rep.sa_coverage_misses += 1;
                }
            }
            check_ceiling_oracle_step(
                &mut rep,
                b_banned.lowered(),
                &rev,
                r.decision,
                &[
                    (CeilingKind::SigmaMay, &ban_sa_pack.may_ceil),
                    (CeilingKind::SigmaCondProjection, &ban_sa_pack.cond_ceil),
                ],
                is_bare,
            );
        }
    }
    rep.finalize_metrics();
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

const CM_SCHEMA: &str = r#"
namespace Cm {
    entity Agent;
    entity Gateway;
    action "MfaVerify" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Heartbeat" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Revoke" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "SignOff" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { reviewer: String } },
    };
    action "Trade" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
    action "Deploy" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
}
"#;

async fn run_f5_clock_monitor(opts: FamilyRunOpts) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F5".into(),
        name: "PropositionalClockMonitor (since within W + nested previous + K-LRU + 严格镜像锚点)"
            .into(),
        ..FamilyReport::default()
    };
    let cfg = fuzz_config();

    let cm_sat_src = r#"
        permit(principal is Cm::Agent, action == Cm::Action::"Trade", resource is Cm::Gateway)
        when temporal {
            (previous within 10s (!(!(Cm::Action::"Heartbeat"::notice{}) && !(Cm::Action::"MfaVerify"::notice{}))))
            since within 120s
            Cm::Action::"MfaVerify"::notice{}
        };
    "#;
    let cm_tight_src = r#"
        permit(principal is Cm::Agent, action == Cm::Action::"Trade", resource is Cm::Gateway)
        when temporal {
            (previous within 10s (!(!(Cm::Action::"Heartbeat"::notice{}) && !(Cm::Action::"MfaVerify"::notice{}))))
            since within 60s
            Cm::Action::"MfaVerify"::notice{}
        };
    "#;
    let cm_unsat_src = r#"
        permit(principal is Cm::Agent, action == Cm::Action::"Trade", resource is Cm::Gateway)
        when temporal {
            ((previous within 10s (!(!(Cm::Action::"Heartbeat"::notice{}) && !(Cm::Action::"MfaVerify"::notice{}))))
                since within 120s
                Cm::Action::"MfaVerify"::notice{})
            && !(formerly within 120s Cm::Action::"MfaVerify"::notice{})
        };
    "#;
    let cm_klru_src = r#"
        permit(principal is Cm::Agent, action == Cm::Action::"Deploy", resource is Cm::Gateway)
        when temporal {
            (!(Cm::Action::"Revoke"::notice{}) since within 300s Cm::Action::"MfaVerify"::notice{})
            && (exists (d: Long). (
                (count_distinct_within(r, 60s, Cm::Action::"SignOff"::notice{ input.reviewer: r })) == d
                && d >= 3
            ))
        };
    "#;
    let b_sat = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, cm_sat_src, None, &cfg);
    let b_tight = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, cm_tight_src, None, &cfg);
    let b_unsat = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, cm_unsat_src, None, &cfg);
    let b_klru = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, cm_klru_src, None, &cfg);
    for b in [&b_sat, &b_tight, &b_unsat, &b_klru] {
        rep.record_template_bundle(b);
    }

    let sa_bud = AccessSummaryBudget {
        max_dims: 4,
        max_queries: 32,
        ..AccessSummaryBudget::default()
    };
    let mut cm_packs: Vec<SummaryCoveragePack> = Vec::new();
    if opts.run_template_smt {
        for (label, b) in [
            ("cm_sat", &b_sat),
            ("cm_tight", &b_tight),
            ("cm_unsat", &b_unsat),
            ("cm_klru", &b_klru),
        ] {
            let cert = classify_bundle(b, &cfg).expect("F5 classify");
            assert!(
                matches!(
                    cert.fragment,
                    Some(DecidableFragment::PropositionalClockMonitor { .. })
                ),
                "F5 {label} 必须命中 PropositionalClockMonitor，实际: {cert:?}"
            );
        }

        let (o_sat, o_unsat, o_klru, o_imp) = tokio::join!(
            check_always_denies(&b_sat, &cfg),
            check_always_denies(&b_unsat, &cfg),
            check_always_denies(&b_klru, &cfg),
            check_implies(&b_tight, &b_sat, DeploymentSchedule::ColdStart, &cfg),
        );
        let (o_sat, o_unsat, o_klru, o_imp) = (
            o_sat.expect("F5 sat"),
            o_unsat.expect("F5 unsat"),
            o_klru.expect("F5 klru"),
            o_imp.expect("F5 imp"),
        );
        rep.solver_invocations += 3;
        rep.record_executed_outcome(&o_sat);
        rep.record_executed_outcome(&o_unsat);
        rep.record_executed_outcome(&o_klru);
        rep.record_executed_comparison(&o_imp);
        match &o_sat {
            CheckOutcome::Counterexample { witness } => {
                check_witness_recorded(&mut rep, witness, &[(b_sat.lowered(), false)], &cfg);
            }
            other => panic!("F5 cm_sat 应产 VerifiedReplay: {other:?}"),
        }
        match &o_unsat {
            CheckOutcome::Proved { scope } => {
                assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
                assert!(
                    matches!(
                        scope.bound_certificate,
                        Some(BoundCertificate::ClockMonitorDta { .. })
                    ),
                    "F5 cm_unsat 须由 ClockMonitorDta 实际证明: {scope:?}"
                );
                assert!(scope.is_unbounded_global_proof());
            }
            other => panic!("F5 cm_unsat 应产无界 Proved: {other:?}"),
        }
        match &o_klru {
            CheckOutcome::Counterexample { witness } => {
                check_witness_recorded(&mut rep, witness, &[(b_klru.lowered(), false)], &cfg);
            }
            other => panic!("F5 cm_klru 应产 VerifiedReplay: {other:?}"),
        }
        assert_comparison_contract(&o_imp, "F5 tight => sat");
        assert!(o_imp.passed, "F5 60s 应无界蕴含 120s: {o_imp}");

        check_cross_tier_always_denies(&mut rep, &b_unsat, &o_unsat, &cfg).await;
        check_cross_tier_implies(
            &mut rep,
            &b_tight,
            &b_sat,
            DeploymentSchedule::ColdStart,
            &o_imp,
            &cfg,
        )
        .await;

        let part_cfg = AnalysisConfig {
            engine_mode: EngineMode::Partitioned,
            mirror: MirrorMode::Strict,
            ..fuzz_config()
        };
        let cm_single_schema = r#"
            namespace Cm {
                entity Agent;
                entity Gateway;
                action "Trade" appliesTo { principal: [Agent], resource: [Gateway], context: { input: {} } };
            }
        "#;
        let cm_same_src = r#"
            permit(principal is Cm::Agent, action == Cm::Action::"Trade", resource is Cm::Gateway)
            when temporal {
                ((previous within 1s Cm::Action::"Trade"::request{})
                    since within 60s
                    Cm::Action::"Trade"::request{})
                && (exists (d: Long). (
                    (count for (u: Cm::Agent). where (formerly within 60s Cm::Action::"Trade"::request{ callerPrincipal: u })) == d
                    && d >= 2
                ))
            };
        "#;
        let b_cm1 = compile_inline(
            cm_single_schema,
            SAME_MIRROR_SOURCE_EVENTS,
            cm_same_src,
            None,
            &part_cfg,
        );
        rep.record_template_bundle(&b_cm1);
        let o_cm1 = check_always_denies(&b_cm1, &part_cfg)
            .await
            .expect("F5 CM-1");
        rep.solver_invocations += 1;
        rep.record_executed_outcome(&o_cm1);
        assert!(
            !matches!(
                o_cm1,
                CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
            ),
            "同源严格镜像分区下 callerPrincipal 去数 >= 2 绝不可为 SAT/SymbolicSat: {o_cm1:?}"
        );

        let cm_pack = SummaryCoveragePack::build(
            &mut rep,
            b_sat.clone(),
            &sa_bud,
            None,
            &cfg,
            true,
            "F5 template cm_sat",
        )
        .await;
        cm_packs.push(cm_pack);
    }

    // 分层随机 PropositionalClockMonitor 策略 AST 生成器（含带静态守卫的可导出红线策略）
    let mut rng = Rng(opts.seed);
    let mut rand_cm_pairs: Vec<(CompiledDogwoodBundle, CompiledDogwoodBundle)> = Vec::new();
    let mut rand_cm_unsat: Vec<CompiledDogwoodBundle> = Vec::new();
    for ridx in 0..opts.random_policies {
        let excluded = *rng.pick(&["bob", "carol"]);
        if ridx % 2 == 0 {
            let w_hb = 5 + rng.below(4) * 5;
            let w_t = 40 + rng.below(5) * 20;
            let w_l = w_t + 30 + rng.below(4) * 30;
            let rt_src = format!(
                r#"
                permit(principal is Cm::Agent, action == Cm::Action::"Trade", resource is Cm::Gateway)
                when temporal {{
                    (previous within {w_hb}s (!(!(Cm::Action::"Heartbeat"::notice{{}}) && !(Cm::Action::"MfaVerify"::notice{{}}))))
                    since within {w_t}s
                    Cm::Action::"MfaVerify"::notice{{}}
                }};
                forbid(principal == Cm::Agent::"{excluded}", action == Cm::Action::"Trade", resource is Cm::Gateway);
                "#
            );
            let rl_src = format!(
                r#"
                permit(principal is Cm::Agent, action == Cm::Action::"Trade", resource is Cm::Gateway)
                when temporal {{
                    (previous within {w_hb}s (!(!(Cm::Action::"Heartbeat"::notice{{}}) && !(Cm::Action::"MfaVerify"::notice{{}}))))
                    since within {w_l}s
                    Cm::Action::"MfaVerify"::notice{{}}
                }};
                "#
            );
            let bt = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, &rt_src, None, &cfg);
            let bl = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, &rl_src, None, &cfg);
            rep.record_random_bundle(&bt);
            rep.record_random_bundle(&bl);
            let cert = classify_bundle(&bt, &cfg).expect("F5 rand CM classify");
            assert!(
                matches!(
                    cert.fragment,
                    Some(DecidableFragment::PropositionalClockMonitor { .. })
                ),
                "F5 随机策略须命中 PropositionalClockMonitor: {cert:?}"
            );
            let r_imp = check_implies(&bt, &bl, DeploymentSchedule::ColdStart, &cfg)
                .await
                .expect("F5 rand CM implies");
            rep.record_executed_comparison(&r_imp);
            assert_comparison_contract(&r_imp, "F5 rand CM implies");
            assert!(r_imp.passed, "F5 随机 ClockMonitor 紧缩须无界成立: {r_imp}");
            if ridx == 0 {
                let r_pack = SummaryCoveragePack::build(
                    &mut rep,
                    bt.clone(),
                    &sa_bud,
                    None,
                    &cfg,
                    true,
                    "F5 rand CM",
                )
                .await;
                cm_packs.push(r_pack);
            }
            rand_cm_pairs.push((bt, bl));
        } else {
            let w_mfa = 60 + rng.below(5) * 60;
            let w_sign = 30 + rng.below(4) * 30;
            let k_req = 2 + rng.below(2) as i64;
            let ru_src = format!(
                r#"
                permit(principal is Cm::Agent, action == Cm::Action::"Deploy", resource is Cm::Gateway)
                when {{ principal != Cm::Agent::"{excluded}" }}
                when temporal {{
                    (!(Cm::Action::"Revoke"::notice{{}}) since within {w_mfa}s Cm::Action::"MfaVerify"::notice{{}})
                    && !(formerly within {w_mfa}s Cm::Action::"MfaVerify"::notice{{}})
                    && (exists (d: Long). (
                        (count_distinct_within(r, {w_sign}s, Cm::Action::"SignOff"::notice{{ input.reviewer: r }})) == d
                        && d >= {k_req}
                    ))
                }};
                "#
            );
            let bu = compile_inline(CM_SCHEMA, UNPINNED_NOTICE_EVENTS, &ru_src, None, &cfg);
            rep.record_random_bundle(&bu);
            let cert = classify_bundle(&bu, &cfg).expect("F5 rand K-LRU classify");
            assert!(
                matches!(
                    cert.fragment,
                    Some(DecidableFragment::PropositionalClockMonitor { .. })
                ),
                "F5 随机 K-LRU 策略须命中 PropositionalClockMonitor: {cert:?}"
            );
            let o_u = check_always_denies(&bu, &cfg)
                .await
                .expect("F5 rand K-LRU unsat");
            rep.solver_invocations += 1;
            rep.record_executed_outcome(&o_u);
            assert!(
                matches!(
                    &o_u,
                    CheckOutcome::Proved { scope }
                        if scope.is_unbounded_global_proof()
                            && matches!(
                                scope.bound_certificate,
                                Some(BoundCertificate::ClockMonitorDta { .. })
                            )
                ),
                "F5 随机 K-LRU 矛盾策略须由 ClockMonitorDta 无界 Proved: {o_u:?}"
            );
            rand_cm_unsat.push(bu);
        }
    }

    // 对抗时间跳变：同秒突发 (0) + 窗口边界 ±1s (9,10,11,59,60,61,119,120,121)
    const BOUNDARY_DELTAS: [i64; 12] = [0, 1, 5, 9, 10, 11, 20, 59, 60, 61, 119, 121];
    const REVIEWERS: [&str; 5] = ["r0", "r1", "r2", "r3", "r4"];
    for t in 0..opts.traces {
        let len = rng.range_usize(3, 12);
        let mut evs = Vec::with_capacity(len);
        let mut ts = rng.below(100) as i64;
        for idx in 0..len {
            if idx > 0 {
                ts += *rng.pick(&BOUNDARY_DELTAS);
            }
            let p = *rng.pick(&PRINCIPALS);
            let is_last = idx + 1 == len;
            let (act, kind, inp) = if is_last {
                if rng.below(2) == 0 {
                    ("Trade", "request", Value::Object(BTreeMap::new()))
                } else {
                    ("Deploy", "request", Value::Object(BTreeMap::new()))
                }
            } else {
                match rng.below(5) {
                    0 => ("MfaVerify", "notice", Value::Object(BTreeMap::new())),
                    1 => ("Heartbeat", "notice", Value::Object(BTreeMap::new())),
                    2 => ("Revoke", "notice", Value::Object(BTreeMap::new())),
                    3 => (
                        "SignOff",
                        "notice",
                        Value::Object(BTreeMap::from([(
                            "reviewer".into(),
                            Value::String((*rng.pick(&REVIEWERS)).into()),
                        )])),
                    ),
                    _ => ("Trade", "request", Value::Object(BTreeMap::new())),
                }
            };
            let mut b = Event::builder_for(&["Cm", "Action"], act, kind)
                .timestamp(ts)
                .principal_for("Cm::Agent", p)
                .resource_for("Cm::Gateway", "gw")
                .logged_field("input", inp.clone());
            if kind == "request" {
                b = b.request_context_field("input", inp);
            }
            evs.push(b.build());
        }
        // 混入 25% 满足 MfaVerify -> Trade (<=5s) 的定向合法迹，确保 F5 摘要覆盖与红线 Allow/Deny 双向核验充分
        if t % 4 == 0 && evs.len() >= 2 {
            let n = evs.len();
            let base_ts = evs[n - 2].timestamp();
            let p = *rng.pick(&["alice", "vip"]);
            let empty_inp = Value::Object(BTreeMap::new());
            evs[n - 2] = Event::builder_for(&["Cm", "Action"], "MfaVerify", "notice")
                .timestamp(base_ts)
                .principal_for("Cm::Agent", p)
                .resource_for("Cm::Gateway", "gw")
                .logged_field("input", empty_inp.clone())
                .build();
            evs[n - 1] = Event::builder_for(&["Cm", "Action"], "Trade", "request")
                .timestamp(base_ts + 2)
                .principal_for("Cm::Agent", p)
                .resource_for("Cm::Gateway", "gw")
                .request_context_field("input", empty_inp.clone())
                .logged_field("input", empty_inp)
                .build();
        }
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let s_sat = submit_all_steps(&mut rep, b_sat.lowered(), &evs, false, &cfg);
        let s_tight = submit_all_steps(&mut rep, b_tight.lowered(), &evs, false, &cfg);
        let s_unsat = submit_all_steps(&mut rep, b_unsat.lowered(), &evs, false, &cfg);
        for i in 0..evs.len() {
            if let Some((du, _)) = &s_unsat[i]
                && *du != DecisionKind::Deny
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dt, _)), Some((ds, _))) = (&s_tight[i], &s_sat[i])
                && *dt == DecisionKind::Allow
                && *ds != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
        }
        if !rand_cm_pairs.is_empty() {
            let (bt, bl) = &rand_cm_pairs[t % rand_cm_pairs.len()];
            let rt = submit_all_steps(&mut rep, bt.lowered(), &evs, false, &cfg);
            let rl = submit_all_steps(&mut rep, bl.lowered(), &evs, false, &cfg);
            for i in 0..evs.len() {
                if let (Some((dt, _)), Some((dl, _))) = (&rt[i], &rl[i])
                    && *dt == DecisionKind::Allow
                    && *dl != DecisionKind::Allow
                {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        if !rand_cm_unsat.is_empty() {
            let bu = &rand_cm_unsat[t % rand_cm_unsat.len()];
            for r in submit_all_steps(&mut rep, bu.lowered(), &evs, false, &cfg)
                .into_iter()
                .flatten()
            {
                if r.0 != DecisionKind::Deny {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        for pack in &cm_packs {
            pack.verify_trace(&mut rep, &evs, false, &cfg);
        }
    }
    assert!(
        rep.per_route_hits
            .get("PropositionalClockMonitor")
            .copied()
            .unwrap_or(0)
            > 0,
        "F5 PropositionalClockMonitor 实际执行命中数必须 > 0"
    );
    rep.finalize_metrics();
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

const BAPA_SCHEMA: &str = r#"
namespace Bapa {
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

async fn run_f6_bapa_distinct_and_strict_mirror(opts: FamilyRunOpts) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F6".into(),
        name: "BapaDistinct + Partitioned + Strict + 可选键字段 + 同源多 pin + 红线精度".into(),
        ..FamilyReport::default()
    };
    let cfg = fuzz_config();
    let part_cfg = AnalysisConfig {
        engine_mode: EngineMode::Partitioned,
        mirror: MirrorMode::Strict,
        ..fuzz_config()
    };

    let sat5_src = r#"
        permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
        when temporal {
            exists (d: Long). (
                (count_distinct_within(u, 1h, Bapa::Action::"Approve"::notice{ input.approver: u })) == d
                && d >= 5
            )
        };
    "#;
    let unsat6_src = r#"
        permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
        when temporal {
            (exists (d: Long). (
                (count_distinct_within(u, 1h, Bapa::Action::"Approve"::notice{ input.approver: u })) == d
                && d >= 6
            ))
            && (exists (c: Long). (
                (count_within(1h, Bapa::Action::"Approve"::notice{})) == c
                && c <= 5
            ))
        };
    "#;
    let opt_zero_src = r#"
        permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
        when temporal {
            (exists (d: Long). (
                (count_distinct_within(b, 1h, Bapa::Action::"Approve"::notice{ input.badge: b })) == d
                && d == 0
            ))
            && (exists (c: Long). (
                (count_within(1h, Bapa::Action::"Approve"::notice{})) == c
                && c >= 2
            ))
        };
    "#;
    let opt_unsat_src = r#"
        permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
        when temporal {
            (exists (d: Long). (
                (count_distinct_within(b, 1h, Bapa::Action::"Approve"::notice{ input.badge: b })) == d
                && d >= 3
            ))
            && (exists (c: Long). (
                (count_within(1h, Bapa::Action::"Approve"::notice{})) == c
                && c <= 2
            ))
        };
    "#;
    let b_sat5 = compile_inline(BAPA_SCHEMA, UNPINNED_NOTICE_EVENTS, sat5_src, None, &cfg);
    let b_unsat6 = compile_inline(BAPA_SCHEMA, UNPINNED_NOTICE_EVENTS, unsat6_src, None, &cfg);
    let b_part_unsat = compile_inline(
        BAPA_SCHEMA,
        PINNED_PRINCIPAL_EVENTS,
        unsat6_src,
        None,
        &part_cfg,
    );
    let b_opt_zero = compile_inline(
        BAPA_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        opt_zero_src,
        None,
        &cfg,
    );
    let b_opt_unsat = compile_inline(
        BAPA_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        opt_unsat_src,
        None,
        &cfg,
    );
    for b in [&b_sat5, &b_unsat6, &b_part_unsat, &b_opt_zero, &b_opt_unsat] {
        rep.record_template_bundle(b);
    }

    let sa_bud = AccessSummaryBudget {
        max_dims: 4,
        max_queries: 32,
        ..AccessSummaryBudget::default()
    };
    let mut bapa_packs: Vec<SummaryCoveragePack> = Vec::new();
    if opts.run_template_smt {
        for (label, b, c) in [
            ("sat5", &b_sat5, &cfg),
            ("unsat6", &b_unsat6, &cfg),
            ("part_unsat", &b_part_unsat, &part_cfg),
            ("opt_zero", &b_opt_zero, &cfg),
            ("opt_unsat", &b_opt_unsat, &cfg),
        ] {
            let cert = classify_bundle(b, c).expect("F6 classify");
            assert!(
                matches!(cert.fragment, Some(DecidableFragment::BapaDistinct { .. })),
                "F6 {label} 必须命中 BapaDistinct，实际: {cert:?}"
            );
        }

        let (o_sat5, o_unsat6, o_part_u, o_opt_z, o_opt_u) = tokio::join!(
            check_always_denies(&b_sat5, &cfg),
            check_always_denies(&b_unsat6, &cfg),
            check_always_denies(&b_part_unsat, &part_cfg),
            check_always_denies(&b_opt_zero, &cfg),
            check_always_denies(&b_opt_unsat, &cfg),
        );
        let (o_sat5, o_unsat6, o_part_u, o_opt_z, o_opt_u) = (
            o_sat5.expect("F6 sat5"),
            o_unsat6.expect("F6 unsat6"),
            o_part_u.expect("F6 part_unsat"),
            o_opt_z.expect("F6 opt_zero"),
            o_opt_u.expect("F6 opt_unsat"),
        );
        rep.solver_invocations += 5;
        for out in [&o_sat5, &o_unsat6, &o_part_u, &o_opt_z, &o_opt_u] {
            rep.record_executed_outcome(out);
        }

        match &o_sat5 {
            CheckOutcome::Counterexample { witness } => {
                check_witness_recorded(&mut rep, witness, &[(b_sat5.lowered(), false)], &cfg);
            }
            other => panic!("F6 sat5 应产 VerifiedReplay: {other:?}"),
        }
        assert!(
            matches!(
                &o_unsat6,
                CheckOutcome::Proved { scope }
                    if scope.is_unbounded_global_proof()
                        && matches!(scope.bound_certificate, Some(BoundCertificate::BapaDistinct { .. }))
            ),
            "F6 unsat6 须由 BapaDistinct 无界证明: {o_unsat6:?}"
        );
        assert!(
            matches!(
                &o_part_u,
                CheckOutcome::Proved { scope }
                    if scope.is_unbounded_global_proof()
                        && matches!(scope.bound_certificate, Some(BoundCertificate::BapaDistinct { .. }))
            ),
            "F6 part_unsat 须由 BapaDistinct 无界证明: {o_part_u:?}"
        );
        match &o_opt_z {
            CheckOutcome::Counterexample { witness } => {
                check_witness_recorded(&mut rep, witness, &[(b_opt_zero.lowered(), false)], &cfg);
            }
            other => panic!("F6 BAPA-2 opt_zero 应产 VerifiedReplay: {other:?}"),
        }
        assert!(
            matches!(
                &o_opt_u,
                CheckOutcome::Proved { scope }
                    if scope.is_unbounded_global_proof()
                        && matches!(scope.bound_certificate, Some(BoundCertificate::BapaDistinct { .. }))
            ),
            "F6 opt_unsat 须由 BapaDistinct 无界证明: {o_opt_u:?}"
        );

        for threshold in [2u64, 10_005] {
            let same_src = format!(
                r#"
                permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
                when temporal {{
                    exists (d: Long). (
                        (count for (u: Bapa::Agent). where (formerly within 1h Bapa::Action::"Release"::request{{ callerPrincipal: u }})) == d
                        && d >= {threshold}
                    )
                }};
                "#
            );
            let b_same = compile_inline(
                BAPA_SCHEMA,
                SAME_MIRROR_SOURCE_EVENTS,
                &same_src,
                None,
                &part_cfg,
            );
            rep.record_template_bundle(&b_same);
            let o_same = check_always_denies(&b_same, &part_cfg)
                .await
                .expect("F6 BAPA-1 不得因 ReplayMismatch 崩溃");
            rep.solver_invocations += 1;
            rep.record_executed_outcome(&o_same);
            assert!(
                !matches!(
                    o_same,
                    CheckOutcome::Counterexample { .. } | CheckOutcome::SymbolicSat { .. }
                ),
                "F6 BAPA-1 (N={threshold}): 同源严格镜像分区下 callerPrincipal 去数 >= 2 不可为 SAT/SymbolicSat: {o_same:?}"
            );
        }

        check_cross_tier_always_denies(&mut rep, &b_unsat6, &o_unsat6, &cfg).await;
        check_cross_tier_always_denies(&mut rep, &b_opt_unsat, &o_opt_u, &cfg).await;

        let bapa_pack = SummaryCoveragePack::build(
            &mut rep,
            b_sat5.clone(),
            &sa_bud,
            None,
            &cfg,
            true,
            "F6 template sat5",
        )
        .await;
        bapa_packs.push(bapa_pack);
    }

    // 分层随机 BapaDistinct 策略 AST 生成器（含静态主体过滤的可导出红线策略 + distinct <= total 非平凡蕴含）
    let mut rng = Rng(opts.seed);
    let mut rand_bapa_unsat: Vec<(CompiledDogwoodBundle, bool)> = Vec::new();
    let mut rand_bapa_pairs: Vec<(CompiledDogwoodBundle, CompiledDogwoodBundle)> = Vec::new();
    for ridx in 0..opts.random_policies {
        let key_field = if rng.below(2) == 0 {
            "approver"
        } else {
            "badge"
        };
        let win_mins = *rng.pick(&[5u64, 15, 30, 60, 120]);
        let d_lo = 2 + rng.below(3) as i64;
        let d_hi = d_lo + 1 + rng.below(2) as i64;
        let excluded = *rng.pick(&["bob", "carol"]);
        if ridx % 2 == 0 {
            let rt_src = format!(
                r#"
                permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
                when temporal {{
                    exists (d: Long). (
                        (count_distinct_within(k, {win_mins}m, Bapa::Action::"Approve"::notice{{ input.{key_field}: k }})) == d
                        && d >= {d_hi}
                    )
                }};
                forbid(principal == Bapa::Agent::"{excluded}", action == Bapa::Action::"Release", resource is Bapa::Gateway);
                "#
            );
            // distinct(k) >= d_hi 蕴含 count_within >= d_lo（需要 BAPA 基数定理 distinct <= total，绕开 Tier-1）
            let rl_src = format!(
                r#"
                permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
                when temporal {{
                    exists (c: Long). (
                        (count_within({win_mins}m, Bapa::Action::"Approve"::notice{{}})) == c
                        && c >= {d_lo}
                    )
                }};
                "#
            );
            let bt = compile_inline(BAPA_SCHEMA, UNPINNED_NOTICE_EVENTS, &rt_src, None, &cfg);
            let bl = compile_inline(BAPA_SCHEMA, UNPINNED_NOTICE_EVENTS, &rl_src, None, &cfg);
            rep.record_random_bundle(&bt);
            rep.record_random_bundle(&bl);
            let cert = classify_bundle(&bt, &cfg).expect("F6 rand BAPA classify");
            assert!(
                matches!(cert.fragment, Some(DecidableFragment::BapaDistinct { .. })),
                "F6 随机策略须命中 BapaDistinct: {cert:?}"
            );
            let r_imp = check_implies(&bt, &bl, DeploymentSchedule::ColdStart, &cfg)
                .await
                .expect("F6 rand BAPA implies");
            rep.record_executed_comparison(&r_imp);
            assert_comparison_contract(&r_imp, "F6 rand BAPA implies");
            assert!(
                r_imp.passed,
                "F6 随机 BapaDistinct distinct<=total 紧缩须无界成立: {r_imp}"
            );
            assert!(
                r_imp.env_outcomes.iter().any(|e| matches!(
                    &e.outcome,
                    CheckOutcome::Proved { scope }
                        if matches!(scope.bound_certificate, Some(BoundCertificate::BapaDistinct { .. }))
                )),
                "F6 随机 BapaDistinct 蕴含须由 BapaDistinct 实际执行证毕: {r_imp:?}"
            );
            if ridx == 0 {
                let r_pack = SummaryCoveragePack::build(
                    &mut rep,
                    bt.clone(),
                    &sa_bud,
                    None,
                    &cfg,
                    true,
                    "F6 rand BAPA",
                )
                .await;
                bapa_packs.push(r_pack);
            }
            rand_bapa_pairs.push((bt, bl));
        } else {
            let use_part = rng.below(2) == 0;
            let (ev_src, c_ref) = if use_part {
                (PINNED_PRINCIPAL_EVENTS, &part_cfg)
            } else {
                (UNPINNED_NOTICE_EVENTS, &cfg)
            };
            let ru_src = format!(
                r#"
                permit(principal is Bapa::Agent, action == Bapa::Action::"Release", resource is Bapa::Gateway)
                when {{ principal != Bapa::Agent::"{excluded}" }}
                when temporal {{
                    (exists (d: Long). (
                        (count_distinct_within(k, {win_mins}m, Bapa::Action::"Approve"::notice{{ input.{key_field}: k }})) == d
                        && d >= {d_hi}
                    ))
                    && (exists (c: Long). (
                        (count_within({win_mins}m, Bapa::Action::"Approve"::notice{{}})) == c
                        && c <= {d_lo}
                    ))
                }};
                "#
            );
            let bu = compile_inline(BAPA_SCHEMA, ev_src, &ru_src, None, c_ref);
            rep.record_random_bundle(&bu);
            let cert = classify_bundle(&bu, c_ref).expect("F6 rand BAPA unsat classify");
            assert!(
                matches!(cert.fragment, Some(DecidableFragment::BapaDistinct { .. })),
                "F6 随机矛盾策略须命中 BapaDistinct: {cert:?}"
            );
            let o_u = check_always_denies(&bu, c_ref)
                .await
                .expect("F6 rand BAPA unsat");
            rep.solver_invocations += 1;
            rep.record_executed_outcome(&o_u);
            assert!(
                matches!(
                    &o_u,
                    CheckOutcome::Proved { scope }
                        if scope.is_unbounded_global_proof()
                            && matches!(
                                scope.bound_certificate,
                                Some(BoundCertificate::BapaDistinct { .. })
                            )
                ),
                "F6 随机 BapaDistinct 矛盾策略须由 BapaDistinct 无界 Proved: {o_u:?}"
            );
            rand_bapa_unsat.push((bu, use_part));
        }
    }

    const APPROVERS: [&str; 8] = ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"];
    const BADGES: [&str; 8] = ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"];
    const DELTAS: [i64; 8] = [0, 1, 10, 600, 1800, 3599, 3600, 3601];
    for t in 0..opts.traces {
        let len = rng.range_usize(3, 12);
        let mut evs = Vec::with_capacity(len);
        let mut pinned_evs = Vec::with_capacity(len);
        let mut ts = 0i64;
        // 每 4 条迹构造 1 条带 6 个互异 approver/badge 的合法迹，确保 BAPA 摘要与红线 Allow/Deny 均获充分覆盖
        if t % 4 == 0 {
            let p = *rng.pick(&["alice", "vip"]);
            for k in 0..6usize {
                ts += 5;
                let m = BTreeMap::from([
                    ("approver".into(), Value::String(APPROVERS[k].into())),
                    ("badge".into(), Value::String(BADGES[k].into())),
                ]);
                let inp = Value::Object(m);
                evs.push(
                    Event::builder_for(&["Bapa", "Action"], "Approve", "notice")
                        .timestamp(ts)
                        .principal_for("Bapa::Agent", p)
                        .resource_for("Bapa::Gateway", "gw")
                        .logged_field("input", inp.clone())
                        .build(),
                );
                pinned_evs.push(
                    Event::builder_for(&["Bapa", "Action"], "Approve", "notice")
                        .timestamp(ts)
                        .principal_for("Bapa::Agent", p)
                        .resource_for("Bapa::Gateway", "gw")
                        .logged_field("input", inp)
                        .logged_field(
                            "callerPrincipal",
                            Value::Entity {
                                ty: "Bapa::Agent".into(),
                                id: p.into(),
                            },
                        )
                        .build(),
                );
            }
            ts += 5;
            let empty_inp = Value::Object(BTreeMap::new());
            evs.push(
                Event::builder_for(&["Bapa", "Action"], "Release", "request")
                    .timestamp(ts)
                    .principal_for("Bapa::Agent", p)
                    .resource_for("Bapa::Gateway", "gw")
                    .request_context_field("input", empty_inp.clone())
                    .logged_field("input", empty_inp.clone())
                    .build(),
            );
            pinned_evs.push(
                Event::builder_for(&["Bapa", "Action"], "Release", "request")
                    .timestamp(ts)
                    .principal_for("Bapa::Agent", p)
                    .resource_for("Bapa::Gateway", "gw")
                    .request_context_field("input", empty_inp.clone())
                    .logged_field("input", empty_inp)
                    .logged_field(
                        "callerPrincipal",
                        Value::Entity {
                            ty: "Bapa::Agent".into(),
                            id: p.into(),
                        },
                    )
                    .build(),
            );
        } else {
            for idx in 0..len {
                if idx > 0 {
                    ts += *rng.pick(&DELTAS);
                }
                let p = *rng.pick(&PRINCIPALS);
                let is_last = idx + 1 == len;
                let (act, kind, inp) = if is_last || rng.below(5) == 0 {
                    ("Release", "request", Value::Object(BTreeMap::new()))
                } else {
                    let mut m = BTreeMap::from([(
                        "approver".into(),
                        Value::String((*rng.pick(&APPROVERS)).into()),
                    )]);
                    if rng.below(2) == 0 {
                        m.insert("badge".into(), Value::String((*rng.pick(&BADGES)).into()));
                    }
                    ("Approve", "notice", Value::Object(m))
                };
                let mut b1 = Event::builder_for(&["Bapa", "Action"], act, kind)
                    .timestamp(ts)
                    .principal_for("Bapa::Agent", p)
                    .resource_for("Bapa::Gateway", "gw")
                    .logged_field("input", inp.clone());
                if kind == "request" {
                    b1 = b1.request_context_field("input", inp.clone());
                }
                evs.push(b1.build());

                let mut b2 = Event::builder_for(&["Bapa", "Action"], act, kind)
                    .timestamp(ts)
                    .principal_for("Bapa::Agent", p)
                    .resource_for("Bapa::Gateway", "gw")
                    .logged_field("input", inp.clone())
                    .logged_field(
                        "callerPrincipal",
                        Value::Entity {
                            ty: "Bapa::Agent".into(),
                            id: p.into(),
                        },
                    );
                if kind == "request" {
                    b2 = b2.request_context_field("input", inp);
                }
                pinned_evs.push(b2.build());
            }
        }
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let s_u6 = submit_all_steps(&mut rep, b_unsat6.lowered(), &evs, false, &cfg);
        let s_ou = submit_all_steps(&mut rep, b_opt_unsat.lowered(), &evs, false, &cfg);
        let s_pu = submit_all_steps(
            &mut rep,
            b_part_unsat.lowered(),
            &pinned_evs,
            true,
            &part_cfg,
        );
        for i in 0..evs.len() {
            if matches!(s_u6[i], Some((DecisionKind::Allow, _)))
                || matches!(s_ou[i], Some((DecisionKind::Allow, _)))
                || matches!(s_pu[i], Some((DecisionKind::Allow, _)))
            {
                rep.soundness_mismatches += 1;
            }
        }
        if !rand_bapa_pairs.is_empty() {
            let (bt, bl) = &rand_bapa_pairs[t % rand_bapa_pairs.len()];
            let rt = submit_all_steps(&mut rep, bt.lowered(), &evs, false, &cfg);
            let rl = submit_all_steps(&mut rep, bl.lowered(), &evs, false, &cfg);
            for i in 0..evs.len() {
                if let (Some((dt, _)), Some((dl, _))) = (&rt[i], &rl[i])
                    && *dt == DecisionKind::Allow
                    && *dl != DecisionKind::Allow
                {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        if !rand_bapa_unsat.is_empty() {
            let (bu, use_part) = &rand_bapa_unsat[t % rand_bapa_unsat.len()];
            let trace_ref = if *use_part { &pinned_evs } else { &evs };
            let c_ref = if *use_part { &part_cfg } else { &cfg };
            for r in submit_all_steps(&mut rep, bu.lowered(), trace_ref, *use_part, c_ref)
                .into_iter()
                .flatten()
            {
                if r.0 != DecisionKind::Deny {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        for pack in &bapa_packs {
            pack.verify_trace(&mut rep, &evs, false, &cfg);
        }
    }
    assert!(
        rep.per_route_hits.get("BapaDistinct").copied().unwrap_or(0) > 0,
        "F6 BapaDistinct 实际执行命中数必须 > 0"
    );
    rep.finalize_metrics();
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

const RHAI_PURE_SCHEMA: &str = r#"
namespace Rhai {
    entity Agent;
    entity Gateway;
    action "Check" appliesTo {
        principal: [Agent],
        resource: [Gateway],
        context: { input: { x: Long, prompt: String } },
    };
}
"#;

async fn run_f7_pure_rhai_and_bare_scope(opts: FamilyRunOpts) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F7".into(),
        name: "PureCompiledSmt Rhai (i64 边界/短路除零/StrMethod 65536B) + 裸作用域实体 + 红线精度"
            .into(),
        ..FamilyReport::default()
    };
    let cfg = fuzz_config();

    let cap_unsat_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::Cap(context.input.x) >= 20 };
    "#;
    let short_div_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::ShortDiv(context.input.x) == true };
    "#;
    let neg_ovf_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::Neg(context.input.x) > 0 };
    "#;
    let alert_sat_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::AlertLen(context.input.prompt) >= 5 };
    "#;
    let alert_unsat_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::AlertLen(context.input.prompt) < 0 };
    "#;
    let safelen_allow_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::SafeLen(context.input.prompt) == true };
    "#;
    let safelen_deny_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { Pure::SafeLen(context.input.prompt) == false };
    "#;
    let f7_ceil_src = r#"
        permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { context.input.x >= 0 && context.input.x <= 100 && Pure::AlertLen(context.input.prompt) >= 5 };
        forbid(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
        when { context.input.x >= 50 };
    "#;
    let prov_cap = r#"{"availableProviders":{"Pure::Cap":{"argumentTypes":[{"paramType":"integer"}],"outputType":{"paramType":"integer"},"implementation":{"kind":"rhai","script":"fn evaluate(x) { if x > 0 { 10 } else { 5 } }"}}}}"#;
    let prov_sdiv = r#"{"availableProviders":{"Pure::ShortDiv":{"argumentTypes":[{"paramType":"integer"}],"outputType":{"paramType":"bool"},"implementation":{"kind":"rhai","script":"fn evaluate(x) { false && (1 / x == 0) }"}}}}"#;
    let prov_neg = r#"{"availableProviders":{"Pure::Neg":{"argumentTypes":[{"paramType":"integer"}],"outputType":{"paramType":"integer"},"implementation":{"kind":"rhai","script":"fn evaluate(x) { -x }"}}}}"#;
    let prov_alert = r#"{"availableProviders":{"Pure::AlertLen":{"argumentTypes":[{"paramType":"string"}],"outputType":{"paramType":"integer"},"implementation":{"kind":"rhai","script":"fn evaluate(s) { if s.contains(\"ALERT\") { s.len() } else { 0 } }"}}}}"#;
    let prov_slen = r#"{"availableProviders":{"Pure::SafeLen":{"argumentTypes":[{"paramType":"string"}],"outputType":{"paramType":"bool"},"implementation":{"kind":"rhai","script":"fn evaluate(s) { s.len() >= 0 }"}}}}"#;

    let b_cap = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        cap_unsat_src,
        Some(prov_cap),
        &cfg,
    );
    let b_sdiv = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        short_div_src,
        Some(prov_sdiv),
        &cfg,
    );
    let b_neg = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        neg_ovf_src,
        Some(prov_neg),
        &cfg,
    );
    let b_asat = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        alert_sat_src,
        Some(prov_alert),
        &cfg,
    );
    let b_aunsat = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        alert_unsat_src,
        Some(prov_alert),
        &cfg,
    );
    let b_sallow = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        safelen_allow_src,
        Some(prov_slen),
        &cfg,
    );
    let b_sdeny = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        safelen_deny_src,
        Some(prov_slen),
        &cfg,
    );
    let b_f7_ceil = compile_inline(
        RHAI_PURE_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        f7_ceil_src,
        Some(prov_alert),
        &cfg,
    );
    for b in [
        &b_cap, &b_sdiv, &b_neg, &b_asat, &b_aunsat, &b_sallow, &b_sdeny, &b_f7_ceil,
    ] {
        rep.record_template_bundle(b);
    }

    let sa_bud = AccessSummaryBudget {
        max_dims: 4,
        max_queries: 32,
        ..AccessSummaryBudget::default()
    };

    let make_check_ev = |ts: i64, x: i64, prompt: String| {
        let inp = Value::Object(BTreeMap::from([
            ("x".into(), Value::Int(x)),
            ("prompt".into(), Value::String(prompt)),
        ]));
        Event::builder_for(&["Rhai", "Action"], "Check", "request")
            .timestamp(ts)
            .principal_for("Rhai::Agent", "alice")
            .resource_for("Rhai::Gateway", "gw")
            .request_context_field("input", inp.clone())
            .logged_field("input", inp)
            .build()
    };

    let mut f7_packs: Vec<SummaryCoveragePack> = Vec::new();
    if opts.run_template_smt {
        let (o_cap, o_sdiv_ne, o_sdiv_d, o_neg_ne, o_asat, o_aunsat, o_slen_ne, o_sdeny) = tokio::join!(
            check_always_denies(&b_cap, &cfg),
            check_never_errors(&b_sdiv, &cfg),
            check_always_denies(&b_sdiv, &cfg),
            check_never_errors(&b_neg, &cfg),
            check_always_denies(&b_asat, &cfg),
            check_always_denies(&b_aunsat, &cfg),
            check_never_errors(&b_sallow, &cfg),
            check_always_denies(&b_sdeny, &cfg),
        );
        let (o_cap, o_sdiv_ne, o_sdiv_d, o_neg_ne, o_asat, o_aunsat, o_slen_ne, o_sdeny) = (
            o_cap.expect("F7 cap"),
            o_sdiv_ne.expect("F7 sdiv ne"),
            o_sdiv_d.expect("F7 sdiv deny"),
            o_neg_ne.expect("F7 neg ne"),
            o_asat.expect("F7 alert sat"),
            o_aunsat.expect("F7 alert unsat"),
            o_slen_ne.expect("rhai slen ne"),
            o_sdeny.expect("F7 sdeny"),
        );
        rep.solver_invocations += 8;
        for out in [
            &o_cap, &o_sdiv_ne, &o_sdiv_d, &o_neg_ne, &o_asat, &o_aunsat, &o_slen_ne, &o_sdeny,
        ] {
            rep.record_executed_outcome(out);
        }

        assert!(
            matches!(&o_cap, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown),
            "F7 cap 须以 ExactKnown 证明: {o_cap:?}"
        );
        assert!(
            matches!(&o_sdiv_ne, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown),
            "F7 短路除零 check_never_errors 须以 ExactKnown 证明: {o_sdiv_ne:?}"
        );
        assert!(
            matches!(&o_sdiv_d, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown)
        );

        if let CheckOutcome::Counterexample { witness } = &o_neg_ne {
            check_witness_recorded(&mut rep, witness, &[(b_neg.lowered(), false)], &cfg);
        } else {
            panic!("F7 -i64::MIN 溢出必须产出 Counterexample");
        }

        match &o_asat {
            CheckOutcome::Counterexample { witness } => {
                check_witness_recorded(&mut rep, witness, &[(b_asat.lowered(), false)], &cfg);
            }
            other => panic!("F7 alert_sat 应产出 VerifiedReplay: {other:?}"),
        }
        assert!(
            matches!(&o_aunsat, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown)
        );
        assert!(
            matches!(&o_slen_ne, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown),
            "`s.len() >= 0` 在 rhai 1.27.0 上对任意输入无错，应证得 ExactKnown Proved: {o_slen_ne:?}"
        );
        assert!(
            matches!(&o_sdeny, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown)
        );

        check_cross_tier_always_denies(&mut rep, &b_cap, &o_cap, &cfg).await;
        check_cross_tier_always_denies(&mut rep, &b_aunsat, &o_aunsat, &cfg).await;

        let f7_pack = SummaryCoveragePack::build(
            &mut rep,
            b_f7_ceil.clone(),
            &sa_bud,
            None,
            &cfg,
            true,
            "F7 template ceil",
        )
        .await;
        f7_packs.push(f7_pack);

        let prov_all_str = r#"{"availableProviders":{"Pure::AllStr":{"argumentTypes":[{"paramType":"string"}],"outputType":{"paramType":"bool"},"implementation":{"kind":"rhai","script":"fn evaluate(s) { s.len() >= 0 && (s.contains(\"a\") || s.starts_with(\"中\") || s.ends_with(\"😀\")) }"}}}}"#;
        let all_str_src = r#"
            permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
            when { Pure::AllStr(context.input.prompt) == true };
        "#;
        let b_all_str = compile_inline(
            RHAI_PURE_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            all_str_src,
            Some(prov_all_str),
            &cfg,
        );
        rep.record_template_bundle(&b_all_str);
        let boundary_cases = [
            ("ascii_65536_ok", "a".repeat(65_536)),
            ("ascii_65537_ok", "a".repeat(65_537)),
            ("cjk_21845_65535b_ok", "中".repeat(21_845)),
            ("cjk_21846_65538b_ok", "中".repeat(21_846)),
            ("emoji_16384_65536b_ok", "😀".repeat(16_384)),
            ("emoji_16385_65540b_ok", "😀".repeat(16_385)),
        ];
        for (tag, payload) in boundary_cases {
            let ev = make_check_ev(1, 0, payload);
            let out = replay_side(b_sallow.lowered(), std::slice::from_ref(&ev), false, &cfg)
                .expect("rhai str-method 原生重放");
            assert_eq!(out.decision, DecisionKind::Allow, "{tag} s.len() 裁决不符");
            assert!(
                out.errors.is_empty(),
                "{tag} s.len() 意外报错: {:?}",
                out.errors
            );
            let all_out = replay_side(b_all_str.lowered(), std::slice::from_ref(&ev), false, &cfg)
                .expect("all_str 原生重放");
            assert_eq!(
                all_out.decision,
                DecisionKind::Allow,
                "{tag} all_str 裁决不符"
            );
            assert!(
                all_out.errors.is_empty(),
                "{tag} all_str 意外报错: {:?}",
                all_out.errors
            );
            let deny_out = replay_side(b_sdeny.lowered(), std::slice::from_ref(&ev), false, &cfg)
                .expect("sdeny 重放");
            assert_eq!(deny_out.decision, DecisionKind::Deny, "{tag} sdeny 恒拒绝");
        }

        // 裸作用域实体对抗与 RequestDomain 域收窄门禁
        let bare_schema = r#"
            namespace Rhai {
                entity User = { clearance: Long };
                entity Doc;
                action "Read" appliesTo { principal: [User], resource: [Doc], context: { input: {} } };
            }
        "#;
        let bare_old_src = r#"
            forbid(principal is Rhai::User, action == Rhai::Action::"Read", resource is Rhai::Doc)
            when { principal.clearance > 5 };
            permit(principal is Rhai::User, action == Rhai::Action::"Read", resource is Rhai::Doc);
        "#;
        let bare_new_src = r#"
            permit(principal is Rhai::User, action == Rhai::Action::"Read", resource is Rhai::Doc)
            when { principal.clearance <= 5 };
        "#;
        let req_raw_cfg = AnalysisConfig {
            domain: QueryDomain::RequestDomain,
            decision_mode: DecisionMode::CedarRaw,
            ..fuzz_config()
        };
        let b_bare_old = compile_inline(
            bare_schema,
            UNPINNED_NOTICE_EVENTS,
            bare_old_src,
            None,
            &req_raw_cfg,
        );
        let b_bare_new = compile_inline(
            bare_schema,
            UNPINNED_NOTICE_EVENTS,
            bare_new_src,
            None,
            &req_raw_cfg,
        );
        rep.record_template_bundle(&b_bare_old);
        rep.record_template_bundle(&b_bare_new);
        let bare_eq = check_equivalent(
            &b_bare_new,
            &b_bare_old,
            DeploymentSchedule::ColdStart,
            &req_raw_cfg,
        )
        .await
        .expect("RequestDomain eq");
        rep.record_executed_comparison(&bare_eq);
        assert_comparison_contract(&bare_eq, "RequestDomain bare scope");
        assert!(
            !bare_eq.passed && bare_eq.inconclusive,
            "RequestDomain 收窄至 TypedImageDomain 后严禁置 passed=true: {bare_eq}"
        );
        assert!(bare_eq.env_outcomes.iter().any(|e| matches!(
            &e.outcome,
            CheckOutcome::Proved { scope } if scope.is_domain_narrowed()
        )));
        let bare_ev = Event::builder_for(&["Rhai", "Action"], "Read", "request")
            .timestamp(1)
            .principal_for("Rhai::User", "bare_user")
            .resource_for("Rhai::Doc", "doc1")
            .request_context_field("input", Value::Object(BTreeMap::new()))
            .logged_field("input", Value::Object(BTreeMap::new()))
            .build();
        let old_raw_d = replay_side(
            b_bare_old.lowered(),
            std::slice::from_ref(&bare_ev),
            false,
            &req_raw_cfg,
        )
        .expect("bare old raw")
        .decision;
        let new_raw_d = replay_side(
            b_bare_new.lowered(),
            std::slice::from_ref(&bare_ev),
            false,
            &req_raw_cfg,
        )
        .expect("bare new raw")
        .decision;
        assert_eq!(old_raw_d, DecisionKind::Allow);
        assert_eq!(new_raw_d, DecisionKind::Deny);
        let old_strict_d = replay_side(
            b_bare_old.lowered(),
            std::slice::from_ref(&bare_ev),
            false,
            &cfg,
        )
        .expect("bare old strict")
        .decision;
        assert_eq!(old_strict_d, DecisionKind::Deny);
    }

    // 分层随机 PureCompiledSmt Rhai 策略生成器（含可导出 Cedar ceiling 子集 + ExactKnown 蕴含对）
    let mut rng = Rng(opts.seed);
    let mut rand_f7_unsat: Vec<CompiledDogwoodBundle> = Vec::new();
    let mut rand_f7_pairs: Vec<(CompiledDogwoodBundle, CompiledDogwoodBundle)> = Vec::new();
    for ridx in 0..opts.random_policies {
        if ridx % 2 == 0 {
            let lo = (rng.below(3) as i64) * 10;
            let mid = lo + 30 + (rng.below(3) as i64) * 15;
            let hi = mid + 40 + (rng.below(3) as i64) * 20;
            let min_len = 4 + rng.below(3) as i64;
            let max_len = 24 + (rng.below(4) as i64) * 12;
            let r_ceil_src = format!(
                r#"
                permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
                when {{ context.input.x >= {lo} && context.input.x <= {hi} && Pure::AlertLen(context.input.prompt) >= {min_len} && Pure::AlertLen(context.input.prompt) <= {max_len} }};
                forbid(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
                when {{ context.input.x >= {mid} }};
                "#
            );
            let r_loose_src = format!(
                r#"
                permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
                when {{ context.input.x >= {lo} && context.input.x < {mid} && Pure::AlertLen(context.input.prompt) >= {min_len} }};
                "#
            );
            let br = compile_inline(
                RHAI_PURE_SCHEMA,
                UNPINNED_NOTICE_EVENTS,
                &r_ceil_src,
                Some(prov_alert),
                &cfg,
            );
            let br_loose = compile_inline(
                RHAI_PURE_SCHEMA,
                UNPINNED_NOTICE_EVENTS,
                &r_loose_src,
                Some(prov_alert),
                &cfg,
            );
            rep.record_random_bundle(&br);
            rep.record_random_bundle(&br_loose);
            let (o_r, r_imp) = tokio::join!(
                check_always_denies(&br, &cfg),
                check_implies(&br, &br_loose, DeploymentSchedule::ColdStart, &cfg),
            );
            let o_r = o_r.expect("F7 rand rhai sat");
            let r_imp = r_imp.expect("F7 rand rhai implies");
            rep.solver_invocations += 1;
            rep.record_executed_outcome(&o_r);
            rep.record_executed_comparison(&r_imp);
            match &o_r {
                CheckOutcome::Counterexample { witness } => {
                    check_witness_recorded(&mut rep, witness, &[(br.lowered(), false)], &cfg);
                }
                other => panic!("F7 随机可导出红线策略应可满足: {other:?}"),
            }
            assert_comparison_contract(&r_imp, "F7 rand rhai implies");
            assert!(r_imp.passed, "F7 随机纯 Rhai 策略紧缩须无界成立: {r_imp}");
            assert!(
                r_imp.env_outcomes.iter().any(|e| matches!(
                    &e.outcome,
                    CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown
                )),
                "F7 随机纯 Rhai 紧缩须以 ExactKnown 实际证毕: {r_imp:?}"
            );
            if ridx == 0 {
                let r_pack = SummaryCoveragePack::build(
                    &mut rep,
                    br.clone(),
                    &sa_bud,
                    None,
                    &cfg,
                    true,
                    "F7 rand ceil",
                )
                .await;
                f7_packs.push(r_pack);
            }
            rand_f7_pairs.push((br, br_loose));
        } else {
            let a = 2 + rng.below(7) as i64;
            let b = 10 + rng.below(20) as i64;
            let cap = a.max(b) + 5 + rng.below(10) as i64;
            let prov_rnd = format!(
                r#"{{"availableProviders":{{"Pure::RndCap":{{"argumentTypes":[{{"paramType":"integer"}}],"outputType":{{"paramType":"integer"}},"implementation":{{"kind":"rhai","script":"fn evaluate(x) {{ if x > 0 {{ {a} }} else {{ {b} }} }}"}}}}}}}}"#
            );
            let ru_src = format!(
                r#"
                permit(principal is Rhai::Agent, action == Rhai::Action::"Check", resource is Rhai::Gateway)
                when {{ Pure::RndCap(context.input.x) >= {cap} }};
                "#
            );
            let bru = compile_inline(
                RHAI_PURE_SCHEMA,
                UNPINNED_NOTICE_EVENTS,
                &ru_src,
                Some(&prov_rnd),
                &cfg,
            );
            rep.record_random_bundle(&bru);
            let o_u = check_always_denies(&bru, &cfg)
                .await
                .expect("F7 rand cap unsat");
            rep.solver_invocations += 1;
            rep.record_executed_outcome(&o_u);
            assert!(
                matches!(&o_u, CheckOutcome::Proved { scope } if scope.provider_tier == ProviderModelTier::ExactKnown),
                "F7 随机纯 Rhai 算术上界须以 ExactKnown 证毕: {o_u:?}"
            );
            rand_f7_unsat.push(bru);
        }
    }

    // 随机迹压测（含 i64 极值、0、短/多字节/超 65536B 字符串 + F7 摘要覆盖与红线精度核验）
    let long_ascii = "a".repeat(65_537);
    let long_cjk = "中".repeat(21_846);
    const XS: [i64; 12] = [
        i64::MIN,
        i64::MIN + 1,
        -100,
        -1,
        0,
        1,
        15,
        42,
        65,
        100,
        i64::MAX - 1,
        i64::MAX,
    ];
    const PROMPTS: [&str; 6] = ["", "ok", "ALERT", "prefix-ALERT-中文", "中中中", "SAFE"];
    for t in 0..opts.traces {
        let len = rng.range_usize(1, 5);
        let mut evs = Vec::with_capacity(len);
        for s in 0..len {
            let x = *rng.pick(&XS);
            let prompt = if t % 200 == 0 && s == 0 {
                long_cjk.clone()
            } else if t % 200 == 100 && s == 0 {
                long_ascii.clone()
            } else {
                (*rng.pick(&PROMPTS)).to_string()
            };
            evs.push(make_check_ev((t * 10 + s) as i64, x, prompt));
        }
        rep.traces += 1;
        rep.submitted_events += evs.len();
        for r in submit_all_steps(&mut rep, b_cap.lowered(), &evs, false, &cfg)
            .into_iter()
            .flatten()
        {
            if r.0 != DecisionKind::Deny {
                rep.soundness_mismatches += 1;
            }
        }
        for r in submit_all_steps(&mut rep, b_sdiv.lowered(), &evs, false, &cfg)
            .into_iter()
            .flatten()
        {
            if r.0 != DecisionKind::Deny || !r.1.is_empty() {
                rep.soundness_mismatches += 1;
            }
        }
        for r in submit_all_steps(&mut rep, b_aunsat.lowered(), &evs, false, &cfg)
            .into_iter()
            .flatten()
        {
            if r.0 != DecisionKind::Deny {
                rep.soundness_mismatches += 1;
            }
        }
        for r in submit_all_steps(&mut rep, b_sdeny.lowered(), &evs, false, &cfg)
            .into_iter()
            .flatten()
        {
            if r.0 != DecisionKind::Deny {
                rep.soundness_mismatches += 1;
            }
        }
        if !rand_f7_unsat.is_empty() {
            let bru = &rand_f7_unsat[t % rand_f7_unsat.len()];
            for r in submit_all_steps(&mut rep, bru.lowered(), &evs, false, &cfg)
                .into_iter()
                .flatten()
            {
                if r.0 != DecisionKind::Deny {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        if !rand_f7_pairs.is_empty() {
            let (br, br_l) = &rand_f7_pairs[t % rand_f7_pairs.len()];
            let rt = submit_all_steps(&mut rep, br.lowered(), &evs, false, &cfg);
            let rl = submit_all_steps(&mut rep, br_l.lowered(), &evs, false, &cfg);
            for i in 0..evs.len() {
                if let (Some((dt, _)), Some((dl, _))) = (&rt[i], &rl[i])
                    && *dt == DecisionKind::Allow
                    && *dl != DecisionKind::Allow
                {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        for pack in &f7_packs {
            pack.verify_trace(&mut rep, &evs, false, &cfg);
        }
    }
    assert!(
        rep.per_route_hits
            .get("PureCompiledSmt")
            .copied()
            .unwrap_or(0)
            > 0,
        "F7 PureCompiledSmt 实际执行命中数必须 > 0"
    );
    rep.finalize_metrics();
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

const HIER_SCHEMA: &str = r#"
namespace Hier {
    entity Org;
    entity Team in [Org];
    entity User in [Team];
    entity Role enum ["admin", "ops", "viewer"];
    entity Resource;
    action "Ping" appliesTo {
        principal: [User],
        resource: [Resource],
        context: { input: { tag: Long } },
    };
    action "Go" appliesTo {
        principal: [User],
        resource: [Resource],
        context: { input: { role: Role, tag: Long, amount: Long } },
    };
}
"#;

async fn run_f8_hierarchy_enum_live_update_neg_ts_let(opts: FamilyRunOpts) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F8".into(),
        name: "实体层级 in + 封闭 enum + LiveUpdate{1..=4} + 负 i64 时间戳 + 多叶 let".into(),
        ..FamilyReport::default()
    };
    let cfg = fuzz_config();

    let h_tight_src = r#"
        permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
        when {
            principal in Hier::Team::"core"
            && principal in Hier::Org::"acme"
            && context.input.role == Hier::Role::"admin"
            && context.input.amount <= 500
        }
        when temporal { formerly within 60s Hier::Action::"Ping"::notice{} };
    "#;
    let h_loose_src = r#"
        permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
        when {
            principal in Hier::Org::"acme"
            && (context.input.role == Hier::Role::"admin" || context.input.role == Hier::Role::"ops")
        }
        when temporal { formerly within 120s Hier::Action::"Ping"::notice{} };
    "#;
    let enum_unsat_src = r#"
        permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource);
        forbid(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
        when {
            context.input.role == Hier::Role::"admin"
            || context.input.role == Hier::Role::"ops"
            || context.input.role == Hier::Role::"viewer"
        };
    "#;
    let multi_let_src = r#"
        permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
        when temporal { exists (x: Long). (x == 1 && formerly within 1h Hier::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 2 && formerly within 1h Hier::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 3 && formerly within 1h Hier::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 4 && formerly within 1h Hier::Action::"Ping"::notice{ input.tag: x }) }
        when temporal { exists (x: Long). (x == 5 && formerly within 1h Hier::Action::"Ping"::notice{ input.tag: x }) };
    "#;
    let lu_deny_src = r#"
        forbid(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource);
    "#;
    let lu_allow_src = r#"
        permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource);
    "#;
    let b_ht = compile_inline(HIER_SCHEMA, UNPINNED_NOTICE_EVENTS, h_tight_src, None, &cfg);
    let b_hl = compile_inline(HIER_SCHEMA, UNPINNED_NOTICE_EVENTS, h_loose_src, None, &cfg);
    let b_eu = compile_inline(
        HIER_SCHEMA,
        UNPINNED_NOTICE_EVENTS,
        enum_unsat_src,
        None,
        &cfg,
    );
    for b in [&b_ht, &b_hl, &b_eu] {
        rep.record_template_bundle(b);
    }
    let lu_pairs: Vec<usize> = (1usize..=opts.max_switch_at.max(1)).collect();
    let sa_bud = AccessSummaryBudget {
        max_dims: 6,
        max_queries: 64,
        ..AccessSummaryBudget::default()
    };

    let mut f8_packs: Vec<SummaryCoveragePack> = Vec::new();
    if opts.run_template_smt {
        let (r_himp, r_eu) = tokio::join!(
            check_implies(&b_ht, &b_hl, DeploymentSchedule::ColdStart, &cfg),
            check_always_denies(&b_eu, &cfg),
        );
        let r_himp = r_himp.expect("F8 hierarchy imp");
        let r_eu = r_eu.expect("F8 enum unsat");
        rep.record_executed_comparison(&r_himp);
        rep.solver_invocations += 1;
        rep.record_executed_outcome(&r_eu);
        assert!(
            r_himp.passed,
            "F8 层级 + enum 紧策略须无界蕴含宽策略: {r_himp}"
        );
        assert!(matches!(
            r_eu,
            CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof()
        ));

        let b_let = compile_inline(
            HIER_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            multi_let_src,
            None,
            &cfg,
        );
        rep.record_template_bundle(&b_let);
        let o_let = check_always_denies(&b_let, &cfg)
            .await
            .expect("F8 multi-let");
        rep.solver_invocations += 1;
        rep.record_executed_outcome(&o_let);
        match &o_let {
            CheckOutcome::Counterexample { witness } => {
                assert!(
                    witness.events.len() >= 6,
                    "5 个互异 tag 至少需 6 个事件: len={}",
                    witness.events.len()
                );
                check_witness_recorded(&mut rep, witness, &[(b_let.lowered(), false)], &cfg);
            }
            other => panic!("5 叶 let 绑定策略必须可满足，禁止伪 Proved: {other:?}"),
        }
        check_cross_tier_always_denies(&mut rep, &b_let, &o_let, &cfg).await;

        let b_deny = compile_inline(HIER_SCHEMA, UNPINNED_NOTICE_EVENTS, lu_deny_src, None, &cfg);
        let b_allow = compile_inline(
            HIER_SCHEMA,
            UNPINNED_NOTICE_EVENTS,
            lu_allow_src,
            None,
            &cfg,
        );
        rep.record_template_bundle(&b_deny);
        rep.record_template_bundle(&b_allow);
        for &switch_at in &lu_pairs {
            let sched = DeploymentSchedule::LiveUpdate { switch_at };
            let lcfg = AnalysisConfig {
                max_history_k: switch_at + 2,
                ..fuzz_config()
            };
            let (r_tight, r_loosen, r_disj) = tokio::join!(
                check_implies(&b_ht, &b_hl, sched, &lcfg),
                check_implies(&b_allow, &b_deny, sched, &lcfg),
                check_disjoint(&b_deny, &b_allow, sched, &lcfg),
            );
            let r_tight = r_tight.expect("F8 lu tight");
            let r_loosen = r_loosen.expect("F8 lu loosen");
            let r_disj = r_disj.expect("F8 lu disj");
            rep.record_executed_comparison(&r_tight);
            rep.record_executed_comparison(&r_loosen);
            rep.record_executed_comparison(&r_disj);
            assert_comparison_contract(&r_tight, "F8 LiveUpdate tight => loose");
            assert!(
                r_tight.all_proved_allowing_bounded(),
                "F8 LiveUpdate switch_at={switch_at} 紧缩应成立: {r_tight}"
            );
            assert!(!r_loosen.passed);
            for e in &r_loosen.env_outcomes {
                if let CheckOutcome::Counterexample { witness } = &e.outcome {
                    assert!(
                        witness.events.len() > switch_at,
                        "LiveUpdate switch_at={switch_at} 出现短迹提前切换 len={}",
                        witness.events.len()
                    );
                    rep.counterexamples_detected += 1;
                    rep.verified_witnesses_checked += 1;
                    if !verify_live_update_witness(
                        witness,
                        b_allow.lowered(),
                        b_deny.lowered(),
                        false,
                        switch_at,
                        &lcfg,
                    ) {
                        rep.unreproducible_witnesses += 1;
                    }
                }
            }
            assert!(
                !r_disj.passed,
                "LiveUpdate switch_at={switch_at} 切换前 old 放行，Disjoint 不可为 passed=true: {r_disj}"
            );
            for e in &r_disj.env_outcomes {
                if let CheckOutcome::Counterexample { witness } = &e.outcome {
                    rep.counterexamples_detected += 1;
                    rep.verified_witnesses_checked += 1;
                    if !verify_live_update_witness(
                        witness,
                        b_deny.lowered(),
                        b_allow.lowered(),
                        false,
                        switch_at,
                        &lcfg,
                    ) {
                        rep.unreproducible_witnesses += 1;
                    }
                }
            }
        }

        let hl_pack = SummaryCoveragePack::build(
            &mut rep,
            b_hl.clone(),
            &sa_bud,
            None,
            &cfg,
            false,
            "F8 template b_hl",
        )
        .await;
        f8_packs.push(hl_pack);
    }

    // 分层随机策略生成器：层级 + 封闭 enum + LiveUpdate
    let mut rng = Rng(opts.seed);
    let mut rand_f8_pairs: Vec<(CompiledDogwoodBundle, CompiledDogwoodBundle, usize)> = Vec::new();
    for ridx in 0..opts.random_policies {
        let amt_lo = 100 + (rng.below(4) as i64) * 100;
        let amt_hi = amt_lo + 200 + (rng.below(4) as i64) * 100;
        let w_t = 30 + rng.below(4) * 15;
        let w_l = w_t + 60 + rng.below(3) * 30;
        let role = *rng.pick(&["admin", "ops"]);
        let team = *rng.pick(&["core", "sec"]);
        let sw = lu_pairs[ridx % lu_pairs.len()];
        let rt_src = format!(
            r#"
            permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
            when {{
                principal in Hier::Team::"{team}"
                && principal in Hier::Org::"acme"
                && context.input.role == Hier::Role::"{role}"
                && context.input.amount <= {amt_lo}
            }}
            when temporal {{ formerly within {w_t}s Hier::Action::"Ping"::notice{{}} }};
            "#
        );
        let rl_src = format!(
            r#"
            permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
            when {{
                principal in Hier::Org::"acme"
                && (context.input.role == Hier::Role::"admin" || context.input.role == Hier::Role::"ops")
                && context.input.amount <= {amt_hi}
            }}
            when temporal {{ formerly within {w_l}s Hier::Action::"Ping"::notice{{}} }};
            "#
        );
        let reu_src = format!(
            r#"
            permit(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
            when {{ context.input.amount <= {amt_hi} }};
            forbid(principal is Hier::User, action == Hier::Action::"Go", resource is Hier::Resource)
            when {{
                context.input.role == Hier::Role::"admin"
                || context.input.role == Hier::Role::"ops"
                || context.input.role == Hier::Role::"viewer"
            }};
            "#
        );
        let lcfg = AnalysisConfig {
            max_history_k: sw + 2,
            ..fuzz_config()
        };
        let brt = compile_inline(HIER_SCHEMA, UNPINNED_NOTICE_EVENTS, &rt_src, None, &lcfg);
        let brl = compile_inline(HIER_SCHEMA, UNPINNED_NOTICE_EVENTS, &rl_src, None, &lcfg);
        let breu = compile_inline(HIER_SCHEMA, UNPINNED_NOTICE_EVENTS, &reu_src, None, &cfg);
        rep.record_random_bundle(&brt);
        rep.record_random_bundle(&brl);
        rep.record_random_bundle(&breu);
        let (r_lu, r_eu) = tokio::join!(
            check_implies(
                &brt,
                &brl,
                DeploymentSchedule::LiveUpdate { switch_at: sw },
                &lcfg
            ),
            check_always_denies(&breu, &cfg),
        );
        let r_lu = r_lu.expect("F8 rand LU implies");
        let r_eu = r_eu.expect("F8 rand enum unsat");
        rep.record_executed_comparison(&r_lu);
        rep.solver_invocations += 1;
        rep.record_executed_outcome(&r_eu);
        assert_comparison_contract(&r_lu, "F8 rand LU implies");
        assert!(r_lu.all_proved_allowing_bounded());
        assert!(matches!(
            r_eu,
            CheckOutcome::Proved { scope } if scope.is_unbounded_global_proof()
        ));
        if ridx == 0 {
            let r_pack = SummaryCoveragePack::build(
                &mut rep,
                brl.clone(),
                &sa_bud,
                None,
                &cfg,
                false,
                "F8 rand brl",
            )
            .await;
            f8_packs.push(r_pack);
        }
        rand_f8_pairs.push((brt, brl, sw));
    }

    const ROLES: [&str; 3] = ["admin", "ops", "viewer"];
    const TEAMS: [(&str, &str); 3] = [("core", "acme"), ("sec", "acme"), ("ext", "other")];
    for t in 0..opts.traces {
        let len = rng.range_usize(1, 10);
        let mut evs = Vec::with_capacity(len);
        let mut ts = if t % 2 == 0 {
            -(rng.below(50_000) as i64) - 10
        } else {
            -(rng.below(150) as i64)
        };
        for idx in 0..len {
            if idx > 0 {
                ts += *rng.pick(&[0i64, 1, 15, 59, 60, 61, 119, 120, 121]);
            }
            let u = *rng.pick(&PRINCIPALS);
            let (team, org) = *rng.pick(&TEAMS);
            let role = *rng.pick(&ROLES);
            let tag = rng.range_usize(1, 6) as i64;
            let amt = *rng.pick(&AMOUNTS);
            let is_ping = idx + 1 < len && rng.below(2) == 0;
            let (act, kind, inp) = if is_ping {
                (
                    "Ping",
                    "notice",
                    Value::Object(BTreeMap::from([("tag".into(), Value::Int(tag))])),
                )
            } else {
                (
                    "Go",
                    "request",
                    Value::Object(BTreeMap::from([
                        (
                            "role".into(),
                            Value::Entity {
                                ty: "Hier::Role".into(),
                                id: role.into(),
                            },
                        ),
                        ("tag".into(), Value::Int(tag)),
                        ("amount".into(), Value::Int(amt)),
                    ])),
                )
            };
            let mut b = Event::builder_for(&["Hier", "Action"], act, kind)
                .timestamp(ts)
                .principal_for("Hier::User", u)
                .resource_for("Hier::Resource", "r0")
                .entity_for("Hier::Org", org, std::iter::empty::<(&str, Value)>())
                .entity_for("Hier::Team", team, std::iter::empty::<(&str, Value)>())
                .parents_for("Hier::Team", team, [("Hier::Org", org)])
                .entity_for("Hier::User", u, std::iter::empty::<(&str, Value)>())
                .parents_for("Hier::User", u, [("Hier::Team", team)])
                .logged_field("input", inp.clone());
            if kind == "request" {
                b = b.request_context_field("input", inp);
            }
            evs.push(b.build());
        }
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let st = submit_all_steps(&mut rep, b_ht.lowered(), &evs, false, &cfg);
        let sl = submit_all_steps(&mut rep, b_hl.lowered(), &evs, false, &cfg);
        let se = submit_all_steps(&mut rep, b_eu.lowered(), &evs, false, &cfg);
        let sw = lu_pairs[t % lu_pairs.len()];
        let slu = submit_live_update_steps(
            &mut rep,
            b_ht.lowered(),
            b_hl.lowered(),
            sw,
            &evs,
            false,
            &cfg,
        );
        for i in 0..evs.len() {
            if matches!(se[i], Some((DecisionKind::Allow, _))) {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dt, _)), Some((dl, _))) = (&st[i], &sl[i])
                && *dt == DecisionKind::Allow
                && *dl != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dlu, _)), Some((dl, _))) = (&slu[i], &sl[i]) {
                if i < sw && dlu != dl {
                    rep.soundness_mismatches += 1;
                }
                if *dlu == DecisionKind::Allow && *dl != DecisionKind::Allow {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        if !rand_f8_pairs.is_empty() {
            let (rbt, rbl, rsw) = &rand_f8_pairs[t % rand_f8_pairs.len()];
            let r_lu = submit_live_update_steps(
                &mut rep,
                rbt.lowered(),
                rbl.lowered(),
                *rsw,
                &evs,
                false,
                &cfg,
            );
            let r_base = submit_all_steps(&mut rep, rbl.lowered(), &evs, false, &cfg);
            for i in 0..evs.len() {
                if let (Some((dlu, _)), Some((dl, _))) = (&r_lu[i], &r_base[i]) {
                    if i < *rsw && dlu != dl {
                        rep.soundness_mismatches += 1;
                    }
                    if *dlu == DecisionKind::Allow && *dl != DecisionKind::Allow {
                        rep.soundness_mismatches += 1;
                    }
                }
            }
        }
        for pack in &f8_packs {
            pack.verify_trace(&mut rep, &evs, false, &cfg);
        }
    }
    assert!(
        rep.per_route_hits.get("LiveUpdate").copied().unwrap_or(0) > 0,
        "F8 LiveUpdate 实际执行命中数必须 > 0"
    );
    rep.finalize_metrics();
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

/// F9：Strict-tick 单位密度地平线路由（`HorizonDensityBounded`）专项族群。
///
/// 在 `ClockDiscipline::StrictTicks` 与 `max_history_k = 4` 下构造跨事件 `exists` 绑定 + `since`
/// 策略（绕开 `FlatMultiplicity`、`BapaDistinct`、`SmallTraceMem0` 与 `PropositionalClockMonitor`），
/// 验证 `max_horizon <= max_history_k` 时命中无界 `HorizonDensityBounded`、`max_horizon > max_history_k`
/// 时诚实回退 `Tier3BoundedK`，并导出静态 Cedar 红线统计过近似额外放行率。
async fn run_f9_strict_tick_horizon_density(opts: FamilyRunOpts) -> FamilyReport {
    let t0 = Instant::now();
    let mut rep = FamilyReport {
        id: "F9".into(),
        name: "Strict-tick density (HorizonDensityBounded) + 跨事件 exists/since + 红线精度".into(),
        ..FamilyReport::default()
    };
    let hd_cfg = AnalysisConfig {
        clock: ClockDiscipline::StrictTicks,
        max_history_k: 4,
        ..fuzz_config()
    };

    let hd_tight_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { (context.input.tier == "gold" || context.input.tier == "silver") && context.input.amount < 1000 }
        when temporal {
            exists (u: String). (
                formerly within 3s Fuzz::Action::"Approve"::notice{ input.user: u }
                && context.input.user == u
                && (!Fuzz::Action::"Revoke"::notice{ input.user: u }
                    since within 3s Fuzz::Action::"Approve"::notice{ input.user: u })
            )
        };
        forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { context.input.amount >= 500 };
    "#;
    let hd_loose_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when { (context.input.tier == "gold" || context.input.tier == "silver") && context.input.amount < 1000 }
        when temporal {
            exists (u: String). (
                formerly within 4s Fuzz::Action::"Approve"::notice{ input.user: u }
                && context.input.user == u
                && (!Fuzz::Action::"Revoke"::notice{ input.user: u }
                    since within 4s Fuzz::Action::"Approve"::notice{ input.user: u })
            )
        };
    "#;
    let hd_unsat_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (u: String). (
                (!Fuzz::Action::"Revoke"::notice{ input.user: u }
                    since within 3s Fuzz::Action::"Approve"::notice{ input.user: u })
                && !(formerly within 4s Fuzz::Action::"Approve"::notice{ input.user: u })
            )
        };
    "#;
    let hd_exceed_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (u: String). (
                formerly within 8s Fuzz::Action::"Approve"::notice{ input.user: u }
                && context.input.user == u
                && (!Fuzz::Action::"Revoke"::notice{ input.user: u }
                    since within 8s Fuzz::Action::"Approve"::notice{ input.user: u })
            )
        };
    "#;
    let hd_exceed_loose_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (u: String). (
                formerly within 10s Fuzz::Action::"Approve"::notice{ input.user: u }
                && context.input.user == u
                && (!Fuzz::Action::"Revoke"::notice{ input.user: u }
                    since within 10s Fuzz::Action::"Approve"::notice{ input.user: u })
            )
        };
    "#;
    let hd_exceed_unsat_src = r#"
        permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
        when temporal {
            exists (u: String). (
                (!Fuzz::Action::"Revoke"::notice{ input.user: u }
                    since within 8s Fuzz::Action::"Approve"::notice{ input.user: u })
                && !(formerly within 10s Fuzz::Action::"Approve"::notice{ input.user: u })
            )
        };
    "#;

    let b_tight = compile_core(hd_tight_src, true, false, &hd_cfg);
    let b_loose = compile_core(hd_loose_src, true, false, &hd_cfg);
    let b_unsat = compile_core(hd_unsat_src, true, false, &hd_cfg);
    let b_exceed = compile_core(hd_exceed_src, true, false, &hd_cfg);
    let b_exceed_loose = compile_core(hd_exceed_loose_src, true, false, &hd_cfg);
    let b_exceed_unsat = compile_core(hd_exceed_unsat_src, true, false, &hd_cfg);
    for b in [
        &b_tight,
        &b_loose,
        &b_unsat,
        &b_exceed,
        &b_exceed_loose,
        &b_exceed_unsat,
    ] {
        rep.record_template_bundle(b);
    }

    let sa_bud = AccessSummaryBudget {
        max_dims: 5,
        max_queries: 64,
        ..AccessSummaryBudget::default()
    };

    let mut hd_packs: Vec<SummaryCoveragePack> = Vec::new();
    if opts.run_template_smt {
        for (label, b) in [
            ("hd_tight", &b_tight),
            ("hd_loose", &b_loose),
            ("hd_unsat", &b_unsat),
        ] {
            let cert = classify_bundle(b, &hd_cfg).expect("F9 classify");
            assert!(
                matches!(
                    cert.fragment,
                    Some(DecidableFragment::HorizonDensityBounded { .. })
                ),
                "F9 {label} 必须命中 HorizonDensityBounded，实际: {cert:?}"
            );
        }
        let cert_exc = classify_bundle(&b_exceed, &hd_cfg).expect("F9 exceed classify");
        assert_eq!(
            cert_exc.tier,
            TierLevel::Tier3BoundedK(4),
            "F9 超过 max_history_k 的地平线必须诚实回退 Tier3BoundedK(4): {cert_exc:?}"
        );

        let (o_unsat, o_sat, o_imp, o_exc_sat, o_exc_imp, o_exc_unsat) = tokio::join!(
            check_always_denies(&b_unsat, &hd_cfg),
            check_always_denies(&b_tight, &hd_cfg),
            check_implies(&b_tight, &b_loose, DeploymentSchedule::ColdStart, &hd_cfg),
            check_always_denies(&b_exceed, &hd_cfg),
            check_implies(
                &b_exceed,
                &b_exceed_loose,
                DeploymentSchedule::ColdStart,
                &hd_cfg
            ),
            check_always_denies(&b_exceed_unsat, &hd_cfg),
        );
        let o_unsat = o_unsat.expect("F9 unsat");
        let o_sat = o_sat.expect("F9 sat");
        let o_imp = o_imp.expect("F9 imp");
        let o_exc_sat = o_exc_sat.expect("F9 exceed sat");
        let o_exc_imp = o_exc_imp.expect("F9 exceed imp");
        let o_exc_unsat = o_exc_unsat.expect("F9 exceed unsat");
        rep.solver_invocations += 4;
        rep.record_executed_outcome(&o_unsat);
        rep.record_executed_outcome(&o_sat);
        rep.record_executed_outcome(&o_exc_sat);
        rep.record_executed_outcome(&o_exc_unsat);
        rep.record_executed_comparison(&o_imp);
        rep.record_executed_comparison(&o_exc_imp);

        match &o_unsat {
            CheckOutcome::Proved { scope } => {
                assert_eq!(scope.tier_used, TierLevel::Tier2ExactDecidable);
                assert!(
                    matches!(
                        scope.bound_certificate,
                        Some(BoundCertificate::HorizonDensity { .. })
                    ),
                    "F9 hd_unsat 须由 HorizonDensity 实际证明: {scope:?}"
                );
                assert!(scope.is_unbounded_global_proof());
            }
            other => panic!("F9 hd_unsat 应产无界 Proved: {other:?}"),
        }
        match &o_sat {
            CheckOutcome::Counterexample { witness } => {
                check_witness_recorded(&mut rep, witness, &[(b_tight.lowered(), false)], &hd_cfg);
            }
            other => panic!("F9 hd_tight 应产 VerifiedReplay: {other:?}"),
        }
        assert_comparison_contract(&o_imp, "F9 tight => loose");
        assert!(
            o_imp.passed,
            "F9 3s => 4s 在 StrictTicks 下须无界成立: {o_imp}"
        );

        // b_exceed 必须实际参与求解（既验证 SAT 重放见证，又验证超界回退 Tier3BoundedK(4) 的有界证明）
        match &o_exc_sat {
            CheckOutcome::Counterexample { witness } => {
                check_witness_recorded(&mut rep, witness, &[(b_exceed.lowered(), false)], &hd_cfg);
            }
            other => panic!("F9 b_exceed 应在 K=4 内产出可重放见证: {other:?}"),
        }
        assert_comparison_contract(&o_exc_imp, "F9 b_exceed => b_exceed_loose");
        assert!(
            !o_exc_imp.passed && o_exc_imp.inconclusive,
            "F9 超地平线 b_exceed 蕴含须诚实回退为有界 inconclusive，禁止置 passed=true: {o_exc_imp}"
        );
        assert!(
            o_exc_imp.env_outcomes.iter().any(|e| matches!(
                &e.outcome,
                CheckOutcome::Proved { scope } if scope.tier_used == TierLevel::Tier3BoundedK(4)
            )),
            "F9 b_exceed 蕴含须实际执行 Tier3BoundedK(4): {o_exc_imp:?}"
        );
        match &o_exc_unsat {
            CheckOutcome::Proved { scope } => {
                assert_eq!(
                    scope.tier_used,
                    TierLevel::Tier3BoundedK(4),
                    "F9 b_exceed_unsat 须实际执行 Tier3BoundedK(4): {scope:?}"
                );
                assert!(!scope.is_unbounded_global_proof());
            }
            other => panic!("F9 b_exceed_unsat 须产出 Tier3BoundedK(4) 有界 Proved: {other:?}"),
        }

        check_cross_tier_always_denies(&mut rep, &b_unsat, &o_unsat, &hd_cfg).await;

        let hd_pack = SummaryCoveragePack::build(
            &mut rep,
            b_tight.clone(),
            &sa_bud,
            None,
            &hd_cfg,
            true,
            "F9 template hd_tight",
        )
        .await;
        hd_packs.push(hd_pack);
    }

    // 分层随机 HorizonDensityBounded 策略 AST 生成器
    let mut rng = Rng(opts.seed);
    let mut rand_hd_pairs: Vec<(CompiledDogwoodBundle, CompiledDogwoodBundle)> = Vec::new();
    let mut rand_hd_unsat: Vec<CompiledDogwoodBundle> = Vec::new();
    for ridx in 0..opts.random_policies {
        let tier = *rng.pick(&["gold", "silver"]);
        let amt_cap = 500 + (rng.below(4) as i64) * 250;
        let forb_cap = 250 + (rng.below(2) as i64) * 250;
        let w_t = 2 + rng.below(2);
        let w_l = (w_t + 1).min(4);
        if ridx % 2 == 0 {
            let rt_src = format!(
                r#"
                permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when {{ context.input.tier == "{tier}" && context.input.amount < {amt_cap} }}
                when temporal {{
                    exists (u: String). (
                        formerly within {w_t}s Fuzz::Action::"Approve"::notice{{ input.user: u }}
                        && context.input.user == u
                        && (!Fuzz::Action::"Revoke"::notice{{ input.user: u }}
                            since within {w_t}s Fuzz::Action::"Approve"::notice{{ input.user: u }})
                    )
                }};
                forbid(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when {{ context.input.amount >= {forb_cap} }};
                "#
            );
            let rl_src = format!(
                r#"
                permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when {{ context.input.tier == "{tier}" && context.input.amount < {amt_cap} }}
                when temporal {{
                    exists (u: String). (
                        formerly within {w_l}s Fuzz::Action::"Approve"::notice{{ input.user: u }}
                        && context.input.user == u
                        && (!Fuzz::Action::"Revoke"::notice{{ input.user: u }}
                            since within {w_l}s Fuzz::Action::"Approve"::notice{{ input.user: u }})
                    )
                }};
                "#
            );
            let brt = compile_core(&rt_src, true, false, &hd_cfg);
            let brl = compile_core(&rl_src, true, false, &hd_cfg);
            rep.record_random_bundle(&brt);
            rep.record_random_bundle(&brl);
            let cert = classify_bundle(&brt, &hd_cfg).expect("F9 rand HD classify");
            assert!(
                matches!(
                    cert.fragment,
                    Some(DecidableFragment::HorizonDensityBounded { .. })
                ),
                "F9 随机策略须命中 HorizonDensityBounded: {cert:?}"
            );
            let r_imp = check_implies(&brt, &brl, DeploymentSchedule::ColdStart, &hd_cfg)
                .await
                .expect("F9 rand HD implies");
            rep.record_executed_comparison(&r_imp);
            assert_comparison_contract(&r_imp, "F9 rand HD implies");
            assert!(
                r_imp.passed,
                "F9 随机 Strict-tick 密度紧缩须无界成立: {r_imp}"
            );
            assert!(
                r_imp.env_outcomes.iter().any(|e| matches!(
                    &e.outcome,
                    CheckOutcome::Proved { scope }
                        if matches!(scope.bound_certificate, Some(BoundCertificate::HorizonDensity { .. }))
                )),
                "F9 随机紧缩须由 HorizonDensity 实际执行证毕: {r_imp:?}"
            );
            if ridx == 0 {
                let r_pack = SummaryCoveragePack::build(
                    &mut rep,
                    brt.clone(),
                    &sa_bud,
                    None,
                    &hd_cfg,
                    true,
                    "F9 rand HD",
                )
                .await;
                hd_packs.push(r_pack);
            }
            rand_hd_pairs.push((brt, brl));
        } else {
            let ru_src = format!(
                r#"
                permit(principal is Fuzz::Agent, action == Fuzz::Action::"Transfer", resource is Fuzz::Account)
                when {{ context.input.tier == "{tier}" }}
                when temporal {{
                    exists (u: String). (
                        (!Fuzz::Action::"Revoke"::notice{{ input.user: u }}
                            since within {w_t}s Fuzz::Action::"Approve"::notice{{ input.user: u }})
                        && !(formerly within {w_l}s Fuzz::Action::"Approve"::notice{{ input.user: u }})
                    )
                }};
                "#
            );
            let bru = compile_core(&ru_src, true, false, &hd_cfg);
            rep.record_random_bundle(&bru);
            let cert = classify_bundle(&bru, &hd_cfg).expect("F9 rand HD unsat classify");
            assert!(
                matches!(
                    cert.fragment,
                    Some(DecidableFragment::HorizonDensityBounded { .. })
                ),
                "F9 随机矛盾策略须命中 HorizonDensityBounded: {cert:?}"
            );
            let o_u = check_always_denies(&bru, &hd_cfg)
                .await
                .expect("F9 rand HD unsat");
            rep.solver_invocations += 1;
            rep.record_executed_outcome(&o_u);
            assert!(
                matches!(
                    &o_u,
                    CheckOutcome::Proved { scope }
                        if scope.is_unbounded_global_proof()
                            && matches!(
                                scope.bound_certificate,
                                Some(BoundCertificate::HorizonDensity { .. })
                            )
                ),
                "F9 随机 Strict-tick 矛盾策略须由 HorizonDensity 无界 Proved: {o_u:?}"
            );
            rand_hd_unsat.push(bru);
        }
    }

    for t in 0..opts.traces {
        let mut evs = gen_core_trace(
            &mut rng,
            TraceGenOpts {
                min_len: 3,
                max_len: 8,
                clock: ClockDiscipline::StrictTicks,
                mirror: MirrorMode::Strict,
                extreme_amounts: false,
                end_action: "Transfer",
                step_span: 2,
                include_scan: false,
            },
        );
        // 混入 25% 满足 StrictTicks 1s 窗口的定向合法迹，确保 F9 摘要覆盖与红线 Allow/Deny 核验充分
        if t % 4 == 0 && evs.len() >= 2 {
            let n = evs.len();
            let base_ts = evs[n - 2].timestamp() + 1;
            let p = *rng.pick(&["alice", "vip"]);
            let tier = *rng.pick(&["gold", "silver"]);
            let r = "acct-a";
            let s = "s0";
            let app_in = Value::Object(BTreeMap::from([
                ("user".into(), Value::String(p.into())),
                ("limit".into(), Value::Int(1000)),
            ]));
            let tx_in = Value::Object(BTreeMap::from([
                ("user".into(), Value::String(p.into())),
                ("amount".into(), Value::Int(100)),
                ("tier".into(), Value::String(tier.into())),
            ]));
            evs[n - 2] = make_core_event(
                base_ts,
                "Approve",
                "notice",
                p,
                p,
                r,
                s,
                app_in,
                None,
                false,
                9500 + t,
            );
            evs[n - 1] = make_core_event(
                base_ts + 1,
                "Transfer",
                "request",
                p,
                p,
                r,
                s,
                tx_in,
                None,
                false,
                9501 + t,
            );
        }
        rep.traces += 1;
        rep.submitted_events += evs.len();
        let st = submit_all_steps(&mut rep, b_tight.lowered(), &evs, false, &hd_cfg);
        let sl = submit_all_steps(&mut rep, b_loose.lowered(), &evs, false, &hd_cfg);
        let su = submit_all_steps(&mut rep, b_unsat.lowered(), &evs, false, &hd_cfg);
        for i in 0..evs.len() {
            if matches!(su[i], Some((DecisionKind::Allow, _))) {
                rep.soundness_mismatches += 1;
            }
            if let (Some((dt, _)), Some((dl, _))) = (&st[i], &sl[i])
                && *dt == DecisionKind::Allow
                && *dl != DecisionKind::Allow
            {
                rep.soundness_mismatches += 1;
            }
        }
        if !rand_hd_pairs.is_empty() {
            let (rbt, rbl) = &rand_hd_pairs[t % rand_hd_pairs.len()];
            let rt = submit_all_steps(&mut rep, rbt.lowered(), &evs, false, &hd_cfg);
            let rl = submit_all_steps(&mut rep, rbl.lowered(), &evs, false, &hd_cfg);
            for i in 0..evs.len() {
                if let (Some((dt, _)), Some((dl, _))) = (&rt[i], &rl[i])
                    && *dt == DecisionKind::Allow
                    && *dl != DecisionKind::Allow
                {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        if !rand_hd_unsat.is_empty() {
            let bru = &rand_hd_unsat[t % rand_hd_unsat.len()];
            for r in submit_all_steps(&mut rep, bru.lowered(), &evs, false, &hd_cfg)
                .into_iter()
                .flatten()
            {
                if r.0 != DecisionKind::Deny {
                    rep.soundness_mismatches += 1;
                }
            }
        }
        for pack in &hd_packs {
            pack.verify_trace(&mut rep, &evs, false, &hd_cfg);
        }
    }
    assert!(
        rep.per_route_hits
            .get("HorizonDensityBounded")
            .copied()
            .unwrap_or(0)
            > 0,
        "F9 HorizonDensityBounded 实际执行命中数必须 > 0"
    );
    rep.finalize_metrics();
    rep.elapsed_ms = t0.elapsed().as_millis() as u64;
    rep
}

// ---------------------------------------------------------------------------
// 第一层：日常快速全片段回归套件（默认 cargo test 执行，F1–F9 全覆盖）
// ---------------------------------------------------------------------------

fn daily_opts(seed: u64) -> FamilyRunOpts {
    FamilyRunOpts {
        seed,
        traces: 60,
        random_policies: 1,
        full_matrix: false,
        max_switch_at: 2,
        run_template_smt: true,
    }
}

fn assert_daily_report_invariants(rep: &FamilyReport) {
    assert_eq!(rep.soundness_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.sa_coverage_misses, 0, "{rep:#?}");
    assert!(
        rep.summary_coverage_checks > 0,
        "{} summary_coverage_checks 须 > 0: {rep:#?}",
        rep.id
    );
    assert_eq!(rep.unreproducible_witnesses, 0, "{rep:#?}");
    assert_eq!(rep.ceiling_soundness_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.cross_tier_failed, 0, "{rep:#?}");
    assert_eq!(rep.cross_tier_inconclusive, 0, "{rep:#?}");
    assert_eq!(rep.cross_tier_mismatches, 0, "{rep:#?}");
    assert_eq!(rep.decision_request_errors, 0, "{rep:#?}");
    assert!(
        rep.ceiling_overapprox_rate.is_some(),
        "{} ceiling_overapprox_rate 不可为 None: {rep:#?}",
        rep.id
    );
    assert!(
        rep.unique_dogwood_deny_events > 0,
        "{} unique_dogwood_deny_events 须 > 0: {rep:#?}",
        rep.id
    );
}

#[tokio::test]
async fn daily_matrix_formerly_clocks_and_mirrors() {
    let rep = run_f1_formerly_clocks_mirrors_and_sa(daily_opts(MASTER_SEED ^ 0xD101)).await;
    assert_daily_report_invariants(&rep);
    assert!(
        rep.per_route_hits
            .get("Tier1AbstractOver")
            .copied()
            .unwrap_or(0)
            > 0,
        "F1 须实际命中 Tier1AbstractOver: {rep:#?}"
    );
    assert!(rep.cond_temporal_coverage_checks > 0, "{rep:#?}");
}

#[tokio::test]
async fn daily_matrix_count_sum_and_engine_modes() {
    let rep = run_f2_tier2_count_sum_partition(daily_opts(MASTER_SEED ^ 0xD102)).await;
    assert_daily_report_invariants(&rep);
}

#[tokio::test]
async fn daily_matrix_previous_since_and_exists_binder() {
    let rep = run_f3_mem0_previous_since_binder(daily_opts(MASTER_SEED ^ 0xD103)).await;
    assert_daily_report_invariants(&rep);
}

#[tokio::test]
async fn daily_matrix_decision_modes_and_rhai_provider() {
    let rep =
        run_f4_decision_mode_decimal_rhai_and_perimeter(daily_opts(MASTER_SEED ^ 0xD104)).await;
    assert_daily_report_invariants(&rep);
}

#[tokio::test]
async fn daily_f5_clock_monitor_and_klru() {
    let rep = run_f5_clock_monitor(daily_opts(MASTER_SEED ^ 0xD105)).await;
    assert_daily_report_invariants(&rep);
}

#[tokio::test]
async fn daily_f6_bapa_distinct_strict_mirror() {
    let rep = run_f6_bapa_distinct_and_strict_mirror(daily_opts(MASTER_SEED ^ 0xD106)).await;
    assert_daily_report_invariants(&rep);
}

#[tokio::test]
async fn daily_f7_pure_rhai_str_cap_and_bare_scope() {
    let rep = run_f7_pure_rhai_and_bare_scope(daily_opts(MASTER_SEED ^ 0xD107)).await;
    assert_daily_report_invariants(&rep);
}

#[tokio::test]
async fn daily_f8_hierarchy_enum_live_update_neg_ts_let() {
    let rep = run_f8_hierarchy_enum_live_update_neg_ts_let(daily_opts(MASTER_SEED ^ 0xD108)).await;
    assert_daily_report_invariants(&rep);
}

#[tokio::test]
async fn daily_f9_strict_tick_horizon_density() {
    let rep = run_f9_strict_tick_horizon_density(daily_opts(MASTER_SEED ^ 0xD109)).await;
    assert_daily_report_invariants(&rep);
}

// ---------------------------------------------------------------------------
// 第二层：发布级多随机种子 >= 100,000 迹全片段差分模糊压测（F1–F9）
// ---------------------------------------------------------------------------

fn run_family_by_index(
    family_idx: usize,
    opts: FamilyRunOpts,
) -> std::pin::Pin<Box<dyn std::future::Future<Output = FamilyReport>>> {
    match family_idx {
        0 => Box::pin(run_f1_formerly_clocks_mirrors_and_sa(opts)),
        1 => Box::pin(run_f2_tier2_count_sum_partition(opts)),
        2 => Box::pin(run_f3_mem0_previous_since_binder(opts)),
        3 => Box::pin(run_f4_decision_mode_decimal_rhai_and_perimeter(opts)),
        4 => Box::pin(run_f5_clock_monitor(opts)),
        5 => Box::pin(run_f6_bapa_distinct_and_strict_mirror(opts)),
        6 => Box::pin(run_f7_pure_rhai_and_bare_scope(opts)),
        7 => Box::pin(run_f8_hierarchy_enum_live_update_neg_ts_let(opts)),
        8 => Box::pin(run_f9_strict_tick_horizon_density(opts)),
        other => panic!("未知族群编号: {other}"),
    }
}

#[test]
#[ignore]
fn release_campaign_100k_traces_and_export_summary() {
    const NUM_FAMILIES: usize = 9;
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    // 压测启动前与结束后双向核验 git_commit 与 git_dirty，确保产物对应单一静态快照
    let git_commit_before = command_stdout(
        Command::new("git")
            .current_dir(&repo_root)
            .args(["rev-parse", "HEAD"]),
    );
    let git_dirty_before = git_is_dirty(&repo_root);
    assert_ne!(git_commit_before, "unavailable", "无法解析仓库 git_commit");

    let camp = parse_campaign_config();
    let total_t0 = Instant::now();

    let mut queue_vec: Vec<(usize, usize, u64)> =
        Vec::with_capacity(camp.seeds.len() * NUM_FAMILIES);
    for (seed_idx, &base_seed) in camp.seeds.iter().enumerate() {
        for family_idx in 0..NUM_FAMILIES {
            queue_vec.push((seed_idx, family_idx, base_seed));
        }
    }
    let queue = Mutex::new(std::collections::VecDeque::from(queue_vec));
    let raw_results: Mutex<Vec<(usize, usize, FamilyReport)>> = Mutex::new(Vec::new());
    let worker_count = camp.max_threads.min(camp.seeds.len() * NUM_FAMILIES).max(1);

    std::thread::scope(|s| {
        for wid in 0..worker_count {
            std::thread::Builder::new()
                .name(format!("fuzz-worker-{wid}"))
                .stack_size(16 * 1024 * 1024)
                .spawn_scoped(s, || {
                    let rt = tokio::runtime::Builder::new_current_thread()
                        .enable_all()
                        .build()
                        .expect("创建 tokio 运行时");
                    loop {
                        let next_job = { queue.lock().expect("锁工作队列").pop_front() };
                        let Some((seed_idx, family_idx, base_seed)) = next_job else {
                            break;
                        };
                        let fam_tag = 0xF100u64 + (family_idx as u64) * 0x100;
                        let seed_mix = (seed_idx as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
                        let opts = FamilyRunOpts {
                            seed: base_seed ^ fam_tag ^ seed_mix,
                            traces: camp.traces_per_family_per_seed,
                            random_policies: camp.random_policies_per_family_per_seed,
                            full_matrix: camp.full_matrix,
                            max_switch_at: if camp.full_matrix { 4 } else { 2 },
                            run_template_smt: seed_idx == 0,
                        };
                        let rep = rt.block_on(run_family_by_index(family_idx, opts));
                        raw_results
                            .lock()
                            .expect("锁结果集合")
                            .push((seed_idx, family_idx, rep));
                    }
                })
                .expect("派生 fuzz 工作线程");
        }
    });
    let elapsed_ms = total_t0.elapsed().as_millis() as u64;

    let git_commit_after = command_stdout(
        Command::new("git")
            .current_dir(&repo_root)
            .args(["rev-parse", "HEAD"]),
    );
    let git_dirty_after = git_is_dirty(&repo_root);
    assert_eq!(
        git_commit_before, git_commit_after,
        "压测期间仓库 git HEAD 发生漂移: before={git_commit_before}, after={git_commit_after}"
    );
    assert_eq!(
        git_dirty_before, git_dirty_after,
        "压测期间仓库工作树脏状态发生漂移: before={git_dirty_before}, after={git_dirty_after}"
    );

    let mut collected = raw_results.into_inner().expect("解包结果集合");
    collected.sort_by_key(|(si, fi, _)| (*fi, *si));

    let mut families: Vec<Option<FamilyReport>> = (0..NUM_FAMILIES).map(|_| None).collect();
    for (_, fi, rep) in collected {
        match &mut families[fi] {
            Some(acc) => acc.merge_from(rep),
            slot @ None => *slot = Some(rep),
        }
    }
    let families: Vec<FamilyReport> = families
        .into_iter()
        .map(|f| {
            let mut r = f.expect("每个族群须产出报告");
            r.finalize_metrics();
            r
        })
        .collect();

    let mut global_templates: BTreeSet<String> = BTreeSet::new();
    let mut global_random_asts: BTreeSet<String> = BTreeSet::new();
    for f in &families {
        global_templates.extend(f.template_ast_hashes.iter().cloned());
        global_random_asts.extend(f.random_ast_hashes.iter().cloned());
    }
    let unique_policy_templates = global_templates.len();
    let random_policy_ast_count = global_random_asts.len();

    let traces_total: usize = families.iter().map(|f| f.traces).sum();
    let events_total: usize = families.iter().map(|f| f.submitted_events).sum();
    let solver_calls: usize = families.iter().map(|f| f.solver_invocations).sum();
    let analyzer_high_level_calls: usize =
        families.iter().map(|f| f.analyzer_high_level_calls).sum();
    let soundness_mismatches: usize = families.iter().map(|f| f.soundness_mismatches).sum();
    let summary_coverage_checks_total: usize =
        families.iter().map(|f| f.summary_coverage_checks).sum();
    let cond_temporal_coverage_checks_total: usize = families
        .iter()
        .map(|f| f.cond_temporal_coverage_checks)
        .sum();
    let sa_coverage_misses: usize = families.iter().map(|f| f.sa_coverage_misses).sum();
    let unreproducible_witnesses: usize = families.iter().map(|f| f.unreproducible_witnesses).sum();
    let native_submit_errors: usize = families.iter().map(|f| f.native_submit_errors).sum();
    let decision_request_errors: usize = families.iter().map(|f| f.decision_request_errors).sum();
    let counterexamples_replayed: usize =
        families.iter().map(|f| f.verified_witnesses_checked).sum();
    let unique_dogwood_deny_events: usize =
        families.iter().map(|f| f.unique_dogwood_deny_events).sum();
    let unique_dogwood_deny_overapprox_any: usize = families
        .iter()
        .map(|f| f.unique_dogwood_deny_overapprox_any)
        .sum();
    let unique_deny_overapprox_rate: Option<f64> = if unique_dogwood_deny_events == 0 {
        None
    } else {
        Some(unique_dogwood_deny_overapprox_any as f64 / unique_dogwood_deny_events as f64)
    };
    let ceiling_allow_checks: usize = families.iter().map(|f| f.ceiling_allow_checks).sum();
    let ceiling_deny_checks: usize = families.iter().map(|f| f.ceiling_deny_checks).sum();
    let dogwood_deny_total: usize = families.iter().map(|f| f.dogwood_deny_total).sum();
    let ceiling_overapprox_allow: usize = families.iter().map(|f| f.ceiling_overapprox_allow).sum();
    let ceiling_overapprox_rate: Option<f64> = if dogwood_deny_total == 0 {
        None
    } else {
        Some(ceiling_overapprox_allow as f64 / dogwood_deny_total as f64)
    };
    let mut ceiling_by_kind: BTreeMap<String, CeilingKindStats> = BTreeMap::new();
    for f in &families {
        for (k, st) in &f.ceiling_by_kind {
            ceiling_by_kind.entry(k.clone()).or_default().merge_from(st);
        }
    }
    let ceiling_soundness_mismatches: usize = families
        .iter()
        .map(|f| f.ceiling_soundness_mismatches)
        .sum();
    let ceiling_oracle_checks: usize = families.iter().map(|f| f.ceiling_oracle_checks).sum();
    let ceiling_oracle_mismatches: usize =
        families.iter().map(|f| f.ceiling_oracle_mismatches).sum();
    let cross_tier_passed: usize = families.iter().map(|f| f.cross_tier_passed).sum();
    let cross_tier_failed: usize = families.iter().map(|f| f.cross_tier_failed).sum();
    let cross_tier_inconclusive: usize = families.iter().map(|f| f.cross_tier_inconclusive).sum();
    let cross_tier_checks: usize = cross_tier_passed + cross_tier_failed + cross_tier_inconclusive;
    let cross_tier_mismatches: usize = families.iter().map(|f| f.cross_tier_mismatches).sum();

    let mut per_route_hits: BTreeMap<String, usize> = BTreeMap::new();
    for f in &families {
        for (k, v) in &f.per_route_hits {
            *per_route_hits.entry(k.clone()).or_default() += v;
        }
    }
    let f1_tier1_hits = families[0]
        .per_route_hits
        .get("Tier1AbstractOver")
        .copied()
        .unwrap_or(0);
    let f5_clock_monitor_hits = families[4]
        .per_route_hits
        .get("PropositionalClockMonitor")
        .copied()
        .unwrap_or(0);
    let f6_bapa_hits = families[5]
        .per_route_hits
        .get("BapaDistinct")
        .copied()
        .unwrap_or(0);
    let f7_pure_rhai_hits = families[6]
        .per_route_hits
        .get("PureCompiledSmt")
        .copied()
        .unwrap_or(0);
    let f8_live_update_hits = families[7]
        .per_route_hits
        .get("LiveUpdate")
        .copied()
        .unwrap_or(0);
    let f9_horizon_density_hits = families[8]
        .per_route_hits
        .get("HorizonDensityBounded")
        .copied()
        .unwrap_or(0);

    for f in &families {
        let rate_str = f
            .ceiling_overapprox_rate
            .map(|r| format!("{:.2}%", r * 100.0))
            .unwrap_or_else(|| "null".into());
        let uniq_rate_str = f
            .unique_deny_overapprox_rate
            .map(|r| format!("{:.2}%", r * 100.0))
            .unwrap_or_else(|| "null".into());
        println!(
            "[{}] tmpl={} rand_ast={} traces={} events={} solver={} wit={} sa_cov={}(temp={}) sa_miss={} uniq_deny={}({}) ceil_allow={} ceil_deny={} overapprox={}({}) ceil_mis={} xtier={}/{}/{} err=(sub={},req={}) mis={} unrepro={} routes={:?} elapsed_ms={}",
            f.id,
            f.unique_policy_templates,
            f.random_policy_ast_count,
            f.traces,
            f.submitted_events,
            f.solver_invocations,
            f.verified_witnesses_checked,
            f.summary_coverage_checks,
            f.cond_temporal_coverage_checks,
            f.sa_coverage_misses,
            f.unique_dogwood_deny_events,
            uniq_rate_str,
            f.ceiling_allow_checks,
            f.ceiling_deny_checks,
            f.ceiling_overapprox_allow,
            rate_str,
            f.ceiling_soundness_mismatches,
            f.cross_tier_passed,
            f.cross_tier_failed,
            f.cross_tier_inconclusive,
            f.native_submit_errors,
            f.decision_request_errors,
            f.soundness_mismatches,
            f.unreproducible_witnesses,
            f.per_route_hits,
            f.elapsed_ms,
        );
    }
    let total_rate_str = ceiling_overapprox_rate
        .map(|r| format!("{:.2}%", r * 100.0))
        .unwrap_or_else(|| "null".into());
    println!(
        "[TOTAL] seeds={} tmpl={} rand_ast={} traces={} events={} solver={} wit={} sa_cov={}(temp={}) uniq_deny={} ceil_allow={} ceil_deny={} overapprox={}({}) xtier={}/{}/{} err=(sub={},req={}) mis={} elapsed_ms={}",
        camp.seeds.len(),
        unique_policy_templates,
        random_policy_ast_count,
        traces_total,
        events_total,
        solver_calls,
        counterexamples_replayed,
        summary_coverage_checks_total,
        cond_temporal_coverage_checks_total,
        unique_dogwood_deny_events,
        ceiling_allow_checks,
        ceiling_deny_checks,
        ceiling_overapprox_allow,
        total_rate_str,
        cross_tier_passed,
        cross_tier_failed,
        cross_tier_inconclusive,
        native_submit_errors,
        decision_request_errors,
        soundness_mismatches,
        elapsed_ms
    );

    const TARGET_ROUTES: [&str; 10] = [
        "Tier0ZeroHistory",
        "Tier1AbstractOver",
        "FlatMultiplicity",
        "BapaDistinct",
        "SmallTraceMem0",
        "PropositionalClockMonitor",
        "HorizonDensityBounded",
        "Tier3BoundedK",
        "PureCompiledSmt",
        "LiveUpdate",
    ];
    if camp.is_default_full_release {
        assert!(
            traces_total >= 100_000,
            "默认发布级压测必须覆盖 >= 100,000 条迹，实际: {traces_total}"
        );
        for route in TARGET_ROUTES {
            let hits = per_route_hits.get(route).copied().unwrap_or(0);
            assert!(
                hits >= 20,
                "正式发布级压测实际执行路由 `{route}` 命中数须 >= 20，实际: {hits} (all={per_route_hits:?})"
            );
        }
    }
    assert_eq!(soundness_mismatches, 0, "发现健全性违例: {families:#?}");
    assert_eq!(sa_coverage_misses, 0, "发现分层抽象覆盖漏报: {families:#?}");
    assert!(
        summary_coverage_checks_total > 0,
        "摘要覆盖检查分母 summary_coverage_checks_total 须 > 0"
    );
    assert!(
        cond_temporal_coverage_checks_total > 0,
        "第五族时序坐标覆盖检查分母 cond_temporal_coverage_checks_total 须 > 0"
    );
    assert_eq!(
        unreproducible_witnesses, 0,
        "发现无法独立重放的见证: {families:#?}"
    );
    assert_eq!(
        ceiling_soundness_mismatches, 0,
        "发现红线健全性违例: {families:#?}"
    );
    assert_eq!(
        ceiling_oracle_mismatches, 0,
        "发现红线过近似违例: {families:#?}"
    );
    assert_eq!(cross_tier_failed, 0, "发现跨层一致性失败: {families:#?}");
    assert_eq!(
        cross_tier_inconclusive, 0,
        "发现跨层对比不确定结果: {families:#?}"
    );
    assert_eq!(
        cross_tier_mismatches, 0,
        "发现跨层一致性违例: {families:#?}"
    );
    assert_eq!(
        decision_request_errors, 0,
        "发现决策请求转换错误: {families:#?}"
    );
    for f in &families {
        assert!(
            f.summary_coverage_checks > 0,
            "族群 {} 摘要覆盖检查分母须 > 0",
            f.id
        );
        assert!(
            f.ceiling_deny_checks > 0 && f.unique_dogwood_deny_events > 0,
            "族群 {} 红线拒绝检查分母不可为 0",
            f.id
        );
        assert!(
            f.ceiling_overapprox_rate.is_some() && f.unique_deny_overapprox_rate.is_some(),
            "族群 {} 过近似率不可为 null",
            f.id
        );
    }
    for route in TARGET_ROUTES {
        assert!(
            per_route_hits.get(route).copied().unwrap_or(0) > 0,
            "目标路由 `{route}` 实际执行命中数必须 > 0，实际: {per_route_hits:?}"
        );
    }
    assert!(ceiling_allow_checks > 0, "红线 Allow 检查数须 > 0");
    assert!(ceiling_deny_checks > 0, "红线 Deny 精度检查数须 > 0");
    assert!(
        ceiling_overapprox_rate.is_some() && unique_deny_overapprox_rate.is_some(),
        "全局过近似率不可为 null"
    );
    assert!(cross_tier_passed > 0, "跨层神谕通过数须 > 0");
    assert!(random_policy_ast_count > 0, "随机策略 AST 计数须 > 0");

    let rustc_path = Path::new(env!("CARGO")).with_file_name("rustc");
    // 通过与求解器相同的 `resolve_cvc5_path(None)` 解析 cvc5 路径，统一尊重 CVC5 环境变量
    let cvc5_bin = resolve_cvc5_path(None).expect("无法定位 cvc5 可执行文件（检查 CVC5 或 PATH）");
    let cvc5_full = command_stdout(Command::new(&cvc5_bin).arg("--version"));
    assert_ne!(
        cvc5_full,
        "unavailable",
        "无法读取 cvc5 版本: {}",
        cvc5_bin.display()
    );
    let cvc5_version = cvc5_full
        .lines()
        .next()
        .unwrap_or("unavailable")
        .to_string();
    let summary = FuzzSummary {
        git_commit: git_commit_after,
        git_dirty: git_dirty_after,
        timestamp_utc: command_stdout(Command::new("date").arg("-u").arg("+%Y-%m-%dT%H:%M:%SZ")),
        rustc_version: command_stdout(Command::new(rustc_path).arg("--version")),
        cvc5_version: cvc5_version.clone(),
        solver_version: cvc5_version,
        solver_timeout_ms: camp.solver_timeout_ms,
        seed: camp.seeds[0],
        seed_list: camp.seeds,
        os: std::env::consts::OS.to_string(),
        arch: std::env::consts::ARCH.to_string(),
        unique_policy_templates,
        random_policy_ast_count,
        traces_total,
        events_total,
        solver_calls,
        analyzer_high_level_calls,
        counterexamples_replayed,
        total_traces: traces_total,
        total_submitted_events: events_total,
        total_solver_invocations: solver_calls,
        verified_witnesses_checked: counterexamples_replayed,
        soundness_mismatches,
        summary_coverage_checks_total,
        cond_temporal_coverage_checks_total,
        missed_exposures: sa_coverage_misses,
        sa_coverage_misses,
        unreproducible_witnesses,
        native_submit_errors,
        decision_request_errors,
        unique_dogwood_deny_events,
        unique_dogwood_deny_overapprox_any,
        unique_deny_overapprox_rate,
        ceiling_allow_checks,
        ceiling_deny_checks,
        dogwood_deny_total,
        ceiling_overapprox_allow,
        ceiling_overapprox_rate,
        ceiling_by_kind,
        ceiling_soundness_mismatches,
        ceiling_oracle_checks,
        ceiling_oracle_mismatches,
        cross_tier_checks,
        cross_tier_passed,
        cross_tier_failed,
        cross_tier_inconclusive,
        cross_tier_mismatches,
        f1_tier1_hits,
        f5_clock_monitor_hits,
        f6_bapa_hits,
        f7_pure_rhai_hits,
        f8_live_update_hits,
        f9_horizon_density_hits,
        per_route_hits: per_route_hits.clone(),
        fragment_hits: per_route_hits,
        elapsed_ms,
        families,
    };
    let out_path = camp
        .summary_out_override
        .unwrap_or_else(|| repo_root.join("docs/benchmarks/fuzz-summary.json"));
    if let Some(parent) = out_path.parent() {
        fs::create_dir_all(parent).expect("创建摘要输出目录");
    }
    let json = serde_json::to_string_pretty(&summary).expect("序列化 JSON 摘要");
    fs::write(&out_path, format!("{json}\n")).expect("写入 fuzz-summary.json");
    println!("[EXPORTED] {}", out_path.display());
}
