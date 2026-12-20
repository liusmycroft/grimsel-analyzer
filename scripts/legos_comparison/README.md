# Grimsel Analyzer vs. LEGOS/IBSC Head-to-Head Common-Fragment Evaluation

This directory contains the reproducible head-to-head comparison harness between
**Grimsel Analyzer** (Dogwood temporal policy analyzer) and upstream **LEGOS/IBSC**
(Feng, Marsso, Sabetzadeh, and Chechik, *Early Verification of Legal Compliance via
Bounded Satisfiability Checking*, CAV 2023; upstream repository:
`https://github.com/agithubuserseva/IBSC`).

## 1. Upstream LEGOS/IBSC Deployment & Verification

The external tool and Python virtual environment are strictly isolated outside this
Git workspace (default `/tmp/ibsc-env/`):

```bash
mkdir -p /tmp/ibsc-env
git clone https://github.com/agithubuserseva/IBSC /tmp/ibsc-env/IBSC
python3 -m venv /tmp/ibsc-env/venv
/tmp/ibsc-env/venv/bin/pip install --upgrade pip
/tmp/ibsc-env/venv/bin/pip install z3-solver pysmt
```

### Verified Environment Versions

| Component | Verified Value |
|---|---|
| Upstream IBSC commit SHA | `9107cb07c017aa45a0f795262c1b1f35cc5a7fac` (`main`) |
| Local patches to IBSC | **None** (unmodified upstream checkout) |
| Python | `3.11.0rc1` |
| `z3-solver` | `5.5.0` |
| `pysmt` | `0.10.0` |

### Official Upstream Example Sanity Checks

Upstream IBSC runs unmodified in this environment and exhibits all three verification
verdict classes:

1. **Unbounded UNSAT** (`BST/trans_req_rule_0.py`):
   ```bash
   cd /tmp/ibsc-env/IBSC/BST && /tmp/ibsc-env/venv/bin/python trans_req_rule_0.py
   # Output: domain size 7 / unsat (~25 ms)
   ```
2. **Concrete SAT Model** (`BST/trans_req_rule_unbound.py`):
   ```bash
   cd /tmp/ibsc-env/IBSC/BST && /tmp/ibsc-env/venv/bin/python trans_req_rule_unbound.py
   # Output: find trace / vol: 5 (~237 ms)
   ```
3. **Bounded UNSAT** (`CFH/covidfree_rules.py 2 5` and `CFH/covidfree_rules.py 5 5`):
   ```bash
   cd /tmp/ibsc-env/IBSC/CFH && /tmp/ibsc-env/venv/bin/python covidfree_rules.py 2 5
   # Output: bounded UNSAT (~58 ms)
   ```

## 2. Common Fragment & Formal Semantic Equivalence

All 20 benchmark problems check policy implication $P \Rightarrow Q$ (i.e., unsatisfiability
of $P \land \neg Q$ at a terminal decision event $e_n$ preceded by an arbitrary finite
history $e_0, \dots, e_{n-1}$) inside the lossless common fragment of Dogwood and
LEGOS/IBSC FOL*:

1. **Clock and trace structure (`StrictTicks` bijection)**:
   - **Dogwood / Grimsel Analyzer**: Uses `ClockDiscipline::StrictTicks` with an
     unpinned global event schema (`decision event <A>::request`, `event <A>::notice`,
     `event <A>::response` — zero hidden `pin` injections). Every finite trace
     $(e_0, s_0), \dots, (e_n, s_n)$ satisfies $s_0 < s_1 < \dots < s_n$ and ends at
     the terminal decision event $e_n$.
   - **LEGOS / IBSC**: Enforces exact matching trace invariants in `complete_rules`:
     (i) unique terminal decision event (`forall [D, D]: d1 == d2`),
     (ii) every historical event strictly precedes the terminal decision event
     (`forall [H, D]: h < d`), and
     (iii) pairwise distinct timestamps across all distinct historical events
     (`forall [H1, H2]: h1 != h2 => h1.time != h2.time`).
   - Because timestamps are strictly increasing integers, discrete index order $j < k$
     coincides exactly with timestamp order $s_j < s_k$, eliminating same-timestamp
     ambiguity in `since`, nested `formerly`, and event counting.

2. **Identifier sort correspondence ($\aleph_0$-categoricity of pure equality)**:
   - In Dogwood/Cedar, opaque identifier attributes (`user_id`, `account_id`, `doc_id`,
     `token_id`) use idiomatic `String` (pure equality over countably infinite $\Sigma^*$).
   - In upstream LEGOS/IBSC, PySMT's Z3 backend rejects `STRING` symbols
     (`ConvertExpressionError: Unsupported string symbol`), so all upstream IBSC benchmarks
     model opaque IDs as `INT` (`lower_bound=0`, pure equality over $\mathbb{Z}_{\ge 0}$).
   - No benchmark problem applies arithmetic, ordering, or string operations to identifier
     fields—only equality and disequality. Pure equality over any two countably infinite
     domains ($\Sigma^*$ and $\mathbb{Z}_{\ge 0}$) is $\aleph_0$-categorical (elementarily
     equivalent), with canonical bijection $n \in \mathbb{Z}_{\ge 0} \leftrightarrow \texttt{"id\_"}n \in \Sigma^*$
     used directly during cross-replay.

3. **Explicit Distinction: Event Volume $b$ vs. History Length $K$**:
   - **LEGOS/IBSC**: Runs `check_property_refining(..., minimized=True, vol_bound=10000, min_solution=False, final_min_solution=True)` (upstream unbounded benchmark settings).
     Its `reached_bound_or_volume` measures the Skolemized event-instance domain size /
     trace volume $b$. An `unsat` outcome on the relaxed solver check (without temporary-action
     closure constraints) certifies **unbounded UNSAT** over arbitrary trace volumes; hitting
     `vol_bound` or `action_iteration_bound=1000` yields `bounded_unsat`.
   - **Grimsel Analyzer**: Runs the four-tier decidability hierarchy (Tier-0 zero-history,
     Tier-1 abstract over-approximation, Tier-2 exact unbounded classifiers `FlatMultiplicity` /
     `BapaDistinct` / `SmallTraceMem0` / `PropositionalClockMonitor` / `HorizonDensityBounded`,
     and Tier-3 bounded history-length $K$ fallback with default $K=8$) plus mandatory native
     Dogwood `Authorizer` replay (`VerifiedReplay`) for all SAT witnesses. Its history bound
     $K$ counts discrete historical steps prior to the terminal decision event, not LEGOS
     object-domain volume $b$.

## 3. Complete 20-Problem Catalog & Symbol-by-Symbol Mapping

Each category has 2 positive (`unbounded_unsat`) and 2 negative (`sat`) problems (10 UNSAT + 10 SAT total):

| # | Problem ID | Cat | Expected | Dogwood Query (`P => Q`) | LEGOS/IBSC Equivalent (`complete_rules: forall D. P`, `prop: exist D. !Q`) |
|---|---|---|---|---|---|
| 1 | `c1_01_window_10s_implies_30s` | C1 | `unbounded_unsat` | `formerly 10s Login{u}` $\Rightarrow$ `formerly 30s Login{u}` | $\exists l\in[d-10,d) \Rightarrow \exists l\in[d-30,d)$ |
| 2 | `c1_02_multi_window_conj_monotonicity` | C1 | `unbounded_unsat` | `formerly 10s Login && formerly 20s Mfa` $\Rightarrow$ `30s Login && 60s Mfa` | $(\exists l\in[d-10,d)\land\exists m\in[d-20,d)) \Rightarrow (\exists l\in[d-30,d)\land\exists m\in[d-60,d))$ |
| 3 | `c1_03_window_30s_not_implies_10s` | C1 | `sat` | `formerly 30s Login{u}` $\Rightarrow$ `formerly 10s Login{u}` | $\exists l\in[d-30,d) \Rightarrow \exists l\in[d-10,d)$ |
| 4 | `c1_04_window_gap_disjunction` | C1 | `sat` | `formerly 60s Login{u}` $\Rightarrow$ `formerly 20s Login \|\| formerly 20s Mfa` | $\exists l\in[d-60,d) \Rightarrow (\exists l\in[d-20,d)\lor\exists m\in[d-20,d))$ |
| 5 | `c2_01_single_approval_chain_implies_auth` | C2 | `unbounded_unsat` | `formerly 30s (Approve && formerly 60s Auth)` $\Rightarrow$ `90s Auth && 30s Approve` | $(\exists ap\in[d-30,d).\exists au\in[ap-60,ap)) \Rightarrow (\exists au\in[d-90,d)\land\exists ap\in[d-30,d))$ |
| 6 | `c2_02_two_step_approval_chain_monotonicity` | C2 | `unbounded_unsat` | `formerly 30s (Approve && formerly 30s (Review && formerly 30s Auth))` $\Rightarrow$ `formerly 60s (Review && formerly 60s Auth) && 90s Auth` | 3-level nested `exist` (`au < rv < ap < d`, 30s each) $\Rightarrow$ 2-level `60s/60s` $\land$ `90s Auth` |
| 7 | `c2_03_unordered_approve_before_auth_bug` | C2 | `sat` | `60s Approve && 60s Auth` $\Rightarrow$ `formerly 60s (Approve && formerly 60s Auth)` | $(\exists ap\in[d-60,d)\land\exists au\in[d-60,d)) \Rightarrow \exists ap\in[d-60,d).\exists au\in[ap-60,ap)$ |
| 8 | `c2_04_two_step_chain_window_overflow` | C2 | `sat` | `30s Approve <- 60s Review <- 60s Auth` $\Rightarrow$ `formerly 100s Auth` | 3-level nested `exist` (`30+60+60=150s` reach) $\Rightarrow \exists au\in[d-100,d)$ |
| 9 | `c3_01_since_session_window_monotonicity` | C3 | `unbounded_unsat` | `(!Revoke) since within 60s Login` $\Rightarrow$ `(!Revoke) since within 180s Login` | $(\exists l\in[d-60,d).\neg\exists r\in(l,d)) \Rightarrow (\exists l\in[d-180,d).\neg\exists r\in(l,d))$ |
| 10 | `c3_02_active_and_revoked_since_disjoint` | C3 | `unbounded_unsat` | `(!Revoke) since 60s Grant` $\Rightarrow$ `!((!Grant) since 60s Revoke)` | $(\exists g\in[d-60,d).\neg\exists r\in(g,d)) \Rightarrow \neg(\exists r\in[d-60,d).\neg\exists g\in(r,d))$ |
| 11 | `c3_03_login_without_revocation_guard_bug` | C3 | `sat` | `formerly 60s Login` $\Rightarrow$ `(!Revoke) since 60s Login` | $\exists l\in[d-60,d) \Rightarrow (\exists l\in[d-60,d).\neg\exists r\in(l,d))$ |
| 12 | `c3_04_regrant_after_revoke_reopens_session` | C3 | `sat` | `(!Revoke) since 60s Grant` $\Rightarrow$ `!(formerly 120s Revoke)` | $(\exists g\in[d-60,d).\neg\exists r\in(g,d)) \Rightarrow \neg\exists r\in[d-120,d)$ |
| 13 | `c4_01_account_binding_verify_approve_implies` | C4 | `unbounded_unsat` | `exists acc. (60s VerifyAccount{out:acc} && 30s ApproveAccount{out:acc} && req.acc == acc)` $\Rightarrow$ `120s VerifyAccount{req.acc} && 60s ApproveAccount{req.acc}` | Joined `VerifyAccount`/`ApproveAccount` matching `d.account_id` (60s/30s) $\Rightarrow$ widened (120s/60s) |
| 14 | `c4_02_cross_event_doc_token_join_implies` | C4 | `unbounded_unsat` | `exists tok. (60s VerifyDoc{doc, out:tok} && 30s ApproveDoc{doc, out:tok})` $\Rightarrow$ `exists tok. (120s VerifyDoc && 60s ApproveDoc)` | Cross-event join `v.token_id == a.token_id` (60s/30s) $\Rightarrow$ widened (120s/60s) |
| 15 | `c4_03_unbound_account_id_mismatch_bug` | C4 | `sat` | `exists acc. 60s VerifyAccount{u, out:acc}` $\Rightarrow$ `60s VerifyAccount{u, out:req.acc}` | $\exists v\in[d-60,d).\; v.\text{user}=d.\text{user} \Rightarrow \exists v\in[d-60,d).\; v.\text{account}=d.\text{account}$ |
| 16 | `c4_04_split_exists_token_mismatch_bug` | C4 | `sat` | `(exists t1. 60s VerifyDoc) && (exists t2. 60s ApproveDoc)` $\Rightarrow$ `exists t. (VerifyDoc{t} && ApproveDoc{t})` | $(\exists v \land \exists a) \Rightarrow (\exists v,a.\; v.\text{token}=a.\text{token})$ |
| 17 | `c5_01_count3_30s_implies_count2_60s` | C5 | `unbounded_unsat` | `count(tp: 30s Ping) >= 3` $\Rightarrow$ `count(tp: 60s Ping) >= 2` | $\exists p_1<p_2<p_3\in[d-30,d) \Rightarrow \exists q_1<q_2\in[d-60,d)$ |
| 18 | `c5_02_count2_write_export_mutex_unsat` | C5 | `unbounded_unsat` | `count(tp: 60s Write) >= 2 && 60s Export` $\Rightarrow$ `120s Write && 120s Export` | $(\exists w_1<w_2\in[d-60,d)\land\exists e\in[d-60,d)) \Rightarrow (\exists w\in[d-120,d)\land\exists e\in[d-120,d))$ |
| 19 | `c5_03_count2_60s_not_implies_count3_60s` | C5 | `sat` | `count(tp: 60s Ping) >= 2` $\Rightarrow$ `count(tp: 60s Ping) >= 3` | $\exists p_1<p_2\in[d-60,d) \Rightarrow \exists q_1<q_2<q_3\in[d-60,d)$ |
| 20 | `c5_04_count2_write_mutex_window_gap` | C5 | `sat` | `count(tp: 120s Write) >= 2 && !(60s Export)` $\Rightarrow$ `!(120s Write && 120s Export)` | $(\exists w_1<w_2\in[d-120,d)\land\neg\exists e\in[d-60,d)) \Rightarrow \neg(\exists w\in[d-120,d)\land\exists e\in[d-120,d))$ |

## 4. Bidirectional Counterexample Verification Protocol

Every SAT counterexample emitted by either solver is verified in both semantics:
1. **Grimsel Analyzer SAT witnesses** are natively replayed by `dogwood-language`
   (`WitnessStatus::VerifiedReplay`) and independently checked by `problems.py::evaluate_trace_fol`
   (zero-solver mathematical FOL* evaluator verifying `StrictTicks`, `P == True`, and `Q == False`).
2. **LEGOS/IBSC SAT traces** are checked by `problems.py::evaluate_trace_fol` **and**
   cross-replayed through native `dogwood-language` `Authorizer` via
   `eval_legos_common::cross_replay_ibsc_traces` (`lhs == Allow` and `rhs == Deny`).

## 5. Two-Layer Python Environment & Reproduction Commands

### Two-Layer Python Environment Design

This harness intentionally separates the outer driver from the solver runtime:

1. **Outer driver & offline verifier (Python standard library only)**:
   `test_translation_equivalence.py`, `run_legos_comparison.py`, and the independent
   FOL* evaluator/trace parser in `problems.py` require **only the Python standard
   library** and can be launched with system `python3` or the isolated venv interpreter.
2. **Isolated LEGOS/IBSC solver subprocess (`IBSC_PYTHON`)**:
   Actual LEGOS/IBSC solving (`ibsc_worker.py` + `problems.py::build_ibsc_problem`)
   is always executed in a fresh subprocess using `IBSC_PYTHON` (default
   `/tmp/ibsc-env/venv/bin/python`), which loads `z3-solver` and `pysmt` from the
   isolated virtual environment and imports upstream `IBSC/Analyzer` from `IBSC_REPO`
   (default `/tmp/ibsc-env/IBSC`).
3. **Skip behavior when `/tmp/ibsc-env/` is absent**:
   If `/tmp/ibsc-env/venv/bin/python` or `/tmp/ibsc-env/IBSC` is not installed,
   `TestLiveIbscEquivalenceSmoke.test_all_20_problems_in_isolated_ibsc_env` calls
   `unittest.TestCase.skipTest(...)` and only the 10 offline translation/FOL* tests run.
   Once `/tmp/ibsc-env/` is provisioned (Section 1), full verification requires
   **`Ran 11 tests ... OK` (0 skipped)** under both commands below.

### Reproduction Commands

From the repository root:

```bash
# 1. Verify Rust normal tests & Release build
CARGO_TARGET_DIR=/tmp/grimsel-target-legos \
  cargo test --frozen -p grimsel-analyzer --test eval_legos_common
CARGO_TARGET_DIR=/tmp/grimsel-target-legos \
  cargo test --release --frozen -p grimsel-analyzer --test eval_legos_common --no-run

# 2. Verify Python translation equivalence & FOL* evaluator tests
#    (Requires "Ran 11 tests ... OK" with 0 skipped when /tmp/ibsc-env/ is installed)
python3 -B -m unittest discover -s scripts/legos_comparison -p 'test_*.py' -v
/tmp/ibsc-env/venv/bin/python3 -B -m unittest discover -s scripts/legos_comparison -p 'test_*.py' -v

# 3. Run full Release head-to-head comparison (1 warmup + 5 runs, 60s timeout)
python3 -B scripts/legos_comparison/run_legos_comparison.py \
  --output /tmp/legos-comparison-smoke.json \
  --timeout-ms 60000 \
  --warmup 1 \
  --runs 5
```

For archival runs, pass `--output docs/benchmarks/legos-comparison.json` (or omit `--output`).
Environment overrides `IBSC_PYTHON`, `IBSC_REPO`, and `CARGO_TARGET_DIR` are supported.
