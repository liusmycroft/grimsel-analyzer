#!/usr/bin/env python3
"""Head-to-head real comparison harness: Grimsel Analyzer vs. LEGOS/IBSC (Feng et al., CAV 2023).

Runs 20 semantically equivalent common-fragment temporal policy problems (10 unbounded UNSAT
+ 10 SAT across 5 categories) under unified wall-clock budget (default 60_000 ms) and
multi-sample timing (1 warmup + >= 5 independent measured runs) on:
  1. Grimsel Analyzer (`--release` compiled test binary `eval_legos_common`), and
  2. Upstream LEGOS/IBSC (`agithubuserseva/IBSC` in isolated `/tmp/ibsc-env/`).

Performs bidirectional counterexample verification:
  - Every Grimsel VerifiedReplay witness is checked by an independent zero-solver FOL* evaluator.
  - Every LEGOS/IBSC SAT trace is checked by the independent FOL* evaluator AND cross-replayed
    through native `dogwood-language` Authorizer (`ReplayVerifier`).
"""

from __future__ import annotations

import argparse
import json
import os
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[1]
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from problems import COMMON_PROBLEMS, PROBLEMS_BY_ID, evaluate_trace_fol


def round3(val: float) -> float:
    return round(float(val), 3)


def percentile_sorted(sorted_vals: List[float], p: float) -> float:
    if len(sorted_vals) == 1:
        return sorted_vals[0]
    idx = p * (len(sorted_vals) - 1)
    lo = int(idx)
    hi = min(lo + 1, len(sorted_vals) - 1)
    frac = idx - lo
    return sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac


def timing_stats(samples: List[float]) -> Dict[str, Any]:
    s = sorted(samples)
    q1 = percentile_sorted(s, 0.25)
    med = percentile_sorted(s, 0.50)
    q3 = percentile_sorted(s, 0.75)
    return {
        "samples_ms": [round3(x) for x in samples],
        "median_ms": round3(med),
        "iqr_ms": round3(max(0.0, q3 - q1)),
        "min_ms": round3(s[0]),
        "max_ms": round3(s[-1]),
        "mean_ms": round3(sum(s) / len(s)),
    }


def cmd_stdout(cmd: List[str], cwd: Optional[Path] = None) -> str:
    try:
        res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=30)
        if res.returncode == 0:
            return res.stdout.strip()
    except Exception:
        pass
    return "unavailable"


def get_ibsc_env_versions(ibsc_python: str, ibsc_repo: str) -> Dict[str, str]:
    ibsc_commit = cmd_stdout(["git", "-C", ibsc_repo, "rev-parse", "HEAD"])
    probe = (
        "import json, platform, z3, pysmt; "
        "print(json.dumps({"
        "'python_version': platform.python_version(), "
        "'z3_version': z3.get_version_string(), "
        "'pysmt_version': getattr(pysmt, '__version__', 'unknown')"
        "}))"
    )
    res = subprocess.run([ibsc_python, "-c", probe], capture_output=True, text=True, timeout=30)
    if res.returncode != 0:
        raise RuntimeError(
            f"Failed probing IBSC Python environment ({ibsc_python}): {res.stderr.strip()}"
        )
    versions = json.loads(res.stdout.strip())
    versions["ibsc_commit"] = ibsc_commit
    return versions


def build_release_grimsel_test(cargo_target_dir: str) -> None:
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = cargo_target_dir
    cmd = [
        "cargo",
        "test",
        "--release",
        "--frozen",
        "-p",
        "grimsel-analyzer",
        "--test",
        "eval_legos_common",
        "--no-run",
    ]
    print(f"[setup] Building Release Grimsel test binary: {' '.join(cmd)}", flush=True)
    res = subprocess.run(cmd, cwd=REPO_ROOT, env=env, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Release build of eval_legos_common failed (exit {res.returncode})")


def run_grimsel_release_eval(
    cargo_target_dir: str,
    timeout_ms: int,
    warmup: int,
    runs: int,
    out_json_path: str,
) -> Dict[str, Any]:
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = cargo_target_dir
    env["GRIMSEL_LEGOS_OUT"] = out_json_path
    env["GRIMSEL_LEGOS_TIMEOUT_MS"] = str(timeout_ms)
    env["GRIMSEL_LEGOS_WARMUP"] = str(warmup)
    env["GRIMSEL_LEGOS_RUNS"] = str(runs)
    cmd = [
        "cargo",
        "test",
        "--release",
        "--frozen",
        "-p",
        "grimsel-analyzer",
        "--test",
        "eval_legos_common",
        "--",
        "--ignored",
        "--exact",
        "run_legos_common_eval",
        "--nocapture",
    ]
    print(f"[grimsel] Running 20 problems (warmup={warmup}, runs={runs}, timeout={timeout_ms}ms)...", flush=True)
    res = subprocess.run(cmd, cwd=REPO_ROOT, env=env, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Grimsel Release eval failed (exit {res.returncode})")
    with open(out_json_path, "r", encoding="utf-8") as fh:
        return json.load(fh)


def run_native_dogwood_cross_replay(
    cargo_target_dir: str,
    ibsc_sat_items: List[Dict[str, Any]],
) -> Dict[str, Any]:
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as fin:
        json.dump(ibsc_sat_items, fin)
        in_path = fin.name
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as fout:
        out_path = fout.name
    try:
        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = cargo_target_dir
        env["GRIMSEL_LEGOS_CROSS_REPLAY_IN"] = in_path
        env["GRIMSEL_LEGOS_CROSS_REPLAY_OUT"] = out_path
        cmd = [
            "cargo",
            "test",
            "--release",
            "--frozen",
            "-p",
            "grimsel-analyzer",
            "--test",
            "eval_legos_common",
            "--",
            "--ignored",
            "--exact",
            "cross_replay_ibsc_traces",
            "--nocapture",
        ]
        print(f"[verify] Cross-replaying {len(ibsc_sat_items)} IBSC counterexamples in native Dogwood...", flush=True)
        res = subprocess.run(cmd, cwd=REPO_ROOT, env=env, text=True)
        if res.returncode != 0:
            raise RuntimeError(f"Native Dogwood cross-replay failed (exit {res.returncode})")
        with open(out_path, "r", encoding="utf-8") as fh:
            return json.load(fh)
    finally:
        for p in (in_path, out_path):
            try:
                os.unlink(p)
            except OSError:
                pass


def run_single_ibsc_subprocess(
    ibsc_python: str,
    ibsc_repo: str,
    problem_id: str,
    vol_bound: int,
    timeout_ms: int,
) -> Tuple[float, Dict[str, Any]]:
    worker_script = str(SCRIPT_DIR / "ibsc_worker.py")
    cmd = [
        ibsc_python,
        "-B",
        worker_script,
        "--ibsc-repo",
        ibsc_repo,
        "--problem",
        problem_id,
        "--vol-bound",
        str(vol_bound),
        "--z3-timeout-ms",
        str(timeout_ms),
    ]
    t0 = time.perf_counter()
    try:
        res = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            timeout=timeout_ms / 1000.0,
        )
        proc_wall_ms = (time.perf_counter() - t0) * 1000.0
        if res.returncode != 0:
            return proc_wall_ms, {
                "problem_id": problem_id,
                "verdict": "error",
                "elapsed_ms": round3(proc_wall_ms),
                "reached_bound_or_volume": None,
                "domain_size": None,
                "model_event_count": None,
                "max_round": None,
                "cegar_rule_additions": None,
                "domain_expansions": None,
                "vol_bound_configured": vol_bound,
                "model_events": None,
                "fol_independent_check": None,
                "error": f"subprocess exit {res.returncode}: {res.stderr.strip()[:400]}",
            }
        # Parse last JSON line emitted by ibsc_worker
        json_line = res.stdout.strip().splitlines()[-1]
        data = json.loads(json_line)
        return proc_wall_ms, data
    except subprocess.TimeoutExpired:
        proc_wall_ms = float(timeout_ms)
        return proc_wall_ms, {
            "problem_id": problem_id,
            "verdict": "timeout",
            "elapsed_ms": round3(proc_wall_ms),
            "reached_bound_or_volume": None,
            "domain_size": None,
            "model_event_count": None,
            "max_round": None,
            "cegar_rule_additions": None,
            "domain_expansions": None,
            "vol_bound_configured": vol_bound,
            "model_events": None,
            "fol_independent_check": None,
            "error": f"wall-clock timeout after {timeout_ms} ms",
        }


def run_ibsc_eval(
    ibsc_python: str,
    ibsc_repo: str,
    vol_bound: int,
    timeout_ms: int,
    warmup: int,
    runs: int,
) -> Dict[str, Dict[str, Any]]:
    print(
        f"[legos/ibsc] Running 20 problems (warmup={warmup}, runs={runs}, timeout={timeout_ms}ms, vol_bound={vol_bound})...",
        flush=True,
    )
    per_problem: Dict[str, Dict[str, Any]] = {}
    for spec in COMMON_PROBLEMS:
        for _ in range(warmup):
            run_single_ibsc_subprocess(ibsc_python, ibsc_repo, spec.id, vol_bound, timeout_ms)

        solver_samples: List[float] = []
        proc_samples: List[float] = []
        timeout_count = 0
        verdicts_seen = set()
        last_data: Optional[Dict[str, Any]] = None

        for _ in range(runs):
            proc_ms, data = run_single_ibsc_subprocess(
                ibsc_python, ibsc_repo, spec.id, vol_bound, timeout_ms
            )
            solver_samples.append(float(data["elapsed_ms"]))
            proc_samples.append(proc_ms)
            if data["verdict"] == "timeout":
                timeout_count += 1
            verdicts_seen.add(data["verdict"])
            last_data = data

        assert last_data is not None
        s_stats = timing_stats(solver_samples)
        p_stats = timing_stats(proc_samples)
        print(
            f"[legos/ibsc] {spec.id:<44} | verdict={last_data['verdict']:<16} | "
            f"bound={str(last_data['reached_bound_or_volume']):<4} | "
            f"median={s_stats['median_ms']:>8.3f} ms | iqr={s_stats['iqr_ms']:>7.3f} ms | "
            f"timeouts={timeout_count}",
            flush=True,
        )
        per_problem[spec.id] = {
            "verdict": last_data["verdict"],
            "verdict_consistent_across_samples": len(verdicts_seen) == 1,
            "reached_bound_or_volume": last_data["reached_bound_or_volume"],
            "domain_size": last_data["domain_size"],
            "model_event_count": last_data["model_event_count"],
            "max_round": last_data["max_round"],
            "cegar_rule_additions": last_data["cegar_rule_additions"],
            "domain_expansions": last_data["domain_expansions"],
            "vol_bound_configured": vol_bound,
            "model_events": last_data["model_events"],
            "fol_independent_check": last_data["fol_independent_check"],
            "error": last_data["error"],
            "samples_ms": s_stats["samples_ms"],
            "median_ms": s_stats["median_ms"],
            "iqr_ms": s_stats["iqr_ms"],
            "min_ms": s_stats["min_ms"],
            "max_ms": s_stats["max_ms"],
            "mean_ms": s_stats["mean_ms"],
            "process_wall_samples_ms": p_stats["samples_ms"],
            "process_wall_median_ms": p_stats["median_ms"],
            "timeout_count": timeout_count,
        }
    return per_problem


def is_soundness_mismatch_grimsel(expected: str, verdict: str) -> bool:
    if expected == "unbounded_unsat":
        return verdict not in ("unbounded_proved", "bounded_inconclusive", "timeout")
    return verdict not in ("sat_verified_replay", "timeout")


def is_soundness_mismatch_legos(expected: str, verdict: str) -> bool:
    if expected == "unbounded_unsat":
        return verdict not in ("unbounded_unsat", "bounded_unsat", "timeout")
    return verdict not in ("sat", "timeout")


def summarize_suite_totals(per_problem_samples: List[List[float]]) -> Dict[str, Any]:
    """Compute suite total wall-clock distribution across the R independent measurement rounds."""
    if not per_problem_samples:
        return {"median_ms": 0.0, "iqr_ms": 0.0, "samples_ms": []}
    runs = len(per_problem_samples[0])
    round_totals = [sum(s[r] for s in per_problem_samples) for r in range(runs)]
    return timing_stats(round_totals)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run 20-problem head-to-head comparison: Grimsel Analyzer vs. LEGOS/IBSC."
    )
    parser.add_argument(
        "--output",
        default=str(REPO_ROOT / "docs/benchmarks/legos-comparison.json"),
        help="Path to write structured JSON report (default: docs/benchmarks/legos-comparison.json).",
    )
    parser.add_argument("--timeout-ms", type=int, default=60000, help="Unified per-query timeout (ms).")
    parser.add_argument("--warmup", type=int, default=1, help="Warmup iterations per problem.")
    parser.add_argument("--runs", type=int, default=5, help="Measured independent runs per problem (>=5).")
    parser.add_argument("--vol-bound", type=int, default=10000, help="Upstream IBSC vol_bound (unbound default: 10000).")
    parser.add_argument(
        "--ibsc-python",
        default=os.environ.get("IBSC_PYTHON", "/tmp/ibsc-env/venv/bin/python"),
        help="Path to isolated Python interpreter with z3-solver & pysmt.",
    )
    parser.add_argument(
        "--ibsc-repo",
        default=os.environ.get("IBSC_REPO", "/tmp/ibsc-env/IBSC"),
        help="Path to cloned upstream agithubuserseva/IBSC repository.",
    )
    parser.add_argument(
        "--cargo-target-dir",
        default=os.environ.get("CARGO_TARGET_DIR", "/tmp/grimsel-target-legos"),
        help="Isolated CARGO_TARGET_DIR for Grimsel Release build.",
    )
    parser.add_argument("--skip-build", action="store_true", help="Skip cargo --release --no-run build step.")
    args = parser.parse_args()

    if args.runs < 5:
        raise ValueError("--runs must be >= 5 for multi-sample evaluation")

    # 1. Verify upstream IBSC environment and capture exact versions
    ibsc_versions = get_ibsc_env_versions(args.ibsc_python, args.ibsc_repo)
    print(
        f"[env] IBSC commit={ibsc_versions['ibsc_commit'][:12]}, "
        f"Python={ibsc_versions['python_version']}, "
        f"Z3={ibsc_versions['z3_version']}, PySMT={ibsc_versions['pysmt_version']}",
        flush=True,
    )

    # 2. Build & run Grimsel Analyzer in --release (sequentially, no CPU contention with IBSC)
    if not args.skip_build:
        build_release_grimsel_test(args.cargo_target_dir)

    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tmp_gr:
        grimsel_tmp_path = tmp_gr.name
    try:
        grimsel_raw = run_grimsel_release_eval(
            args.cargo_target_dir,
            args.timeout_ms,
            args.warmup,
            args.runs,
            grimsel_tmp_path,
        )
    finally:
        try:
            os.unlink(grimsel_tmp_path)
        except OSError:
            pass

    grimsel_by_id = {p["id"]: p for p in grimsel_raw["problems"]}

    # 3. Run LEGOS/IBSC sequentially across all 20 problems
    ibsc_by_id = run_ibsc_eval(
        args.ibsc_python,
        args.ibsc_repo,
        args.vol_bound,
        args.timeout_ms,
        args.warmup,
        args.runs,
    )

    # 4. Bidirectional counterexample verification:
    #    (a) Cross-replay all IBSC SAT models through native Dogwood Authorizer
    ibsc_sat_items = []
    for spec in COMMON_PROBLEMS:
        idata = ibsc_by_id[spec.id]
        if idata["verdict"] == "sat" and idata["model_events"]:
            ibsc_sat_items.append({"id": spec.id, "events": idata["model_events"]})

    cross_replay_report = run_native_dogwood_cross_replay(args.cargo_target_dir, ibsc_sat_items)
    cross_replay_by_id = {item["id"]: item for item in cross_replay_report["items"]}

    #    (b) Check all Grimsel VerifiedReplay witnesses against independent FOL* evaluator
    combined_problems: List[Dict[str, Any]] = []
    grimsel_mismatches = 0
    legos_mismatches = 0
    grimsel_fol_verified = 0
    legos_fol_verified = 0
    legos_dogwood_verified = 0

    for spec in COMMON_PROBLEMS:
        g = grimsel_by_id[spec.id]
        l = ibsc_by_id[spec.id]

        g_fol_check = None
        if g["verdict"] == "sat_verified_replay" and g.get("witness_events"):
            g_fol_check = evaluate_trace_fol(spec.id, g["witness_events"])
            if g_fol_check["valid_trace"] and g_fol_check["violates_implication"]:
                grimsel_fol_verified += 1
            else:
                raise RuntimeError(
                    f"[{spec.id}] Grimsel witness failed independent FOL* check: {g_fol_check}"
                )

        if l["verdict"] == "sat":
            l_fol = l.get("fol_independent_check")
            if l_fol and l_fol["valid_trace"] and l_fol["violates_implication"]:
                legos_fol_verified += 1
            else:
                raise RuntimeError(
                    f"[{spec.id}] LEGOS/IBSC counterexample failed independent FOL* check: {l_fol}"
                )
            cr = cross_replay_by_id.get(spec.id)
            if cr and cr["verified_replay"]:
                legos_dogwood_verified += 1
            else:
                raise RuntimeError(
                    f"[{spec.id}] LEGOS/IBSC counterexample failed native Dogwood replay: {cr}"
                )

        g_mm = is_soundness_mismatch_grimsel(spec.expected_verdict, g["verdict"])
        l_mm = is_soundness_mismatch_legos(spec.expected_verdict, l["verdict"])
        if g_mm:
            grimsel_mismatches += 1
        if l_mm:
            legos_mismatches += 1

        scope = g.get("proof_scope")
        tier_used = scope.get("tier_used") if isinstance(scope, dict) else None
        bound_cert = scope.get("bound_certificate") if isinstance(scope, dict) else None

        combined_problems.append(
            {
                "id": spec.id,
                "category_id": spec.category_id,
                "category_name": spec.category_name,
                "expected_verdict": spec.expected_verdict,
                "decision_action": spec.decision_action,
                "description": spec.description,
                "translation_correspondence": {
                    "dogwood_p": spec.dogwood_p_summary,
                    "dogwood_q": spec.dogwood_q_summary,
                    "legos_p": spec.legos_p_summary,
                    "legos_q": spec.legos_q_summary,
                    "symbol_mapping": list(spec.symbol_mapping),
                },
                "grimsel": {
                    "verdict": g["verdict"],
                    "verdict_consistent_across_samples": g["verdict_consistent_across_samples"],
                    "proof_scope": scope,
                    "tier_used": tier_used,
                    "bound_certificate": bound_cert,
                    "tier_classified": g["tier_classified"],
                    "fragment_classified": g["fragment_classified"],
                    "replayed_event_count": g["replayed_event_count"],
                    "witness_status": g["witness_status"],
                    "median_ms": g["median_ms"],
                    "iqr_ms": g["iqr_ms"],
                    "min_ms": g["min_ms"],
                    "max_ms": g["max_ms"],
                    "mean_ms": g["mean_ms"],
                    "samples_ms": g["samples_ms"],
                    "timeout_count": g["timeout_count"],
                    "fol_independent_check": g_fol_check,
                    "soundness_mismatch": g_mm,
                },
                "legos_ibsc": {
                    "verdict": l["verdict"],
                    "verdict_consistent_across_samples": l["verdict_consistent_across_samples"],
                    "reached_bound_or_volume": l["reached_bound_or_volume"],
                    "domain_size": l["domain_size"],
                    "model_event_count": l["model_event_count"],
                    "max_round": l["max_round"],
                    "cegar_rule_additions": l["cegar_rule_additions"],
                    "domain_expansions": l["domain_expansions"],
                    "vol_bound_configured": l["vol_bound_configured"],
                    "median_ms": l["median_ms"],
                    "iqr_ms": l["iqr_ms"],
                    "min_ms": l["min_ms"],
                    "max_ms": l["max_ms"],
                    "mean_ms": l["mean_ms"],
                    "samples_ms": l["samples_ms"],
                    "process_wall_median_ms": l["process_wall_median_ms"],
                    "process_wall_samples_ms": l["process_wall_samples_ms"],
                    "timeout_count": l["timeout_count"],
                    "fol_independent_check": l["fol_independent_check"],
                    "native_dogwood_cross_replay": cross_replay_by_id.get(spec.id),
                    "error": l["error"],
                    "soundness_mismatch": l_mm,
                },
            }
        )

    assert grimsel_mismatches == 0, f"Grimsel soundness mismatches: {grimsel_mismatches}"
    assert legos_mismatches == 0, f"LEGOS/IBSC soundness mismatches: {legos_mismatches}"

    # 5. Aggregate summary metrics
    pos_problems = [p for p in combined_problems if p["expected_verdict"] == "unbounded_unsat"]
    neg_problems = [p for p in combined_problems if p["expected_verdict"] == "sat"]

    g_ce_lens = [
        p["grimsel"]["replayed_event_count"]
        for p in neg_problems
        if p["grimsel"]["replayed_event_count"] is not None
    ]
    l_ce_lens = [
        p["legos_ibsc"]["model_event_count"]
        for p in neg_problems
        if p["legos_ibsc"]["model_event_count"] is not None
    ]

    g_suite_totals = summarize_suite_totals([p["grimsel"]["samples_ms"] for p in combined_problems])
    l_suite_totals = summarize_suite_totals([p["legos_ibsc"]["samples_ms"] for p in combined_problems])
    l_proc_totals = summarize_suite_totals(
        [p["legos_ibsc"]["process_wall_samples_ms"] for p in combined_problems]
    )

    g_per_prob_meds = sorted(p["grimsel"]["median_ms"] for p in combined_problems)
    l_per_prob_meds = sorted(p["legos_ibsc"]["median_ms"] for p in combined_problems)

    by_category: Dict[str, Any] = {}
    for cat_id in ("C1", "C2", "C3", "C4", "C5"):
        cat_items = [p for p in combined_problems if p["category_id"] == cat_id]
        by_category[cat_id] = {
            "category_name": cat_items[0]["category_name"],
            "total": len(cat_items),
            "grimsel_unbounded_proved": sum(1 for p in cat_items if p["grimsel"]["verdict"] == "unbounded_proved"),
            "grimsel_bounded_inconclusive": sum(1 for p in cat_items if p["grimsel"]["verdict"] == "bounded_inconclusive"),
            "grimsel_sat_verified_replay": sum(1 for p in cat_items if p["grimsel"]["verdict"] == "sat_verified_replay"),
            "grimsel_total_median_ms": round3(sum(p["grimsel"]["median_ms"] for p in cat_items)),
            "legos_unbounded_unsat": sum(1 for p in cat_items if p["legos_ibsc"]["verdict"] == "unbounded_unsat"),
            "legos_bounded_unsat": sum(1 for p in cat_items if p["legos_ibsc"]["verdict"] == "bounded_unsat"),
            "legos_sat": sum(1 for p in cat_items if p["legos_ibsc"]["verdict"] == "sat"),
            "legos_total_median_ms": round3(sum(p["legos_ibsc"]["median_ms"] for p in cat_items)),
        }

    rust_meta = grimsel_raw["metadata"]
    payload = {
        "metadata": {
            "git_commit": rust_meta["git_commit"],
            "git_dirty": rust_meta["git_dirty"],
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "rustc_version": rust_meta["rustc_version"],
            "cvc5_version": rust_meta["cvc5_version"],
            "grimsel_profile": rust_meta["profile"],
            "ibsc_upstream_repo": "https://github.com/agithubuserseva/IBSC",
            "ibsc_commit": ibsc_versions["ibsc_commit"],
            "ibsc_local_patches": "none (unmodified upstream checkout)",
            "python_version": ibsc_versions["python_version"],
            "z3_version": ibsc_versions["z3_version"],
            "pysmt_version": ibsc_versions["pysmt_version"],
            "timeout_ms": args.timeout_ms,
            "internal_solver_timeouts_ms": {
                "grimsel_cvc5_tlimit_per_ms": args.timeout_ms,
                "grimsel_tokio_wall_timeout_ms": args.timeout_ms,
                "legos_z3_timeout_ms": args.timeout_ms,
                "legos_subprocess_wall_timeout_ms": args.timeout_ms,
            },
            "sampling": {
                "warmup_runs": args.warmup,
                "measured_runs": args.runs,
            },
            "host_info": rust_meta["host_info"],
        },
        "comparison_methodology": {
            "common_fragment_clock_semantics": (
                "Both tools evaluate finite traces ending at a unique terminal decision event under "
                "strictly increasing integer timestamps (Dogwood ClockDiscipline::StrictTicks with zero "
                "hidden partition pins <=> LEGOS/IBSC strict-tick pairwise distinct-timestamp and "
                "strictly-preceding-history axioms). Under StrictTicks, event order j < k coincides "
                "with timestamp order t_j < t_k, giving a lossless symbol-for-symbol bijection across "
                "windows, nested formerly chains, since revocation, cross-event bindings, and small-k counts."
            ),
            "bound_and_volume_definition_contrast": {
                "legos_ibsc": (
                    "LEGOS/IBSC (Feng et al., CAV 2023) performs iterative domain / event-volume expansion "
                    "(vol_bound = 10000, action_iteration_bound = 1000, minimized = True, final_min_solution = True). "
                    "Its `reached_bound_or_volume` measures the Skolemized event-instance domain size / trace volume b "
                    "at termination: an UNSAT result on the relaxed check without temporary-action closure certifies "
                    "unbounded UNSAT over arbitrary trace volumes, whereas hitting vol_bound yields `bounded_unsat`."
                ),
                "grimsel_analyzer": (
                    "Grimsel Analyzer combines temporal stratified abstraction with a four-tier decidability "
                    "classifier (Tier-0 zero-history, Tier-1 abstract over-approximation, Tier-2 unbounded exact "
                    "decision procedures FlatMultiplicity / BapaDistinct / SmallTraceMem0 / PropositionalClockMonitor / "
                    "HorizonDensityBounded, and Tier-3 bounded history-length K fallback with K=8 default) plus "
                    "mandatory native Dogwood Authorizer replay (`VerifiedReplay`) for all SAT witnesses. "
                    "Its history bound K counts discrete historical event steps before the terminal decision event, "
                    "not LEGOS object-domain volume b."
                ),
            },
            "timing_protocol": (
                "Both tools are evaluated sequentially without mutual CPU contention using 1 warmup + "
                "5 independent measured runs per problem under a unified 60_000 ms wall-clock budget. "
                "Grimsel times in-process Release compilation + check_implies (including cvc5 subprocess solving "
                "and native Dogwood replay). LEGOS/IBSC runs each sample in a fresh isolated Python subprocess "
                "to eliminate global-state leakage and records both solver-internal timing (problem construction + "
                "check_property_refining with pre-imported PySMT/Z3, matching upstream IBSC benchmarks) and "
                "full subprocess wall-clock time (`process_wall_median_ms`)."
            ),
        },
        "summary": {
            "total_problems": len(combined_problems),
            "positive_unbounded_unsat_problems": len(pos_problems),
            "negative_sat_problems": len(neg_problems),
            "grimsel": {
                "unbounded_proved_count": sum(1 for p in pos_problems if p["grimsel"]["verdict"] == "unbounded_proved"),
                "bounded_inconclusive_count": sum(1 for p in pos_problems if p["grimsel"]["verdict"] == "bounded_inconclusive"),
                "sat_verified_replay_count": sum(1 for p in neg_problems if p["grimsel"]["verdict"] == "sat_verified_replay"),
                "timeout_problem_count": sum(1 for p in combined_problems if p["grimsel"]["verdict"] == "timeout"),
                "total_timeout_samples": sum(p["grimsel"]["timeout_count"] for p in combined_problems),
                "counterexample_events_median": round3(statistics.median(g_ce_lens)) if g_ce_lens else None,
                "counterexample_events_max": max(g_ce_lens) if g_ce_lens else None,
                "total_wall_median_ms": g_suite_totals["median_ms"],
                "total_wall_iqr_ms": g_suite_totals["iqr_ms"],
                "total_wall_samples_ms": g_suite_totals["samples_ms"],
                "per_problem_median_ms_median": round3(percentile_sorted(g_per_prob_meds, 0.50)),
                "soundness_mismatches": grimsel_mismatches,
            },
            "legos_ibsc": {
                "unbounded_unsat_count": sum(1 for p in pos_problems if p["legos_ibsc"]["verdict"] == "unbounded_unsat"),
                "bounded_unsat_count": sum(1 for p in pos_problems if p["legos_ibsc"]["verdict"] == "bounded_unsat"),
                "sat_count": sum(1 for p in neg_problems if p["legos_ibsc"]["verdict"] == "sat"),
                "timeout_problem_count": sum(1 for p in combined_problems if p["legos_ibsc"]["verdict"] == "timeout"),
                "total_timeout_samples": sum(p["legos_ibsc"]["timeout_count"] for p in combined_problems),
                "error_count": sum(1 for p in combined_problems if p["legos_ibsc"]["verdict"] == "error"),
                "counterexample_events_median": round3(statistics.median(l_ce_lens)) if l_ce_lens else None,
                "counterexample_events_max": max(l_ce_lens) if l_ce_lens else None,
                "total_wall_median_ms": l_suite_totals["median_ms"],
                "total_wall_iqr_ms": l_suite_totals["iqr_ms"],
                "total_wall_samples_ms": l_suite_totals["samples_ms"],
                "process_wall_total_median_ms": l_proc_totals["median_ms"],
                "process_wall_total_iqr_ms": l_proc_totals["iqr_ms"],
                "per_problem_median_ms_median": round3(percentile_sorted(l_per_prob_meds, 0.50)),
                "soundness_mismatches": legos_mismatches,
            },
            "bidirectional_equivalence_verification": {
                "grimsel_sat_verified_by_independent_fol_evaluator": grimsel_fol_verified,
                "legos_sat_verified_by_independent_fol_evaluator": legos_fol_verified,
                "legos_sat_cross_replayed_in_native_dogwood": legos_dogwood_verified,
                "expected_sat_count": len(neg_problems),
                "all_counterexamples_bidirectionally_verified": (
                    grimsel_fol_verified == len(neg_problems)
                    and legos_fol_verified == len(neg_problems)
                    and legos_dogwood_verified == len(neg_problems)
                ),
            },
            "by_category": by_category,
        },
        "problems": combined_problems,
    }

    serialized = json.dumps(payload, indent=2)
    # Hard safety check against local absolute home-directory path leakage
    forbidden_prefixes = ["/home/", "/Users/"]
    runtime_home = str(Path.home())
    if runtime_home and runtime_home != "/" and runtime_home not in forbidden_prefixes:
        forbidden_prefixes.append(runtime_home)
    for prefix in forbidden_prefixes:
        if prefix in serialized:
            raise RuntimeError(f"Output JSON leaked local path prefix {prefix!r}!")

    out_file = Path(args.output)
    out_file.parent.mkdir(parents=True, exist_ok=True)
    out_file.write_text(serialized + "\n", encoding="utf-8")
    print(f"\n[done] Wrote comparison report to {out_file}", flush=True)
    print(
        f"[summary] Grimsel: unbounded={payload['summary']['grimsel']['unbounded_proved_count']}/10, "
        f"bounded={payload['summary']['grimsel']['bounded_inconclusive_count']}/10, "
        f"sat={payload['summary']['grimsel']['sat_verified_replay_count']}/10, "
        f"total_median={payload['summary']['grimsel']['total_wall_median_ms']} ms | "
        f"LEGOS/IBSC: unbounded={payload['summary']['legos_ibsc']['unbounded_unsat_count']}/10, "
        f"bounded={payload['summary']['legos_ibsc']['bounded_unsat_count']}/10, "
        f"sat={payload['summary']['legos_ibsc']['sat_count']}/10, "
        f"total_median={payload['summary']['legos_ibsc']['total_wall_median_ms']} ms",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
