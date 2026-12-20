"""Isolated single-sample worker for upstream LEGOS/IBSC (`agithubuserseva/IBSC`).

Invoked as a fresh subprocess per measurement sample by `run_legos_comparison.py`
to guarantee:
  1. Zero mutable global-state leakage across IBSC runs (`Exists.Temp_ACTs`,
     `Forall.pending_defs`, `Action.collect_list`, PySMT environment).
  2. Strict OS-level wall-clock timeout enforcement matching Grimsel Analyzer.
  3. Accurate timing of problem construction + `check_property_refining(...)`
     without charging Python interpreter startup overhead.
"""

from __future__ import annotations

import argparse
import contextlib
import io
import json
import os
import re
import sys
import time
import warnings
from pathlib import Path
from typing import Any, Dict, List, Optional

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from problems import build_ibsc_problem, evaluate_trace_fol, parse_ibsc_trace


def parse_ibsc_stdout(stdout_text: str) -> Dict[str, Any]:
    """Parse canonical stdout emitted by upstream `Analyzer/analyzer.py::check_property_refining`."""
    lines = [ln.rstrip("\r\n") for ln in stdout_text.splitlines()]

    verdict = "error"
    domain_size: Optional[int] = None
    vol: Optional[int] = None
    max_round: int = 0
    cegar_additions: int = 0
    domain_expansions: int = 0
    trace_lines: List[str] = []

    in_final_trace = False
    for line in lines:
        stripped = line.strip()
        if stripped.isdigit():
            max_round = max(max_round, int(stripped))
        elif stripped == "need to add more rules":
            cegar_additions += 1
        elif stripped == "need to increase domain":
            domain_expansions += 1
        elif stripped.startswith("domain size "):
            m = re.match(r"^domain size\s+(\d+)$", stripped)
            if m:
                domain_size = int(m.group(1))
        elif stripped.startswith("current domain "):
            m = re.match(r"^current domain\s+(\d+)$", stripped)
            if m:
                domain_size = max(domain_size or 0, int(m.group(1)))
        elif stripped == "unsat":
            verdict = "unbounded_unsat"
            in_final_trace = False
        elif stripped in ("bounded UNSAT", "reaching limit, bounded unsat"):
            verdict = "bounded_unsat"
            in_final_trace = False
        elif stripped == "find trace":
            verdict = "sat"
            in_final_trace = True
            trace_lines = []
        elif in_final_trace:
            if stripped.startswith("vol:"):
                m = re.match(r"^vol:\s*(\d+)$", stripped)
                if m:
                    vol = int(m.group(1))
                in_final_trace = False
            elif stripped.startswith("@"):
                trace_lines.append(stripped)

    return {
        "verdict": verdict,
        "domain_size": domain_size,
        "vol": vol,
        "max_round": max_round,
        "cegar_rule_additions": cegar_additions,
        "domain_expansions": domain_expansions,
        "raw_trace_lines": trace_lines,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run one upstream LEGOS/IBSC query in isolation.")
    parser.add_argument("--ibsc-repo", required=True, help="Path to cloned upstream IBSC repo.")
    parser.add_argument("--problem", required=True, help="Common problem ID.")
    parser.add_argument("--vol-bound", type=int, default=10000, help="IBSC vol_bound (upstream unbound default: 10000).")
    parser.add_argument("--z3-timeout-ms", type=int, default=60000, help="Optional Z3 per-check timeout (ms).")
    parser.add_argument("--no-final-min", action="store_true", help="Disable final_min_solution in check_property_refining.")
    args = parser.parse_args()

    warnings.filterwarnings("ignore", category=UserWarning)

    analyzer_dir = os.path.join(args.ibsc_repo, "Analyzer")
    if analyzer_dir not in sys.path:
        sys.path.insert(0, analyzer_dir)

    # Pre-import PySMT, Z3, and IBSC Analyzer modules before solver timing starts
    import pysmt  # noqa: F401
    import z3  # noqa: F401
    import analyzer as ibsc_analyzer

    # Set Z3 internal solver timeout so single check() calls respect the unified budget
    try:
        z3.set_param("timeout", int(args.z3_timeout_ms))
    except Exception:
        pass

    buf = io.StringIO()
    err_msg: Optional[str] = None
    t0 = time.perf_counter()
    try:
        prop, complete_rules, ACTION, state_action = build_ibsc_problem(args.problem)
        with contextlib.redirect_stdout(buf):
            ibsc_analyzer.check_property_refining(
                prop,
                set(),
                complete_rules,
                ACTION,
                state_action,
                minimized=True,
                vol_bound=args.vol_bound,
                min_solution=False,
                final_min_solution=not args.no_final_min,
            )
    except Exception as exc:  # pragma: no cover - defensive reporting
        err_msg = f"{type(exc).__name__}: {exc}"
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    raw_out = buf.getvalue()
    parsed = parse_ibsc_stdout(raw_out)
    if err_msg is not None:
        parsed["verdict"] = "error"

    model_events: Optional[List[Dict[str, Any]]] = None
    fol_check: Optional[Dict[str, Any]] = None
    if parsed["verdict"] == "sat":
        try:
            model_events = parse_ibsc_trace(args.problem, parsed["raw_trace_lines"])
            fol_check = evaluate_trace_fol(args.problem, model_events)
        except Exception as exc:
            err_msg = f"TraceParseOrEvalError: {exc}"
            parsed["verdict"] = "error"

    # Determine reached bound/volume metric clearly according to IBSC semantics
    if parsed["verdict"] == "unbounded_unsat":
        reached_metric = parsed["domain_size"]
    elif parsed["verdict"] == "sat":
        reached_metric = parsed["vol"] if parsed["vol"] is not None else (len(model_events) if model_events else None)
    elif parsed["verdict"] == "bounded_unsat":
        reached_metric = args.vol_bound
    else:
        reached_metric = parsed["domain_size"]

    out = {
        "problem_id": args.problem,
        "verdict": parsed["verdict"],
        "elapsed_ms": round(elapsed_ms, 3),
        "reached_bound_or_volume": reached_metric,
        "domain_size": parsed["domain_size"],
        "model_event_count": len(model_events) if model_events is not None else parsed["vol"],
        "max_round": parsed["max_round"],
        "cegar_rule_additions": parsed["cegar_rule_additions"],
        "domain_expansions": parsed["domain_expansions"],
        "vol_bound_configured": args.vol_bound,
        "model_events": model_events,
        "fol_independent_check": fol_check,
        "error": err_msg,
    }
    print(json.dumps(out))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
