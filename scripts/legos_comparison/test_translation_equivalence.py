#!/usr/bin/env python3
"""Translation equivalence, FOL* evaluator, and hygiene verification tests for
the Grimsel Analyzer vs. LEGOS/IBSC common-fragment comparison suite.

Run with:
    python3 -m unittest discover -s scripts/legos_comparison -p 'test_*.py' -v
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import unittest
from pathlib import Path

sys.dont_write_bytecode = True

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[1]
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from problems import COMMON_PROBLEMS, PROBLEMS_BY_ID, evaluate_trace_fol, parse_ibsc_trace


class TestProblemCatalogAndSync(unittest.TestCase):
    def test_20_problems_balanced_across_5_categories(self) -> None:
        self.assertEqual(len(COMMON_PROBLEMS), 20)
        by_cat = {}
        for p in COMMON_PROBLEMS:
            by_cat.setdefault(p.category_id, []).append(p.expected_verdict)
        self.assertEqual(set(by_cat.keys()), {"C1", "C2", "C3", "C4", "C5"})
        for cat, verdicts in by_cat.items():
            self.assertEqual(verdicts.count("unbounded_unsat"), 2, f"{cat} UNSAT count")
            self.assertEqual(verdicts.count("sat"), 2, f"{cat} SAT count")

    def test_problem_ids_match_rust_eval_legos_common(self) -> None:
        rust_path = REPO_ROOT / "crates/grimsel-analyzer/tests/eval_legos_common.rs"
        rust_src = rust_path.read_text(encoding="utf-8")
        rust_ids = re.findall(r'id:\s*"(c[1-5]_[^"]+)"', rust_src)
        py_ids = [p.id for p in COMMON_PROBLEMS]
        self.assertEqual(rust_ids, py_ids, "Rust and Python problem ID lists must match exactly")

    def test_no_local_home_path_leakage_in_files(self) -> None:
        home_path_re = re.compile(r"/(?:home|Users)/[A-Za-z0-9._-]+")
        runtime_home = str(Path.home())
        files = list(SCRIPT_DIR.glob("*.py")) + list(SCRIPT_DIR.glob("*.md"))
        files.append(REPO_ROOT / "crates/grimsel-analyzer/tests/eval_legos_common.rs")
        for f in files:
            content = f.read_text(encoding="utf-8")
            match = home_path_re.search(content)
            self.assertIsNone(
                match,
                f"Local home path leaked in {f.name}: {match.group(0) if match else ''}",
            )
            if runtime_home and runtime_home != "/":
                self.assertNotIn(
                    runtime_home,
                    content,
                    f"Runtime home directory path leaked in {f.name}",
                )


class TestIndependentFolEvaluator(unittest.TestCase):
    def test_strict_ticks_violation_rejected(self) -> None:
        trace = [
            {"timestamp": 10, "action": "Login", "kind": "notice", "input": {"user_id": "u0"}, "output": {}},
            {"timestamp": 10, "action": "Read", "kind": "request", "input": {"user_id": "u0"}, "output": {}},
        ]
        res = evaluate_trace_fol("c1_03_window_30s_not_implies_10s", trace)
        self.assertFalse(res["valid_trace"])

    def test_c1_window_boundary_exact(self) -> None:
        # Gap 10s: inside both 30s and 10s -> does NOT violate c1_03
        t_in = [
            {"timestamp": 20, "action": "Login", "kind": "notice", "input": {"user_id": 0}, "output": {}},
            {"timestamp": 30, "action": "Read", "kind": "request", "input": {"user_id": 0}, "output": {}},
        ]
        self.assertFalse(evaluate_trace_fol("c1_03_window_30s_not_implies_10s", t_in)["violates_implication"])
        # Gap 11s: inside 30s, outside 10s -> violates c1_03
        t_gap = [
            {"timestamp": 19, "action": "Login", "kind": "notice", "input": {"user_id": 0}, "output": {}},
            {"timestamp": 30, "action": "Read", "kind": "request", "input": {"user_id": 0}, "output": {}},
        ]
        self.assertTrue(evaluate_trace_fol("c1_03_window_30s_not_implies_10s", t_gap)["violates_implication"])

    def test_c2_causal_order_reversal(self) -> None:
        # Approve BEFORE Auth violates causal ordering
        bad = [
            {"timestamp": 1, "action": "Approve", "kind": "notice", "input": {"user_id": "u"}, "output": {}},
            {"timestamp": 2, "action": "Auth", "kind": "notice", "input": {"user_id": "u"}, "output": {}},
            {"timestamp": 3, "action": "Transfer", "kind": "request", "input": {"user_id": "u"}, "output": {}},
        ]
        self.assertTrue(evaluate_trace_fol("c2_03_unordered_approve_before_auth_bug", bad)["violates_implication"])
        # Auth BEFORE Approve satisfies Q
        good = [
            {"timestamp": 1, "action": "Auth", "kind": "notice", "input": {"user_id": "u"}, "output": {}},
            {"timestamp": 2, "action": "Approve", "kind": "notice", "input": {"user_id": "u"}, "output": {}},
            {"timestamp": 3, "action": "Transfer", "kind": "request", "input": {"user_id": "u"}, "output": {}},
        ]
        self.assertFalse(evaluate_trace_fol("c2_03_unordered_approve_before_auth_bug", good)["violates_implication"])

    def test_c3_since_revoke_and_regrant(self) -> None:
        # Login -> Revoke -> Read violates c3_03
        revoked = [
            {"timestamp": 1, "action": "Login", "kind": "notice", "input": {"user_id": 7}, "output": {}},
            {"timestamp": 2, "action": "Revoke", "kind": "notice", "input": {"user_id": 7}, "output": {}},
            {"timestamp": 3, "action": "Read", "kind": "request", "input": {"user_id": 7}, "output": {}},
        ]
        self.assertTrue(evaluate_trace_fol("c3_03_login_without_revocation_guard_bug", revoked)["violates_implication"])
        # Revoke -> Grant -> Read violates c3_04 (re-grant reopens session despite earlier revoke)
        regranted = [
            {"timestamp": 1, "action": "Revoke", "kind": "notice", "input": {"user_id": 7}, "output": {}},
            {"timestamp": 2, "action": "Grant", "kind": "notice", "input": {"user_id": 7}, "output": {}},
            {"timestamp": 3, "action": "Read", "kind": "request", "input": {"user_id": 7}, "output": {}},
        ]
        self.assertTrue(evaluate_trace_fol("c3_04_regrant_after_revoke_reopens_session", regranted)["violates_implication"])

    def test_c4_cross_event_token_join(self) -> None:
        mismatch = [
            {"timestamp": 1, "action": "VerifyDoc", "kind": "response", "input": {"doc_id": "d1"}, "output": {"token_id": "t1"}},
            {"timestamp": 2, "action": "ApproveDoc", "kind": "response", "input": {"doc_id": "d1"}, "output": {"token_id": "t2"}},
            {"timestamp": 3, "action": "Read", "kind": "request", "input": {"doc_id": "d1"}, "output": {}},
        ]
        self.assertTrue(evaluate_trace_fol("c4_04_split_exists_token_mismatch_bug", mismatch)["violates_implication"])
        matched = [
            {"timestamp": 1, "action": "VerifyDoc", "kind": "response", "input": {"doc_id": "d1"}, "output": {"token_id": "t1"}},
            {"timestamp": 2, "action": "ApproveDoc", "kind": "response", "input": {"doc_id": "d1"}, "output": {"token_id": "t1"}},
            {"timestamp": 3, "action": "Read", "kind": "request", "input": {"doc_id": "d1"}, "output": {}},
        ]
        self.assertFalse(evaluate_trace_fol("c4_04_split_exists_token_mismatch_bug", matched)["violates_implication"])

    def test_c5_counting_and_mutex_gap(self) -> None:
        gap = [
            {"timestamp": 0, "action": "Export", "kind": "notice", "input": {"user_id": 1}, "output": {}},
            {"timestamp": 59, "action": "Write", "kind": "notice", "input": {"user_id": 1}, "output": {}},
            {"timestamp": 60, "action": "Write", "kind": "notice", "input": {"user_id": 1}, "output": {}},
            {"timestamp": 61, "action": "Read", "kind": "request", "input": {"user_id": 1}, "output": {}},
        ]
        self.assertTrue(evaluate_trace_fol("c5_04_count2_write_mutex_window_gap", gap)["violates_implication"])

    def test_parse_ibsc_trace_response_fields(self) -> None:
        raw = [
            "@0 VerifyDoc(doc_id=0, token_id=1)",
            "@1 ApproveDoc(doc_id=0, token_id=2)",
            "@2 Read(doc_id=0)",
        ]
        evs = parse_ibsc_trace("c4_04_split_exists_token_mismatch_bug", raw)
        self.assertEqual(len(evs), 3)
        self.assertEqual(evs[0]["kind"], "response")
        self.assertEqual(evs[0]["input"], {"doc_id": 0})
        self.assertEqual(evs[0]["output"], {"token_id": 1})
        self.assertTrue(evaluate_trace_fol("c4_04_split_exists_token_mismatch_bug", evs)["violates_implication"])


class TestLiveIbscEquivalenceSmoke(unittest.TestCase):
    def test_all_20_problems_in_isolated_ibsc_env(self) -> None:
        ibsc_python = os.environ.get("IBSC_PYTHON", "/tmp/ibsc-env/venv/bin/python")
        ibsc_repo = os.environ.get("IBSC_REPO", "/tmp/ibsc-env/IBSC")
        if not (Path(ibsc_python).exists() and Path(ibsc_repo).exists()):
            self.skipTest("Isolated IBSC environment not installed at /tmp/ibsc-env/")

        worker = str(SCRIPT_DIR / "ibsc_worker.py")
        for spec in COMMON_PROBLEMS:
            res = subprocess.run(
                [ibsc_python, "-B", worker, "--ibsc-repo", ibsc_repo, "--problem", spec.id],
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertEqual(res.returncode, 0, f"{spec.id}: {res.stderr}")
            data = json.loads(res.stdout.strip().splitlines()[-1])
            self.assertEqual(data["verdict"], spec.expected_verdict, f"{spec.id}: {data}")
            if spec.expected_verdict == "sat":
                self.assertIsNotNone(data["fol_independent_check"])
                self.assertTrue(data["fol_independent_check"]["valid_trace"])
                self.assertTrue(data["fol_independent_check"]["violates_implication"])


if __name__ == "__main__":
    unittest.main()
