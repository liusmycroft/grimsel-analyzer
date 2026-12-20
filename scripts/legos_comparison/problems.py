"""Canonical definitions of the 20 common-fragment temporal policy problems
for head-to-head comparison between Grimsel Analyzer (Dogwood) and LEGOS/IBSC
(Feng et al., CAV 2023).

All 20 problems reside strictly in the lossless common semantic fragment under
unique strictly increasing integer timestamps (Dogwood `ClockDiscipline::StrictTicks`
<=> LEGOS/IBSC strict-tick trace invariants with a unique terminal decision event).

Identifier sort correspondence:
  - In Dogwood/Cedar, opaque identifiers (`user_id`, `account_id`, `doc_id`, `token_id`)
    use idiomatic `String` (pure equality/disequality on countably infinite Sigma*).
  - In upstream LEGOS/IBSC (PySMT + Z3), PySMT's Z3 converter rejects `STRING` symbols,
    so upstream IBSC models all opaque IDs as `INT` (`lower_bound=0`, pure equality/disequality
    on countably infinite Z>=0).
  - Because no problem applies arithmetic, ordering, or string operations to identifier
    fields, pure equality over Sigma* and Z>=0 is aleph_0-categorical, with canonical
    injection `n <-> "id_{n}"` verified via bidirectional counterexample cross-replay.
"""

from __future__ import annotations

import re
import sys
from dataclasses import dataclass, field
from typing import Any, Callable, Dict, List, Tuple

sys.dont_write_bytecode = True


@dataclass(frozen=True)
class ActionSpec:
    name: str
    kind: str  # "request", "notice", or "response"
    input_fields: Tuple[str, ...]
    output_fields: Tuple[str, ...] = ()

    @property
    def all_data_fields(self) -> Tuple[str, ...]:
        return self.input_fields + self.output_fields


@dataclass(frozen=True)
class CommonProblemSpec:
    id: str
    category_id: str
    category_name: str
    expected_verdict: str  # "unbounded_unsat" or "sat"
    decision_action: str
    description: str
    dogwood_p_summary: str
    dogwood_q_summary: str
    legos_p_summary: str
    legos_q_summary: str
    symbol_mapping: Tuple[str, ...]
    actions: Tuple[ActionSpec, ...]


COMMON_PROBLEMS: Tuple[CommonProblemSpec, ...] = (
    # ==== Category 1: Window Inclusion & Temporal Implication ====
    CommonProblemSpec(
        id="c1_01_window_10s_implies_30s",
        category_id="C1",
        category_name="Window Inclusion & Temporal Implication",
        expected_verdict="unbounded_unsat",
        decision_action="Read",
        description="Login within 10s implies Login within 30s for same user_id",
        dogwood_p_summary='formerly within 10s Login::notice{ input.user_id: context.input.user_id }',
        dogwood_q_summary='formerly within 30s Login::notice{ input.user_id: context.input.user_id }',
        legos_p_summary="exists l:Login. l.user_id = d.user_id & d.time - 10 <= l.time < d.time",
        legos_q_summary="exists l:Login. l.user_id = d.user_id & d.time - 30 <= l.time < d.time",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::Login::notice(input.user_id) <-> Login(user_id, time)",
            "formerly within W E <-> exist(E, e >= d.time - W & e < d)",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Login", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c1_02_multi_window_conj_monotonicity",
        category_id="C1",
        category_name="Window Inclusion & Temporal Implication",
        expected_verdict="unbounded_unsat",
        decision_action="Read",
        description="(Login within 10s && Mfa within 20s) implies (Login within 30s && Mfa within 60s)",
        dogwood_p_summary='formerly within 10s Login{user_id} && formerly within 20s Mfa{user_id}',
        dogwood_q_summary='formerly within 30s Login{user_id} && formerly within 60s Mfa{user_id}',
        legos_p_summary="(exists l:Login in [d-10,d)) & (exists m:Mfa in [d-20,d))",
        legos_q_summary="(exists l:Login in [d-30,d)) & (exists m:Mfa in [d-60,d))",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::Login::notice(input.user_id) <-> Login(user_id, time)",
            "App::Action::Mfa::notice(input.user_id) <-> Mfa(user_id, time)",
            "Conjunction && <-> AND(...); monotone window bounds 10<=30, 20<=60",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Login", "notice", ("user_id",)),
            ActionSpec("Mfa", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c1_03_window_30s_not_implies_10s",
        category_id="C1",
        category_name="Window Inclusion & Temporal Implication",
        expected_verdict="sat",
        decision_action="Read",
        description="Login within 30s does NOT imply Login within 10s (stale login gap 11..30s)",
        dogwood_p_summary='formerly within 30s Login::notice{ input.user_id: context.input.user_id }',
        dogwood_q_summary='formerly within 10s Login::notice{ input.user_id: context.input.user_id }',
        legos_p_summary="exists l:Login. l.user_id = d.user_id & d.time - 30 <= l.time < d.time",
        legos_q_summary="exists l:Login. l.user_id = d.user_id & d.time - 10 <= l.time < d.time",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::Login::notice(input.user_id) <-> Login(user_id, time)",
            "Reverse window inclusion: SAT witness places Login in [d-30, d-11]",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Login", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c1_04_window_gap_disjunction",
        category_id="C1",
        category_name="Window Inclusion & Temporal Implication",
        expected_verdict="sat",
        decision_action="Read",
        description="Login within 60s does NOT imply (Login within 20s || Mfa within 20s)",
        dogwood_p_summary='formerly within 60s Login{user_id}',
        dogwood_q_summary='formerly within 20s Login{user_id} || formerly within 20s Mfa{user_id}',
        legos_p_summary="exists l:Login in [d-60,d)",
        legos_q_summary="(exists l:Login in [d-20,d)) | (exists m:Mfa in [d-20,d))",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::Login::notice(input.user_id) <-> Login(user_id, time)",
            "App::Action::Mfa::notice(input.user_id) <-> Mfa(user_id, time)",
            "Disjunction || <-> OR(...); SAT witness places Login in [d-60, d-21] with no Mfa",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Login", "notice", ("user_id",)),
            ActionSpec("Mfa", "notice", ("user_id",)),
        ),
    ),
    # ==== Category 2: Approval Chains & Causal Ordering ====
    CommonProblemSpec(
        id="c2_01_single_approval_chain_implies_auth",
        category_id="C2",
        category_name="Approval Chains & Causal Ordering",
        expected_verdict="unbounded_unsat",
        decision_action="Transfer",
        description="Auth -> Approve (60s -> 30s) implies Auth within 90s && Approve within 30s",
        dogwood_p_summary='formerly within 30s (Approve{user_id} && formerly within 60s Auth{user_id})',
        dogwood_q_summary='formerly within 90s Auth{user_id} && formerly within 30s Approve{user_id}',
        legos_p_summary="exists ap:Approve in [d-30,d). exists au:Auth in [ap-60,ap)",
        legos_q_summary="(exists au:Auth in [d-90,d)) & (exists ap:Approve in [d-30,d))",
        symbol_mapping=(
            "App::Action::Transfer::request(input.user_id) <-> Transfer(user_id, time)",
            "App::Action::Auth::notice(input.user_id) <-> Auth(user_id, time)",
            "App::Action::Approve::notice(input.user_id) <-> Approve(user_id, time)",
            "Nested formerly within W2 (B && formerly within W1 A) <-> exist(B, in [d-W2,d) & exist(A, in [b-W1,b)))",
        ),
        actions=(
            ActionSpec("Transfer", "request", ("user_id",)),
            ActionSpec("Auth", "notice", ("user_id",)),
            ActionSpec("Approve", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c2_02_two_step_approval_chain_monotonicity",
        category_id="C2",
        category_name="Approval Chains & Causal Ordering",
        expected_verdict="unbounded_unsat",
        decision_action="Transfer",
        description="Two-step Auth -> Review -> Approve (30s/30s/30s) implies Review(60s)<-Auth(60s) && Auth(90s)",
        dogwood_p_summary='formerly within 30s (Approve && formerly within 30s (Review && formerly within 30s Auth))',
        dogwood_q_summary='formerly within 60s (Review && formerly within 60s Auth) && formerly within 90s Auth',
        legos_p_summary="exists ap in [d-30,d). exists rv in [ap-30,ap). exists au in [rv-30,rv)",
        legos_q_summary="(exists rv in [d-60,d). exists au in [rv-60,rv)) & (exists au in [d-90,d))",
        symbol_mapping=(
            "App::Action::Transfer::request(input.user_id) <-> Transfer(user_id, time)",
            "App::Action::{Auth,Review,Approve}::notice(input.user_id) <-> {Auth,Review,Approve}(user_id, time)",
            "3-level nested formerly <-> 3-level nested exist with strict timestamps au < rv < ap < d",
        ),
        actions=(
            ActionSpec("Transfer", "request", ("user_id",)),
            ActionSpec("Auth", "notice", ("user_id",)),
            ActionSpec("Review", "notice", ("user_id",)),
            ActionSpec("Approve", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c2_03_unordered_approve_before_auth_bug",
        category_id="C2",
        category_name="Approval Chains & Causal Ordering",
        expected_verdict="sat",
        decision_action="Transfer",
        description="Unordered (Approve && Auth within 60s) violates causal order Auth before Approve",
        dogwood_p_summary='formerly within 60s Approve{user_id} && formerly within 60s Auth{user_id}',
        dogwood_q_summary='formerly within 60s (Approve{user_id} && formerly within 60s Auth{user_id})',
        legos_p_summary="(exists ap in [d-60,d)) & (exists au in [d-60,d))",
        legos_q_summary="exists ap in [d-60,d). exists au in [ap-60,ap)",
        symbol_mapping=(
            "App::Action::Transfer::request(input.user_id) <-> Transfer(user_id, time)",
            "App::Action::{Auth,Approve}::notice(input.user_id) <-> {Auth,Approve}(user_id, time)",
            "SAT witness places Approve strictly before Auth (ap < au < d)",
        ),
        actions=(
            ActionSpec("Transfer", "request", ("user_id",)),
            ActionSpec("Auth", "notice", ("user_id",)),
            ActionSpec("Approve", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c2_04_two_step_chain_window_overflow",
        category_id="C2",
        category_name="Approval Chains & Causal Ordering",
        expected_verdict="sat",
        decision_action="Transfer",
        description="Two-step Auth -> Review -> Approve (60s/60s/30s = 150s reach) violates Auth within 100s",
        dogwood_p_summary='formerly within 30s (Approve && formerly within 60s (Review && formerly within 60s Auth))',
        dogwood_q_summary='formerly within 100s Auth{user_id}',
        legos_p_summary="exists ap in [d-30,d). exists rv in [ap-60,ap). exists au in [rv-60,rv)",
        legos_q_summary="exists au in [d-100,d)",
        symbol_mapping=(
            "App::Action::Transfer::request(input.user_id) <-> Transfer(user_id, time)",
            "App::Action::{Auth,Review,Approve}::notice(input.user_id) <-> {Auth,Review,Approve}(user_id, time)",
            "SAT witness chains gaps summing > 100s and <= 150s",
        ),
        actions=(
            ActionSpec("Transfer", "request", ("user_id",)),
            ActionSpec("Auth", "notice", ("user_id",)),
            ActionSpec("Review", "notice", ("user_id",)),
            ActionSpec("Approve", "notice", ("user_id",)),
        ),
    ),
    # ==== Category 3: `since` Revocation & Session Validity ====
    CommonProblemSpec(
        id="c3_01_since_session_window_monotonicity",
        category_id="C3",
        category_name="since Revocation & Session Validity",
        expected_verdict="unbounded_unsat",
        decision_action="Read",
        description="(!Revoke since within 60s Login) implies (!Revoke since within 180s Login)",
        dogwood_p_summary='(!Revoke{user_id}) since within 60s Login{user_id}',
        dogwood_q_summary='(!Revoke{user_id}) since within 180s Login{user_id}',
        legos_p_summary="exists l:Login in [d-60,d). !exists r:Revoke in (l,d)",
        legos_q_summary="exists l:Login in [d-180,d). !exists r:Revoke in (l,d)",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::{Login,Revoke}::notice(input.user_id) <-> {Login,Revoke}(user_id, time)",
            "(!B) since within W A <-> exist(A, in [d-W,d) & NOT(exist(B, a < b < d))) under StrictTicks",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Login", "notice", ("user_id",)),
            ActionSpec("Revoke", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c3_02_active_and_revoked_since_disjoint",
        category_id="C3",
        category_name="since Revocation & Session Validity",
        expected_verdict="unbounded_unsat",
        decision_action="Read",
        description="Active session (!Revoke since 60s Grant) implies NOT (!Grant since 60s Revoke)",
        dogwood_p_summary='(!Revoke{user_id}) since within 60s Grant{user_id}',
        dogwood_q_summary='!((!Grant{user_id}) since within 60s Revoke{user_id})',
        legos_p_summary="exists g:Grant in [d-60,d). !exists r:Revoke in (g,d)",
        legos_q_summary="!(exists r:Revoke in [d-60,d). !exists g:Grant in (r,d))",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::{Grant,Revoke}::notice(input.user_id) <-> {Grant,Revoke}(user_id, time)",
            "StrictTicks g != r forces either g < r (violates P) or r < g (violates !Q)",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Grant", "notice", ("user_id",)),
            ActionSpec("Revoke", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c3_03_login_without_revocation_guard_bug",
        category_id="C3",
        category_name="since Revocation & Session Validity",
        expected_verdict="sat",
        decision_action="Read",
        description="Login within 60s without revocation guard violates (!Revoke since within 60s Login)",
        dogwood_p_summary='formerly within 60s Login{user_id}',
        dogwood_q_summary='(!Revoke{user_id}) since within 60s Login{user_id}',
        legos_p_summary="exists l:Login in [d-60,d)",
        legos_q_summary="exists l:Login in [d-60,d). !exists r:Revoke in (l,d)",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::{Login,Revoke}::notice(input.user_id) <-> {Login,Revoke}(user_id, time)",
            "SAT witness: Login < Revoke < Read within 60s",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Login", "notice", ("user_id",)),
            ActionSpec("Revoke", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c3_04_regrant_after_revoke_reopens_session",
        category_id="C3",
        category_name="since Revocation & Session Validity",
        expected_verdict="sat",
        decision_action="Read",
        description="Active session (!Revoke since 60s Grant) does NOT imply no Revoke within 120s (re-grant reopens)",
        dogwood_p_summary='(!Revoke{user_id}) since within 60s Grant{user_id}',
        dogwood_q_summary='!(formerly within 120s Revoke{user_id})',
        legos_p_summary="exists g:Grant in [d-60,d). !exists r:Revoke in (g,d)",
        legos_q_summary="!(exists r:Revoke in [d-120,d))",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::{Grant,Revoke}::notice(input.user_id) <-> {Grant,Revoke}(user_id, time)",
            "SAT witness: Revoke < Grant < Read within 60s (fresh Grant reopens session)",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Grant", "notice", ("user_id",)),
            ActionSpec("Revoke", "notice", ("user_id",)),
        ),
    ),
    # ==== Category 4: Cross-Event Data Field Binding ====
    CommonProblemSpec(
        id="c4_01_account_binding_verify_approve_implies",
        category_id="C4",
        category_name="Cross-Event Data Field Binding",
        expected_verdict="unbounded_unsat",
        decision_action="Transfer",
        description="Exists acc bound to VerifyAccount/ApproveAccount output and request account_id implies widened direct checks",
        dogwood_p_summary='exists acc. (formerly 60s VerifyAccount{user_id, out:acc} && formerly 30s ApproveAccount{user_id, out:acc} && context.account_id == acc)',
        dogwood_q_summary='formerly 120s VerifyAccount{user_id, out:context.account_id} && formerly 60s ApproveAccount{user_id, out:context.account_id}',
        legos_p_summary="exists v:VerifyAccount in [d-60,d), a:ApproveAccount in [d-30,d). v.account_id = a.account_id = d.account_id",
        legos_q_summary="(exists v:VerifyAccount in [d-120,d) with v.account_id = d.account_id) & (exists a:ApproveAccount in [d-60,d) with a.account_id = d.account_id)",
        symbol_mapping=(
            "App::Action::Transfer::request(input.{user_id,account_id}) <-> Transfer(user_id, account_id, time)",
            "App::Action::{VerifyAccount,ApproveAccount}::response(input.user_id, output.account_id) <-> {VerifyAccount,ApproveAccount}(user_id, account_id, time)",
            "Dogwood exists(acc: String) equated to output.account_id & context.input.account_id <-> direct FOL* field equality (String <-> INT pure-equality bijection)",
        ),
        actions=(
            ActionSpec("Transfer", "request", ("user_id", "account_id")),
            ActionSpec("VerifyAccount", "response", ("user_id",), ("account_id",)),
            ActionSpec("ApproveAccount", "response", ("user_id",), ("account_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c4_02_cross_event_doc_token_join_implies",
        category_id="C4",
        category_name="Cross-Event Data Field Binding",
        expected_verdict="unbounded_unsat",
        decision_action="Read",
        description="Cross-event existential token_id join across VerifyDoc(60s) & ApproveDoc(30s) implies widened join (120s/60s)",
        dogwood_p_summary='exists tok. (formerly 60s VerifyDoc{doc_id, out:tok} && formerly 30s ApproveDoc{doc_id, out:tok})',
        dogwood_q_summary='exists tok. (formerly 120s VerifyDoc{doc_id, out:tok} && formerly 60s ApproveDoc{doc_id, out:tok})',
        legos_p_summary="exists v:VerifyDoc in [d-60,d), a:ApproveDoc in [d-30,d). v.doc_id = a.doc_id = d.doc_id & v.token_id = a.token_id",
        legos_q_summary="exists v:VerifyDoc in [d-120,d), a:ApproveDoc in [d-60,d). v.doc_id = a.doc_id = d.doc_id & v.token_id = a.token_id",
        symbol_mapping=(
            "App::Action::Read::request(input.doc_id) <-> Read(doc_id, time)",
            "App::Action::{VerifyDoc,ApproveDoc}::response(input.doc_id, output.token_id) <-> {VerifyDoc,ApproveDoc}(doc_id, token_id, time)",
            "Pure cross-event existential join exists(tok) <-> exist([VerifyDoc, ApproveDoc], v.token_id == a.token_id)",
        ),
        actions=(
            ActionSpec("Read", "request", ("doc_id",)),
            ActionSpec("VerifyDoc", "response", ("doc_id",), ("token_id",)),
            ActionSpec("ApproveDoc", "response", ("doc_id",), ("token_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c4_03_unbound_account_id_mismatch_bug",
        category_id="C4",
        category_name="Cross-Event Data Field Binding",
        expected_verdict="sat",
        decision_action="Transfer",
        description="Unbound existential VerifyAccount output violates request account_id binding",
        dogwood_p_summary='exists acc. formerly 60s VerifyAccount{user_id, output.account_id: acc}',
        dogwood_q_summary='formerly 60s VerifyAccount{user_id, output.account_id: context.input.account_id}',
        legos_p_summary="exists v:VerifyAccount in [d-60,d). v.user_id = d.user_id",
        legos_q_summary="exists v:VerifyAccount in [d-60,d). v.user_id = d.user_id & v.account_id = d.account_id",
        symbol_mapping=(
            "App::Action::Transfer::request(input.{user_id,account_id}) <-> Transfer(user_id, account_id, time)",
            "App::Action::VerifyAccount::response(input.user_id, output.account_id) <-> VerifyAccount(user_id, account_id, time)",
            "SAT witness: VerifyAccount.account_id != Transfer.account_id",
        ),
        actions=(
            ActionSpec("Transfer", "request", ("user_id", "account_id")),
            ActionSpec("VerifyAccount", "response", ("user_id",), ("account_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c4_04_split_exists_token_mismatch_bug",
        category_id="C4",
        category_name="Cross-Event Data Field Binding",
        expected_verdict="sat",
        decision_action="Read",
        description="Split exists(tok1) && exists(tok2) violates shared cross-event token_id join",
        dogwood_p_summary='(exists tok1. formerly 60s VerifyDoc{doc_id, out:tok1}) && (exists tok2. formerly 60s ApproveDoc{doc_id, out:tok2})',
        dogwood_q_summary='exists tok. (formerly 60s VerifyDoc{doc_id, out:tok} && formerly 60s ApproveDoc{doc_id, out:tok})',
        legos_p_summary="(exists v:VerifyDoc in [d-60,d)) & (exists a:ApproveDoc in [d-60,d))",
        legos_q_summary="exists v:VerifyDoc in [d-60,d), a:ApproveDoc in [d-60,d). v.token_id = a.token_id",
        symbol_mapping=(
            "App::Action::Read::request(input.doc_id) <-> Read(doc_id, time)",
            "App::Action::{VerifyDoc,ApproveDoc}::response(input.doc_id, output.token_id) <-> {VerifyDoc,ApproveDoc}(doc_id, token_id, time)",
            "SAT witness: VerifyDoc.token_id != ApproveDoc.token_id",
        ),
        actions=(
            ActionSpec("Read", "request", ("doc_id",)),
            ActionSpec("VerifyDoc", "response", ("doc_id",), ("token_id",)),
            ActionSpec("ApproveDoc", "response", ("doc_id",), ("token_id",)),
        ),
    ),
    # ==== Category 5: Small-Scale Event Counting & Mutual Exclusion ====
    CommonProblemSpec(
        id="c5_01_count3_30s_implies_count2_60s",
        category_id="C5",
        category_name="Small-Scale Event Counting & Mutual Exclusion",
        expected_verdict="unbounded_unsat",
        decision_action="Read",
        description="At least 3 Ping events within 30s implies at least 2 Ping events within 60s",
        dogwood_p_summary='count(t: formerly within 30s (Ping{user_id} && tp(t))) >= 3',
        dogwood_q_summary='count(t: formerly within 60s (Ping{user_id} && tp(t))) >= 2',
        legos_p_summary="exists p1,p2,p3:Ping. d-30 <= p1 < p2 < p3 < d (same user_id)",
        legos_q_summary="exists q1,q2:Ping. d-60 <= q1 < q2 < d (same user_id)",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::Ping::notice(input.user_id) <-> Ping(user_id, time)",
            "Under StrictTicks, count(tp within W) >= k <-> exist([E]*k, d-W <= e1 < ... < ek < d)",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Ping", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c5_02_count2_write_export_mutex_unsat",
        category_id="C5",
        category_name="Small-Scale Event Counting & Mutual Exclusion",
        expected_verdict="unbounded_unsat",
        decision_action="Read",
        description="(>=2 Write in 60s && Export in 60s) implies (Write in 120s && Export in 120s) mutex trigger",
        dogwood_p_summary='count(t: formerly within 60s (Write{user_id} && tp(t))) >= 2 && formerly within 60s Export{user_id}',
        dogwood_q_summary='formerly within 120s Write{user_id} && formerly within 120s Export{user_id}',
        legos_p_summary="(exists w1<w2:Write in [d-60,d)) & (exists e:Export in [d-60,d))",
        legos_q_summary="(exists w:Write in [d-120,d)) & (exists e:Export in [d-120,d))",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::{Write,Export}::notice(input.user_id) <-> {Write,Export}(user_id, time)",
            "count >= 2 within 60s + Export within 60s implies mutex violation (Write & Export within 120s)",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Write", "notice", ("user_id",)),
            ActionSpec("Export", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c5_03_count2_60s_not_implies_count3_60s",
        category_id="C5",
        category_name="Small-Scale Event Counting & Mutual Exclusion",
        expected_verdict="sat",
        decision_action="Read",
        description="At least 2 Ping events within 60s does NOT imply at least 3 Ping events within 60s",
        dogwood_p_summary='count(t: formerly within 60s (Ping{user_id} && tp(t))) >= 2',
        dogwood_q_summary='count(t: formerly within 60s (Ping{user_id} && tp(t))) >= 3',
        legos_p_summary="exists p1,p2:Ping. d-60 <= p1 < p2 < d (same user_id)",
        legos_q_summary="exists q1,q2,q3:Ping. d-60 <= q1 < q2 < q3 < d (same user_id)",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::Ping::notice(input.user_id) <-> Ping(user_id, time)",
            "SAT witness: exactly 2 Ping events + Read (3 events total)",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Ping", "notice", ("user_id",)),
        ),
    ),
    CommonProblemSpec(
        id="c5_04_count2_write_mutex_window_gap",
        category_id="C5",
        category_name="Small-Scale Event Counting & Mutual Exclusion",
        expected_verdict="sat",
        decision_action="Read",
        description="(>=2 Write in 120s && !Export in 60s) violates mutual exclusion !(Write in 120s && Export in 120s)",
        dogwood_p_summary='count(t: formerly within 120s (Write{user_id} && tp(t))) >= 2 && !(formerly within 60s Export{user_id})',
        dogwood_q_summary='!(formerly within 120s Write{user_id} && formerly within 120s Export{user_id})',
        legos_p_summary="(exists w1<w2:Write in [d-120,d)) & !(exists e:Export in [d-60,d))",
        legos_q_summary="!((exists w:Write in [d-120,d)) & (exists e:Export in [d-120,d)))",
        symbol_mapping=(
            "App::Action::Read::request(input.user_id) <-> Read(user_id, time)",
            "App::Action::{Write,Export}::notice(input.user_id) <-> {Write,Export}(user_id, time)",
            "SAT witness: Export in [d-120, d-61], 2 Writes in [d-120, d-1], Read at d (4 events)",
        ),
        actions=(
            ActionSpec("Read", "request", ("user_id",)),
            ActionSpec("Write", "notice", ("user_id",)),
            ActionSpec("Export", "notice", ("user_id",)),
        ),
    ),
)

PROBLEMS_BY_ID: Dict[str, CommonProblemSpec] = {p.id: p for p in COMMON_PROBLEMS}


# ---------------------------------------------------------------------------
# Upstream LEGOS/IBSC Builder (requires IBSC/Analyzer on sys.path)
# ---------------------------------------------------------------------------


def build_ibsc_problem(problem_id: str) -> Tuple[Any, List[Any], List[Any], List[Any]]:
    """Construct `(prop, complete_rules, ACTION, state_action)` for upstream IBSC
    `check_property_refining` with exact StrictTicks + unique-terminal-decision axioms.

    Caller must have upstream `IBSC/Analyzer` on `sys.path` and a fresh process/env.
    """
    from pysmt.shortcuts import Equals, Int, NotEquals  # type: ignore
    from type_constructor import create_action, create_type  # type: ignore
    from logic_operator import AND, NOT, OR, Implication, exist, forall  # type: ignore

    EQ = Equals
    NEQ = NotEquals
    spec = PROBLEMS_BY_ID[problem_id]

    td: Dict[str, Any] = {}
    create_type("id", td, lower_bound=0, upper_bound=None)
    create_type("time", td, lower_bound=0, upper_bound=None)

    cls_map: Dict[str, Any] = {}
    for act in spec.actions:
        attrs = [(f, "id") for f in act.all_data_fields] + [("time", "time")]
        cls_map[act.name] = create_action(act.name, attrs, td)

    Decision = cls_map[spec.decision_action]
    hist_classes = [cls_map[a.name] for a in spec.actions if a.name != spec.decision_action]
    ACTION = [Decision] + hist_classes
    state_action: List[Any] = []

    def in_window_before(ev: Any, anchor: Any, window: int) -> Any:
        return AND(ev < anchor, ev >= anchor.time - Int(window))

    def unrevoked_since(anchor: Any, StartCls: Any, BlockCls: Any, window: int) -> Any:
        return exist(
            StartCls,
            lambda a: AND(
                EQ(a.user_id, anchor.user_id),
                in_window_before(a, anchor, window),
                NOT(
                    exist(
                        BlockCls,
                        lambda b: AND(
                            EQ(b.user_id, anchor.user_id),
                            b > a,
                            b < anchor,
                        ),
                    )
                ),
            ),
        )

    def at_least_k_user(anchor: Any, Cls: Any, k: int, window: int) -> Any:
        def body(*xs: Any) -> Any:
            conds = [EQ(x.user_id, anchor.user_id) for x in xs]
            conds.append(xs[0] >= anchor.time - Int(window))
            for i in range(k - 1):
                conds.append(xs[i] < xs[i + 1])
            conds.append(xs[-1] < anchor)
            return AND(conds)

        return exist([Cls] * k, body)

    # Exact P and Q formulas matching Dogwood symbol-for-symbol
    if problem_id == "c1_01_window_10s_implies_30s":
        Login = cls_map["Login"]
        P = lambda d: exist(Login, lambda l: AND(EQ(l.user_id, d.user_id), in_window_before(l, d, 10)))
        Q = lambda d: exist(Login, lambda l: AND(EQ(l.user_id, d.user_id), in_window_before(l, d, 30)))
    elif problem_id == "c1_02_multi_window_conj_monotonicity":
        Login, Mfa = cls_map["Login"], cls_map["Mfa"]
        P = lambda d: AND(
            exist(Login, lambda l: AND(EQ(l.user_id, d.user_id), in_window_before(l, d, 10))),
            exist(Mfa, lambda m: AND(EQ(m.user_id, d.user_id), in_window_before(m, d, 20))),
        )
        Q = lambda d: AND(
            exist(Login, lambda l: AND(EQ(l.user_id, d.user_id), in_window_before(l, d, 30))),
            exist(Mfa, lambda m: AND(EQ(m.user_id, d.user_id), in_window_before(m, d, 60))),
        )
    elif problem_id == "c1_03_window_30s_not_implies_10s":
        Login = cls_map["Login"]
        P = lambda d: exist(Login, lambda l: AND(EQ(l.user_id, d.user_id), in_window_before(l, d, 30)))
        Q = lambda d: exist(Login, lambda l: AND(EQ(l.user_id, d.user_id), in_window_before(l, d, 10)))
    elif problem_id == "c1_04_window_gap_disjunction":
        Login, Mfa = cls_map["Login"], cls_map["Mfa"]
        P = lambda d: exist(Login, lambda l: AND(EQ(l.user_id, d.user_id), in_window_before(l, d, 60)))
        Q = lambda d: OR(
            exist(Login, lambda l: AND(EQ(l.user_id, d.user_id), in_window_before(l, d, 20))),
            exist(Mfa, lambda m: AND(EQ(m.user_id, d.user_id), in_window_before(m, d, 20))),
        )
    elif problem_id == "c2_01_single_approval_chain_implies_auth":
        Auth, Approve = cls_map["Auth"], cls_map["Approve"]
        P = lambda d: exist(
            Approve,
            lambda ap: AND(
                EQ(ap.user_id, d.user_id),
                in_window_before(ap, d, 30),
                exist(Auth, lambda au: AND(EQ(au.user_id, d.user_id), in_window_before(au, ap, 60))),
            ),
        )
        Q = lambda d: AND(
            exist(Auth, lambda au: AND(EQ(au.user_id, d.user_id), in_window_before(au, d, 90))),
            exist(Approve, lambda ap: AND(EQ(ap.user_id, d.user_id), in_window_before(ap, d, 30))),
        )
    elif problem_id == "c2_02_two_step_approval_chain_monotonicity":
        Auth, Review, Approve = cls_map["Auth"], cls_map["Review"], cls_map["Approve"]
        P = lambda d: exist(
            Approve,
            lambda ap: AND(
                EQ(ap.user_id, d.user_id),
                in_window_before(ap, d, 30),
                exist(
                    Review,
                    lambda rv: AND(
                        EQ(rv.user_id, d.user_id),
                        in_window_before(rv, ap, 30),
                        exist(Auth, lambda au: AND(EQ(au.user_id, d.user_id), in_window_before(au, rv, 30))),
                    ),
                ),
            ),
        )
        Q = lambda d: AND(
            exist(
                Review,
                lambda rv: AND(
                    EQ(rv.user_id, d.user_id),
                    in_window_before(rv, d, 60),
                    exist(Auth, lambda au: AND(EQ(au.user_id, d.user_id), in_window_before(au, rv, 60))),
                ),
            ),
            exist(Auth, lambda au: AND(EQ(au.user_id, d.user_id), in_window_before(au, d, 90))),
        )
    elif problem_id == "c2_03_unordered_approve_before_auth_bug":
        Auth, Approve = cls_map["Auth"], cls_map["Approve"]
        P = lambda d: AND(
            exist(Approve, lambda ap: AND(EQ(ap.user_id, d.user_id), in_window_before(ap, d, 60))),
            exist(Auth, lambda au: AND(EQ(au.user_id, d.user_id), in_window_before(au, d, 60))),
        )
        Q = lambda d: exist(
            Approve,
            lambda ap: AND(
                EQ(ap.user_id, d.user_id),
                in_window_before(ap, d, 60),
                exist(Auth, lambda au: AND(EQ(au.user_id, d.user_id), in_window_before(au, ap, 60))),
            ),
        )
    elif problem_id == "c2_04_two_step_chain_window_overflow":
        Auth, Review, Approve = cls_map["Auth"], cls_map["Review"], cls_map["Approve"]
        P = lambda d: exist(
            Approve,
            lambda ap: AND(
                EQ(ap.user_id, d.user_id),
                in_window_before(ap, d, 30),
                exist(
                    Review,
                    lambda rv: AND(
                        EQ(rv.user_id, d.user_id),
                        in_window_before(rv, ap, 60),
                        exist(Auth, lambda au: AND(EQ(au.user_id, d.user_id), in_window_before(au, rv, 60))),
                    ),
                ),
            ),
        )
        Q = lambda d: exist(Auth, lambda au: AND(EQ(au.user_id, d.user_id), in_window_before(au, d, 100)))
    elif problem_id == "c3_01_since_session_window_monotonicity":
        Login, Revoke = cls_map["Login"], cls_map["Revoke"]
        P = lambda d: unrevoked_since(d, Login, Revoke, 60)
        Q = lambda d: unrevoked_since(d, Login, Revoke, 180)
    elif problem_id == "c3_02_active_and_revoked_since_disjoint":
        Grant, Revoke = cls_map["Grant"], cls_map["Revoke"]
        P = lambda d: unrevoked_since(d, Grant, Revoke, 60)
        Q = lambda d: NOT(unrevoked_since(d, Revoke, Grant, 60))
    elif problem_id == "c3_03_login_without_revocation_guard_bug":
        Login, Revoke = cls_map["Login"], cls_map["Revoke"]
        P = lambda d: exist(Login, lambda l: AND(EQ(l.user_id, d.user_id), in_window_before(l, d, 60)))
        Q = lambda d: unrevoked_since(d, Login, Revoke, 60)
    elif problem_id == "c3_04_regrant_after_revoke_reopens_session":
        Grant, Revoke = cls_map["Grant"], cls_map["Revoke"]
        P = lambda d: unrevoked_since(d, Grant, Revoke, 60)
        Q = lambda d: NOT(exist(Revoke, lambda r: AND(EQ(r.user_id, d.user_id), in_window_before(r, d, 120))))
    elif problem_id == "c4_01_account_binding_verify_approve_implies":
        VA, AA = cls_map["VerifyAccount"], cls_map["ApproveAccount"]
        P = lambda d: exist(
            VA,
            lambda v: AND(
                EQ(v.user_id, d.user_id),
                EQ(v.account_id, d.account_id),
                in_window_before(v, d, 60),
                exist(
                    AA,
                    lambda a: AND(
                        EQ(a.user_id, d.user_id),
                        EQ(a.account_id, v.account_id),
                        in_window_before(a, d, 30),
                    ),
                ),
            ),
        )
        Q = lambda d: AND(
            exist(
                VA,
                lambda v: AND(EQ(v.user_id, d.user_id), EQ(v.account_id, d.account_id), in_window_before(v, d, 120)),
            ),
            exist(
                AA,
                lambda a: AND(EQ(a.user_id, d.user_id), EQ(a.account_id, d.account_id), in_window_before(a, d, 60)),
            ),
        )
    elif problem_id == "c4_02_cross_event_doc_token_join_implies":
        VD, AD = cls_map["VerifyDoc"], cls_map["ApproveDoc"]
        P = lambda d: exist(
            VD,
            lambda v: AND(
                EQ(v.doc_id, d.doc_id),
                in_window_before(v, d, 60),
                exist(
                    AD,
                    lambda a: AND(
                        EQ(a.doc_id, d.doc_id),
                        EQ(a.token_id, v.token_id),
                        in_window_before(a, d, 30),
                    ),
                ),
            ),
        )
        Q = lambda d: exist(
            VD,
            lambda v: AND(
                EQ(v.doc_id, d.doc_id),
                in_window_before(v, d, 120),
                exist(
                    AD,
                    lambda a: AND(
                        EQ(a.doc_id, d.doc_id),
                        EQ(a.token_id, v.token_id),
                        in_window_before(a, d, 60),
                    ),
                ),
            ),
        )
    elif problem_id == "c4_03_unbound_account_id_mismatch_bug":
        VA = cls_map["VerifyAccount"]
        P = lambda d: exist(VA, lambda v: AND(EQ(v.user_id, d.user_id), in_window_before(v, d, 60)))
        Q = lambda d: exist(
            VA,
            lambda v: AND(EQ(v.user_id, d.user_id), EQ(v.account_id, d.account_id), in_window_before(v, d, 60)),
        )
    elif problem_id == "c4_04_split_exists_token_mismatch_bug":
        VD, AD = cls_map["VerifyDoc"], cls_map["ApproveDoc"]
        P = lambda d: AND(
            exist(VD, lambda v: AND(EQ(v.doc_id, d.doc_id), in_window_before(v, d, 60))),
            exist(AD, lambda a: AND(EQ(a.doc_id, d.doc_id), in_window_before(a, d, 60))),
        )
        Q = lambda d: exist(
            VD,
            lambda v: AND(
                EQ(v.doc_id, d.doc_id),
                in_window_before(v, d, 60),
                exist(
                    AD,
                    lambda a: AND(
                        EQ(a.doc_id, d.doc_id),
                        EQ(a.token_id, v.token_id),
                        in_window_before(a, d, 60),
                    ),
                ),
            ),
        )
    elif problem_id == "c5_01_count3_30s_implies_count2_60s":
        Ping = cls_map["Ping"]
        P = lambda d: at_least_k_user(d, Ping, 3, 30)
        Q = lambda d: at_least_k_user(d, Ping, 2, 60)
    elif problem_id == "c5_02_count2_write_export_mutex_unsat":
        Write, Export = cls_map["Write"], cls_map["Export"]
        P = lambda d: AND(
            at_least_k_user(d, Write, 2, 60),
            exist(Export, lambda e: AND(EQ(e.user_id, d.user_id), in_window_before(e, d, 60))),
        )
        Q = lambda d: AND(
            exist(Write, lambda w: AND(EQ(w.user_id, d.user_id), in_window_before(w, d, 120))),
            exist(Export, lambda e: AND(EQ(e.user_id, d.user_id), in_window_before(e, d, 120))),
        )
    elif problem_id == "c5_03_count2_60s_not_implies_count3_60s":
        Ping = cls_map["Ping"]
        P = lambda d: at_least_k_user(d, Ping, 2, 60)
        Q = lambda d: at_least_k_user(d, Ping, 3, 60)
    elif problem_id == "c5_04_count2_write_mutex_window_gap":
        Write, Export = cls_map["Write"], cls_map["Export"]
        P = lambda d: AND(
            at_least_k_user(d, Write, 2, 120),
            NOT(exist(Export, lambda e: AND(EQ(e.user_id, d.user_id), in_window_before(e, d, 60)))),
        )
        Q = lambda d: NOT(
            AND(
                exist(Write, lambda w: AND(EQ(w.user_id, d.user_id), in_window_before(w, d, 120))),
                exist(Export, lambda e: AND(EQ(e.user_id, d.user_id), in_window_before(e, d, 120))),
            )
        )
    else:
        raise KeyError(f"Unknown problem_id: {problem_id}")

    # StrictTicks + unique terminal decision event invariants (1-to-1 with Dogwood finite traces)
    trace_axioms: List[Any] = [
        # Unique terminal decision event
        forall([Decision, Decision], lambda d1, d2: d1.build_eq_constraint(d2)),
    ]
    # All historical events strictly precede the terminal decision event
    for hc in hist_classes:
        trace_axioms.append(forall([hc, Decision], lambda h, d: h < d))
    # StrictTicks uniqueness across all historical events
    for i, c1 in enumerate(hist_classes):
        trace_axioms.append(
            forall([c1, c1], lambda a, b: Implication(NOT(a.build_eq_constraint(b)), NEQ(a.time, b.time)))
        )
        for c2 in hist_classes[i + 1 :]:
            trace_axioms.append(forall([c1, c2], lambda a, b: NEQ(a.time, b.time)))

    complete_rules = [forall(Decision, P)] + trace_axioms
    prop = exist(Decision, lambda d: NOT(Q(d)))
    return prop, complete_rules, ACTION, state_action


# ---------------------------------------------------------------------------
# Trace Parser & Independent Mathematical FOL* Semantic Evaluator
# ---------------------------------------------------------------------------

_TRACE_LINE_RE = re.compile(r"^@(-?\d+)\s+([A-Za-z_][A-Za-z0-9_]*)\((.*)\)$")


def parse_ibsc_trace(problem_id: str, trace_lines: List[str]) -> List[Dict[str, Any]]:
    """Parse IBSC `print_trace` lines into canonical sorted timed events matching Dogwood."""
    spec = PROBLEMS_BY_ID[problem_id]
    action_by_name = {a.name: a for a in spec.actions}
    events: List[Dict[str, Any]] = []

    for raw in trace_lines:
        line = raw.strip()
        m = _TRACE_LINE_RE.match(line)
        if not m:
            raise ValueError(f"[{problem_id}] Cannot parse IBSC trace line: {line!r}")
        ts = int(m.group(1))
        act_name = m.group(2)
        args_raw = m.group(3).strip()
        if act_name not in action_by_name:
            raise ValueError(f"[{problem_id}] Unexpected action {act_name!r} in IBSC trace")
        act_spec = action_by_name[act_name]
        kv: Dict[str, int] = {}
        if args_raw:
            for part in args_raw.split(","):
                k, v = part.strip().split("=", 1)
                kv[k.strip()] = int(v.strip())
        inp = {f: kv[f] for f in act_spec.input_fields}
        out = {f: kv[f] for f in act_spec.output_fields}
        events.append(
            {
                "timestamp": ts,
                "action": act_name,
                "kind": act_spec.kind,
                "input": inp,
                "output": out,
            }
        )

    events.sort(key=lambda e: e["timestamp"])
    return events


def evaluate_trace_fol(problem_id: str, events: List[Dict[str, Any]]) -> Dict[str, Any]:
    """Independent zero-solver mathematical FOL* / MFOTL evaluator over a concrete timed trace.

    Checks StrictTicks ordering, terminal decision action, and evaluates exact truth values
    of P and Q. For any genuine counterexample to `P => Q`, returns `violates_implication=True`
    (i.e. `p_holds=True` and `q_holds=False`).
    """
    spec = PROBLEMS_BY_ID[problem_id]
    if not events:
        return {"valid_trace": False, "reason": "empty trace", "p_holds": False, "q_holds": False, "violates_implication": False}

    # Verify StrictTicks
    for a, b in zip(events, events[1:]):
        if not (a["timestamp"] < b["timestamp"]):
            return {
                "valid_trace": False,
                "reason": f"StrictTicks violated: {a['timestamp']} >= {b['timestamp']}",
                "p_holds": False,
                "q_holds": False,
                "violates_implication": False,
            }

    d = events[-1]
    if d["action"] != spec.decision_action or d["kind"] != "request":
        return {
            "valid_trace": False,
            "reason": f"Terminal event {d['action']}::{d['kind']} != {spec.decision_action}::request",
            "p_holds": False,
            "q_holds": False,
            "violates_implication": False,
        }

    hist = events[:-1]
    dt = d["timestamp"]

    def in_win(e: Dict[str, Any], anchor_t: int, w: int) -> bool:
        return anchor_t - w <= e["timestamp"] < anchor_t

    def field_val(e: Dict[str, Any], fld: str) -> Any:
        if fld in e.get("input", {}):
            return e["input"][fld]
        if fld in e.get("output", {}):
            return e["output"][fld]
        return None

    def match_user(e: Dict[str, Any], act: str, expected_kind: str = "notice") -> bool:
        return (
            e["action"] == act
            and e["kind"] == expected_kind
            and e.get("input", {}).get("user_id") == d["input"]["user_id"]
        )

    def match_response_acct(e: Dict[str, Any], act: str, uid: Any) -> bool:
        return (
            e["action"] == act
            and e["kind"] == "response"
            and e.get("input", {}).get("user_id") == uid
            and "account_id" in e.get("output", {})
        )

    def match_response_doc(e: Dict[str, Any], act: str, did: Any) -> bool:
        return (
            e["action"] == act
            and e["kind"] == "response"
            and e.get("input", {}).get("doc_id") == did
            and "token_id" in e.get("output", {})
        )

    def formerly_user(act: str, anchor_t: int, w: int) -> bool:
        return any(match_user(e, act) and in_win(e, anchor_t, w) for e in hist)

    def since_user(start_act: str, block_act: str, w: int) -> bool:
        for e in hist:
            if match_user(e, start_act) and in_win(e, dt, w):
                blocked = any(
                    match_user(b, block_act) and e["timestamp"] < b["timestamp"] < dt
                    for b in hist
                )
                if not blocked:
                    return True
        return False

    def count_user(act: str, w: int) -> int:
        return sum(1 for e in hist if match_user(e, act) and in_win(e, dt, w))

    # Evaluate P and Q per problem
    if problem_id == "c1_01_window_10s_implies_30s":
        p_val = formerly_user("Login", dt, 10)
        q_val = formerly_user("Login", dt, 30)
    elif problem_id == "c1_02_multi_window_conj_monotonicity":
        p_val = formerly_user("Login", dt, 10) and formerly_user("Mfa", dt, 20)
        q_val = formerly_user("Login", dt, 30) and formerly_user("Mfa", dt, 60)
    elif problem_id == "c1_03_window_30s_not_implies_10s":
        p_val = formerly_user("Login", dt, 30)
        q_val = formerly_user("Login", dt, 10)
    elif problem_id == "c1_04_window_gap_disjunction":
        p_val = formerly_user("Login", dt, 60)
        q_val = formerly_user("Login", dt, 20) or formerly_user("Mfa", dt, 20)
    elif problem_id == "c2_01_single_approval_chain_implies_auth":
        p_val = any(
            match_user(ap, "Approve") and in_win(ap, dt, 30) and formerly_user("Auth", ap["timestamp"], 60)
            for ap in hist
        )
        q_val = formerly_user("Auth", dt, 90) and formerly_user("Approve", dt, 30)
    elif problem_id == "c2_02_two_step_approval_chain_monotonicity":
        p_val = any(
            match_user(ap, "Approve")
            and in_win(ap, dt, 30)
            and any(
                match_user(rv, "Review")
                and in_win(rv, ap["timestamp"], 30)
                and formerly_user("Auth", rv["timestamp"], 30)
                for rv in hist
            )
            for ap in hist
        )
        q_val = (
            any(
                match_user(rv, "Review")
                and in_win(rv, dt, 60)
                and formerly_user("Auth", rv["timestamp"], 60)
                for rv in hist
            )
            and formerly_user("Auth", dt, 90)
        )
    elif problem_id == "c2_03_unordered_approve_before_auth_bug":
        p_val = formerly_user("Approve", dt, 60) and formerly_user("Auth", dt, 60)
        q_val = any(
            match_user(ap, "Approve") and in_win(ap, dt, 60) and formerly_user("Auth", ap["timestamp"], 60)
            for ap in hist
        )
    elif problem_id == "c2_04_two_step_chain_window_overflow":
        p_val = any(
            match_user(ap, "Approve")
            and in_win(ap, dt, 30)
            and any(
                match_user(rv, "Review")
                and in_win(rv, ap["timestamp"], 60)
                and formerly_user("Auth", rv["timestamp"], 60)
                for rv in hist
            )
            for ap in hist
        )
        q_val = formerly_user("Auth", dt, 100)
    elif problem_id == "c3_01_since_session_window_monotonicity":
        p_val = since_user("Login", "Revoke", 60)
        q_val = since_user("Login", "Revoke", 180)
    elif problem_id == "c3_02_active_and_revoked_since_disjoint":
        p_val = since_user("Grant", "Revoke", 60)
        q_val = not since_user("Revoke", "Grant", 60)
    elif problem_id == "c3_03_login_without_revocation_guard_bug":
        p_val = formerly_user("Login", dt, 60)
        q_val = since_user("Login", "Revoke", 60)
    elif problem_id == "c3_04_regrant_after_revoke_reopens_session":
        p_val = since_user("Grant", "Revoke", 60)
        q_val = not formerly_user("Revoke", dt, 120)
    elif problem_id == "c4_01_account_binding_verify_approve_implies":
        uid = d["input"]["user_id"]
        aid = d["input"]["account_id"]
        p_val = any(
            match_response_acct(e, "VerifyAccount", uid) and in_win(e, dt, 60) and e["output"]["account_id"] == aid
            for e in hist
        ) and any(
            match_response_acct(e, "ApproveAccount", uid) and in_win(e, dt, 30) and e["output"]["account_id"] == aid
            for e in hist
        )
        q_val = any(
            match_response_acct(e, "VerifyAccount", uid) and in_win(e, dt, 120) and e["output"]["account_id"] == aid
            for e in hist
        ) and any(
            match_response_acct(e, "ApproveAccount", uid) and in_win(e, dt, 60) and e["output"]["account_id"] == aid
            for e in hist
        )
    elif problem_id == "c4_02_cross_event_doc_token_join_implies":
        did = d["input"]["doc_id"]
        p_val = any(
            match_response_doc(v, "VerifyDoc", did)
            and in_win(v, dt, 60)
            and any(
                match_response_doc(a, "ApproveDoc", did)
                and in_win(a, dt, 30)
                and a["output"]["token_id"] == v["output"]["token_id"]
                for a in hist
            )
            for v in hist
        )
        q_val = any(
            match_response_doc(v, "VerifyDoc", did)
            and in_win(v, dt, 120)
            and any(
                match_response_doc(a, "ApproveDoc", did)
                and in_win(a, dt, 60)
                and a["output"]["token_id"] == v["output"]["token_id"]
                for a in hist
            )
            for v in hist
        )
    elif problem_id == "c4_03_unbound_account_id_mismatch_bug":
        uid = d["input"]["user_id"]
        aid = d["input"]["account_id"]
        p_val = any(
            match_response_acct(e, "VerifyAccount", uid) and in_win(e, dt, 60)
            for e in hist
        )
        q_val = any(
            match_response_acct(e, "VerifyAccount", uid) and in_win(e, dt, 60) and e["output"]["account_id"] == aid
            for e in hist
        )
    elif problem_id == "c4_04_split_exists_token_mismatch_bug":
        did = d["input"]["doc_id"]
        p_val = any(
            match_response_doc(v, "VerifyDoc", did) and in_win(v, dt, 60)
            for v in hist
        ) and any(
            match_response_doc(a, "ApproveDoc", did) and in_win(a, dt, 60)
            for a in hist
        )
        q_val = any(
            match_response_doc(v, "VerifyDoc", did)
            and in_win(v, dt, 60)
            and any(
                match_response_doc(a, "ApproveDoc", did)
                and in_win(a, dt, 60)
                and a["output"]["token_id"] == v["output"]["token_id"]
                for a in hist
            )
            for v in hist
        )
    elif problem_id == "c5_01_count3_30s_implies_count2_60s":
        p_val = count_user("Ping", 30) >= 3
        q_val = count_user("Ping", 60) >= 2
    elif problem_id == "c5_02_count2_write_export_mutex_unsat":
        p_val = count_user("Write", 60) >= 2 and formerly_user("Export", dt, 60)
        q_val = formerly_user("Write", dt, 120) and formerly_user("Export", dt, 120)
    elif problem_id == "c5_03_count2_60s_not_implies_count3_60s":
        p_val = count_user("Ping", 60) >= 2
        q_val = count_user("Ping", 60) >= 3
    elif problem_id == "c5_04_count2_write_mutex_window_gap":
        p_val = count_user("Write", 120) >= 2 and (not formerly_user("Export", dt, 60))
        q_val = not (formerly_user("Write", dt, 120) and formerly_user("Export", dt, 120))
    else:
        raise KeyError(f"Unknown problem_id: {problem_id}")

    return {
        "valid_trace": True,
        "reason": None,
        "p_holds": p_val,
        "q_holds": q_val,
        "violates_implication": bool(p_val and not q_val),
    }
