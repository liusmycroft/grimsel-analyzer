//! Head-to-head common-fragment evaluation suite for Grimsel Analyzer vs. LEGOS/IBSC (Feng et al., CAV 2023).
//!
//! Defines 20 semantically equivalent common-fragment temporal policy implication queries (`P => Q`)
//! across five core categories (2 unbounded UNSAT + 2 SAT per category; 10 UNSAT + 10 SAT total)
//! under `ClockDiscipline::StrictTicks` (unique strictly increasing integer timestamps, matching
//! point-based timed-event traces in LEGOS/IBSC with zero hidden partition pins).
//!
//! Normal smoke & soundness test:
//!   `CARGO_TARGET_DIR=/tmp/grimsel-target-legos cargo test --frozen -p grimsel-analyzer --test eval_legos_common`
//!
//! Release multi-sample benchmark runner (invoked by `scripts/legos_comparison/run_legos_comparison.py`):
//!   `CARGO_TARGET_DIR=/tmp/grimsel-target-legos cargo test --release --frozen -p grimsel-analyzer --test eval_legos_common -- --ignored --exact run_legos_common_eval --nocapture`
//!
//! Bidirectional IBSC counterexample native Dogwood cross-replay check:
//!   `GRIMSEL_LEGOS_CROSS_REPLAY_IN=... GRIMSEL_LEGOS_CROSS_REPLAY_OUT=... CARGO_TARGET_DIR=/tmp/grimsel-target-legos cargo test --release --frozen -p grimsel-analyzer --test eval_legos_common -- --ignored --exact cross_replay_ibsc_traces --nocapture`

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use dogwood_language::{Event, PolicySchema, ServiceSchema, Value};
use grimsel_symcc::{
    AnalysisConfig, CheckOutcome, ClockDiscipline, ComparisonKind, CompiledDogwoodBundle,
    DecisionKind, DeploymentSchedule, ProofScope, ReplayVerifier, TraceWitness, WitnessStatus,
    check_implies, classify_bundles_pair_for_query, resolve_cvc5_path,
};
use serde::Deserialize;
use serde_json::{Value as JsonValue, json};

const DEFAULT_TIMEOUT_MS: u64 = 60_000;
const DEFAULT_WARMUP: usize = 1;
const DEFAULT_RUNS: usize = 5;

/// Common unpinned global event schema with zero hidden `pin` injections so every field
/// comparison is explicit in `.dw` and mirrors LEGOS/IBSC action attributes 1-for-1.
const COMMON_EVENTS_DWSCHEMA: &str = r#"
decision event <A>::request {
    ...inputs(A),
}

event <A>::notice {
    ...inputs(A),
}

event <A>::response {
    ...inputs(A),
    ...outputs(A),
}
"#;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExpectedVerdict {
    UnboundedUnsat,
    Sat,
}

impl ExpectedVerdict {
    fn as_str(self) -> &'static str {
        match self {
            Self::UnboundedUnsat => "unbounded_unsat",
            Self::Sat => "sat",
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct CommonProblem {
    id: &'static str,
    category_id: &'static str,
    category_name: &'static str,
    expected: ExpectedVerdict,
    decision_action: &'static str,
    description: &'static str,
    schema: &'static str,
    lhs_policy: &'static str,
    rhs_policy: &'static str,
}

// ---------------------------------------------------------------------------
// Per-category minimal Cedar action schemas (exact 1-to-1 match with IBSC)
// ---------------------------------------------------------------------------

const SCHEMA_READ_LOGIN: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Read" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Login" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
}
"#;

const SCHEMA_READ_LOGIN_MFA: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Read" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Login" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Mfa" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
}
"#;

const SCHEMA_TRANSFER_AUTH_APPROVE: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Transfer" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Auth" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Approve" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
}
"#;

const SCHEMA_TRANSFER_AUTH_REVIEW_APPROVE: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Transfer" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Auth" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Review" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Approve" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
}
"#;

const SCHEMA_READ_LOGIN_REVOKE: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Read" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Login" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Revoke" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
}
"#;

const SCHEMA_READ_GRANT_REVOKE: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Read" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Grant" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Revoke" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
}
"#;

const SCHEMA_TRANSFER_VERIFY_APPROVE_ACCT: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Transfer" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String, account_id: String }, output?: {} }
  };
  action "VerifyAccount" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: { account_id: String } }
  };
  action "ApproveAccount" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: { account_id: String } }
  };
}
"#;

const SCHEMA_TRANSFER_VERIFY_ACCT: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Transfer" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String, account_id: String }, output?: {} }
  };
  action "VerifyAccount" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: { account_id: String } }
  };
}
"#;

const SCHEMA_READ_VERIFY_APPROVE_DOC: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Read" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { doc_id: String }, output?: {} }
  };
  action "VerifyDoc" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { doc_id: String }, output?: { token_id: String } }
  };
  action "ApproveDoc" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { doc_id: String }, output?: { token_id: String } }
  };
}
"#;

const SCHEMA_READ_PING: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Read" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Ping" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
}
"#;

const SCHEMA_READ_WRITE_EXPORT: &str = r#"
namespace App {
  entity Agent;
  entity Gateway;
  action "Read" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Write" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
  action "Export" appliesTo {
    principal: [Agent],
    resource: [Gateway],
    context: { input: { user_id: String }, output?: {} }
  };
}
"#;

// ---------------------------------------------------------------------------
// 20 Common-Fragment Problems (5 categories x 4 problems = 10 UNSAT + 10 SAT)
// ---------------------------------------------------------------------------

const COMMON_PROBLEMS: &[CommonProblem] = &[
    // ==== Category 1: Window Inclusion & Temporal Implication ====
    CommonProblem {
        id: "c1_01_window_10s_implies_30s",
        category_id: "C1",
        category_name: "Window Inclusion & Temporal Implication",
        expected: ExpectedVerdict::UnboundedUnsat,
        decision_action: "Read",
        description: "Login within 10s implies Login within 30s for same user_id",
        schema: SCHEMA_READ_LOGIN,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    formerly within 10s App::Action::"Login"::notice{ input.user_id: context.input.user_id }
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    formerly within 30s App::Action::"Login"::notice{ input.user_id: context.input.user_id }
};
"#,
    },
    CommonProblem {
        id: "c1_02_multi_window_conj_monotonicity",
        category_id: "C1",
        category_name: "Window Inclusion & Temporal Implication",
        expected: ExpectedVerdict::UnboundedUnsat,
        decision_action: "Read",
        description: "(Login within 10s && Mfa within 20s) implies (Login within 30s && Mfa within 60s)",
        schema: SCHEMA_READ_LOGIN_MFA,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    formerly within 10s App::Action::"Login"::notice{ input.user_id: context.input.user_id }
    && formerly within 20s App::Action::"Mfa"::notice{ input.user_id: context.input.user_id }
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    formerly within 30s App::Action::"Login"::notice{ input.user_id: context.input.user_id }
    && formerly within 60s App::Action::"Mfa"::notice{ input.user_id: context.input.user_id }
};
"#,
    },
    CommonProblem {
        id: "c1_03_window_30s_not_implies_10s",
        category_id: "C1",
        category_name: "Window Inclusion & Temporal Implication",
        expected: ExpectedVerdict::Sat,
        decision_action: "Read",
        description: "Login within 30s does NOT imply Login within 10s (stale login gap 11..30s)",
        schema: SCHEMA_READ_LOGIN,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    formerly within 30s App::Action::"Login"::notice{ input.user_id: context.input.user_id }
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    formerly within 10s App::Action::"Login"::notice{ input.user_id: context.input.user_id }
};
"#,
    },
    CommonProblem {
        id: "c1_04_window_gap_disjunction",
        category_id: "C1",
        category_name: "Window Inclusion & Temporal Implication",
        expected: ExpectedVerdict::Sat,
        decision_action: "Read",
        description: "Login within 60s does NOT imply (Login within 20s || Mfa within 20s)",
        schema: SCHEMA_READ_LOGIN_MFA,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    formerly within 60s App::Action::"Login"::notice{ input.user_id: context.input.user_id }
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when {
    temporal { formerly within 20s App::Action::"Login"::notice{ input.user_id: context.input.user_id } }
    || temporal { formerly within 20s App::Action::"Mfa"::notice{ input.user_id: context.input.user_id } }
};
"#,
    },
    // ==== Category 2: Approval Chains & Causal Ordering ====
    CommonProblem {
        id: "c2_01_single_approval_chain_implies_auth",
        category_id: "C2",
        category_name: "Approval Chains & Causal Ordering",
        expected: ExpectedVerdict::UnboundedUnsat,
        decision_action: "Transfer",
        description: "Auth -> Approve (60s -> 30s) implies Auth within 90s && Approve within 30s",
        schema: SCHEMA_TRANSFER_AUTH_APPROVE,
        lhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    formerly within 30s (
        App::Action::"Approve"::notice{ input.user_id: context.input.user_id }
        && formerly within 60s App::Action::"Auth"::notice{ input.user_id: context.input.user_id }
    )
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    formerly within 90s App::Action::"Auth"::notice{ input.user_id: context.input.user_id }
    && formerly within 30s App::Action::"Approve"::notice{ input.user_id: context.input.user_id }
};
"#,
    },
    CommonProblem {
        id: "c2_02_two_step_approval_chain_monotonicity",
        category_id: "C2",
        category_name: "Approval Chains & Causal Ordering",
        expected: ExpectedVerdict::UnboundedUnsat,
        decision_action: "Transfer",
        description: "Two-step Auth -> Review -> Approve (30s/30s/30s) implies Review(60s)<-Auth(60s) && Auth(90s)",
        schema: SCHEMA_TRANSFER_AUTH_REVIEW_APPROVE,
        lhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    formerly within 30s (
        App::Action::"Approve"::notice{ input.user_id: context.input.user_id }
        && formerly within 30s (
            App::Action::"Review"::notice{ input.user_id: context.input.user_id }
            && formerly within 30s App::Action::"Auth"::notice{ input.user_id: context.input.user_id }
        )
    )
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    formerly within 60s (
        App::Action::"Review"::notice{ input.user_id: context.input.user_id }
        && formerly within 60s App::Action::"Auth"::notice{ input.user_id: context.input.user_id }
    )
    && formerly within 90s App::Action::"Auth"::notice{ input.user_id: context.input.user_id }
};
"#,
    },
    CommonProblem {
        id: "c2_03_unordered_approve_before_auth_bug",
        category_id: "C2",
        category_name: "Approval Chains & Causal Ordering",
        expected: ExpectedVerdict::Sat,
        decision_action: "Transfer",
        description: "Unordered (Approve && Auth within 60s) violates causal order Auth before Approve",
        schema: SCHEMA_TRANSFER_AUTH_APPROVE,
        lhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    formerly within 60s App::Action::"Approve"::notice{ input.user_id: context.input.user_id }
    && formerly within 60s App::Action::"Auth"::notice{ input.user_id: context.input.user_id }
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    formerly within 60s (
        App::Action::"Approve"::notice{ input.user_id: context.input.user_id }
        && formerly within 60s App::Action::"Auth"::notice{ input.user_id: context.input.user_id }
    )
};
"#,
    },
    CommonProblem {
        id: "c2_04_two_step_chain_window_overflow",
        category_id: "C2",
        category_name: "Approval Chains & Causal Ordering",
        expected: ExpectedVerdict::Sat,
        decision_action: "Transfer",
        description: "Two-step Auth -> Review -> Approve (60s/60s/30s = 150s reach) violates Auth within 100s",
        schema: SCHEMA_TRANSFER_AUTH_REVIEW_APPROVE,
        lhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    formerly within 30s (
        App::Action::"Approve"::notice{ input.user_id: context.input.user_id }
        && formerly within 60s (
            App::Action::"Review"::notice{ input.user_id: context.input.user_id }
            && formerly within 60s App::Action::"Auth"::notice{ input.user_id: context.input.user_id }
        )
    )
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    formerly within 100s App::Action::"Auth"::notice{ input.user_id: context.input.user_id }
};
"#,
    },
    // ==== Category 3: `since` Revocation & Session Validity ====
    CommonProblem {
        id: "c3_01_since_session_window_monotonicity",
        category_id: "C3",
        category_name: "since Revocation & Session Validity",
        expected: ExpectedVerdict::UnboundedUnsat,
        decision_action: "Read",
        description: "(!Revoke since within 60s Login) implies (!Revoke since within 180s Login)",
        schema: SCHEMA_READ_LOGIN_REVOKE,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    (!App::Action::"Revoke"::notice{ input.user_id: context.input.user_id })
    since within 60s
    App::Action::"Login"::notice{ input.user_id: context.input.user_id }
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    (!App::Action::"Revoke"::notice{ input.user_id: context.input.user_id })
    since within 180s
    App::Action::"Login"::notice{ input.user_id: context.input.user_id }
};
"#,
    },
    CommonProblem {
        id: "c3_02_active_and_revoked_since_disjoint",
        category_id: "C3",
        category_name: "since Revocation & Session Validity",
        expected: ExpectedVerdict::UnboundedUnsat,
        decision_action: "Read",
        description: "Active session (!Revoke since 60s Grant) implies NOT (!Grant since 60s Revoke)",
        schema: SCHEMA_READ_GRANT_REVOKE,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    (!App::Action::"Revoke"::notice{ input.user_id: context.input.user_id })
    since within 60s
    App::Action::"Grant"::notice{ input.user_id: context.input.user_id }
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    !(
        (!App::Action::"Grant"::notice{ input.user_id: context.input.user_id })
        since within 60s
        App::Action::"Revoke"::notice{ input.user_id: context.input.user_id }
    )
};
"#,
    },
    CommonProblem {
        id: "c3_03_login_without_revocation_guard_bug",
        category_id: "C3",
        category_name: "since Revocation & Session Validity",
        expected: ExpectedVerdict::Sat,
        decision_action: "Read",
        description: "Login within 60s without revocation guard violates (!Revoke since within 60s Login)",
        schema: SCHEMA_READ_LOGIN_REVOKE,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    formerly within 60s App::Action::"Login"::notice{ input.user_id: context.input.user_id }
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    (!App::Action::"Revoke"::notice{ input.user_id: context.input.user_id })
    since within 60s
    App::Action::"Login"::notice{ input.user_id: context.input.user_id }
};
"#,
    },
    CommonProblem {
        id: "c3_04_regrant_after_revoke_reopens_session",
        category_id: "C3",
        category_name: "since Revocation & Session Validity",
        expected: ExpectedVerdict::Sat,
        decision_action: "Read",
        description: "Active session (!Revoke since 60s Grant) does NOT imply no Revoke within 120s (re-grant reopens)",
        schema: SCHEMA_READ_GRANT_REVOKE,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    (!App::Action::"Revoke"::notice{ input.user_id: context.input.user_id })
    since within 60s
    App::Action::"Grant"::notice{ input.user_id: context.input.user_id }
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    !(formerly within 120s App::Action::"Revoke"::notice{ input.user_id: context.input.user_id })
};
"#,
    },
    // ==== Category 4: Cross-Event Data Field Binding ====
    CommonProblem {
        id: "c4_01_account_binding_verify_approve_implies",
        category_id: "C4",
        category_name: "Cross-Event Data Field Binding",
        expected: ExpectedVerdict::UnboundedUnsat,
        decision_action: "Transfer",
        description: "Exists acc bound to VerifyAccount/ApproveAccount output and request account_id implies widened direct checks",
        schema: SCHEMA_TRANSFER_VERIFY_APPROVE_ACCT,
        lhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    exists (acc: String). (
        formerly within 60s App::Action::"VerifyAccount"::response{
            input.user_id: context.input.user_id,
            output.account_id: acc
        }
        && formerly within 30s App::Action::"ApproveAccount"::response{
            input.user_id: context.input.user_id,
            output.account_id: acc
        }
        && context.input.account_id == acc
    )
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    formerly within 120s App::Action::"VerifyAccount"::response{
        input.user_id: context.input.user_id,
        output.account_id: context.input.account_id
    }
    && formerly within 60s App::Action::"ApproveAccount"::response{
        input.user_id: context.input.user_id,
        output.account_id: context.input.account_id
    }
};
"#,
    },
    CommonProblem {
        id: "c4_02_cross_event_doc_token_join_implies",
        category_id: "C4",
        category_name: "Cross-Event Data Field Binding",
        expected: ExpectedVerdict::UnboundedUnsat,
        decision_action: "Read",
        description: "Cross-event existential token_id join across VerifyDoc(60s) & ApproveDoc(30s) implies widened join (120s/60s)",
        schema: SCHEMA_READ_VERIFY_APPROVE_DOC,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    exists (tok: String). (
        formerly within 60s App::Action::"VerifyDoc"::response{
            input.doc_id: context.input.doc_id,
            output.token_id: tok
        }
        && formerly within 30s App::Action::"ApproveDoc"::response{
            input.doc_id: context.input.doc_id,
            output.token_id: tok
        }
    )
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    exists (tok: String). (
        formerly within 120s App::Action::"VerifyDoc"::response{
            input.doc_id: context.input.doc_id,
            output.token_id: tok
        }
        && formerly within 60s App::Action::"ApproveDoc"::response{
            input.doc_id: context.input.doc_id,
            output.token_id: tok
        }
    )
};
"#,
    },
    CommonProblem {
        id: "c4_03_unbound_account_id_mismatch_bug",
        category_id: "C4",
        category_name: "Cross-Event Data Field Binding",
        expected: ExpectedVerdict::Sat,
        decision_action: "Transfer",
        description: "Unbound existential VerifyAccount output violates request account_id binding",
        schema: SCHEMA_TRANSFER_VERIFY_ACCT,
        lhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    exists (acc: String). (
        formerly within 60s App::Action::"VerifyAccount"::response{
            input.user_id: context.input.user_id,
            output.account_id: acc
        }
    )
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Transfer", resource)
when temporal {
    formerly within 60s App::Action::"VerifyAccount"::response{
        input.user_id: context.input.user_id,
        output.account_id: context.input.account_id
    }
};
"#,
    },
    CommonProblem {
        id: "c4_04_split_exists_token_mismatch_bug",
        category_id: "C4",
        category_name: "Cross-Event Data Field Binding",
        expected: ExpectedVerdict::Sat,
        decision_action: "Read",
        description: "Split exists(tok1) && exists(tok2) violates shared cross-event token_id join",
        schema: SCHEMA_READ_VERIFY_APPROVE_DOC,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    (exists (tok1: String). (
        formerly within 60s App::Action::"VerifyDoc"::response{
            input.doc_id: context.input.doc_id,
            output.token_id: tok1
        }
    ))
    && (exists (tok2: String). (
        formerly within 60s App::Action::"ApproveDoc"::response{
            input.doc_id: context.input.doc_id,
            output.token_id: tok2
        }
    ))
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    exists (tok: String). (
        formerly within 60s App::Action::"VerifyDoc"::response{
            input.doc_id: context.input.doc_id,
            output.token_id: tok
        }
        && formerly within 60s App::Action::"ApproveDoc"::response{
            input.doc_id: context.input.doc_id,
            output.token_id: tok
        }
    )
};
"#,
    },
    // ==== Category 5: Small-Scale Event Counting & Mutual Exclusion ====
    CommonProblem {
        id: "c5_01_count3_30s_implies_count2_60s",
        category_id: "C5",
        category_name: "Small-Scale Event Counting & Mutual Exclusion",
        expected: ExpectedVerdict::UnboundedUnsat,
        decision_action: "Read",
        description: "At least 3 Ping events within 30s implies at least 2 Ping events within 60s",
        schema: SCHEMA_READ_PING,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 30s (App::Action::"Ping"::notice{ input.user_id: context.input.user_id } && tp(t))
        )) == n && n >= 3
    )
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 60s (App::Action::"Ping"::notice{ input.user_id: context.input.user_id } && tp(t))
        )) == n && n >= 2
    )
};
"#,
    },
    CommonProblem {
        id: "c5_02_count2_write_export_mutex_unsat",
        category_id: "C5",
        category_name: "Small-Scale Event Counting & Mutual Exclusion",
        expected: ExpectedVerdict::UnboundedUnsat,
        decision_action: "Read",
        description: "(>=2 Write in 60s && Export in 60s) implies (Write in 120s && Export in 120s) mutex trigger",
        schema: SCHEMA_READ_WRITE_EXPORT,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 60s (App::Action::"Write"::notice{ input.user_id: context.input.user_id } && tp(t))
        )) == n && n >= 2
    )
    && formerly within 60s App::Action::"Export"::notice{ input.user_id: context.input.user_id }
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    formerly within 120s App::Action::"Write"::notice{ input.user_id: context.input.user_id }
    && formerly within 120s App::Action::"Export"::notice{ input.user_id: context.input.user_id }
};
"#,
    },
    CommonProblem {
        id: "c5_03_count2_60s_not_implies_count3_60s",
        category_id: "C5",
        category_name: "Small-Scale Event Counting & Mutual Exclusion",
        expected: ExpectedVerdict::Sat,
        decision_action: "Read",
        description: "At least 2 Ping events within 60s does NOT imply at least 3 Ping events within 60s",
        schema: SCHEMA_READ_PING,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 60s (App::Action::"Ping"::notice{ input.user_id: context.input.user_id } && tp(t))
        )) == n && n >= 2
    )
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 60s (App::Action::"Ping"::notice{ input.user_id: context.input.user_id } && tp(t))
        )) == n && n >= 3
    )
};
"#,
    },
    CommonProblem {
        id: "c5_04_count2_write_mutex_window_gap",
        category_id: "C5",
        category_name: "Small-Scale Event Counting & Mutual Exclusion",
        expected: ExpectedVerdict::Sat,
        decision_action: "Read",
        description: "(>=2 Write in 120s && !Export in 60s) violates mutual exclusion !(Write in 120s && Export in 120s)",
        schema: SCHEMA_READ_WRITE_EXPORT,
        lhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    exists (n: Long). (
        (count for (t: Timepoint). where (
            formerly within 120s (App::Action::"Write"::notice{ input.user_id: context.input.user_id } && tp(t))
        )) == n && n >= 2
    )
    && !(formerly within 60s App::Action::"Export"::notice{ input.user_id: context.input.user_id })
};
"#,
        rhs_policy: r#"
permit (principal, action == App::Action::"Read", resource)
when temporal {
    !(
        formerly within 120s App::Action::"Write"::notice{ input.user_id: context.input.user_id }
        && formerly within 120s App::Action::"Export"::notice{ input.user_id: context.input.user_id }
    )
};
"#,
    },
];

// ---------------------------------------------------------------------------
// Helpers: Compilation, Statistics, Metadata & Classification
// ---------------------------------------------------------------------------

fn strict_ticks_config(timeout_ms: u64) -> AnalysisConfig {
    AnalysisConfig {
        clock: ClockDiscipline::StrictTicks,
        solver_timeout_ms: timeout_ms,
        ..AnalysisConfig::default()
    }
}

fn compile_pair(
    problem: &CommonProblem,
    cfg: &AnalysisConfig,
) -> (CompiledDogwoodBundle, CompiledDogwoodBundle) {
    let policy_schema = PolicySchema::from_cedarschema_str(problem.schema)
        .unwrap_or_else(|e| panic!("[{}] schema parse failed: {e}", problem.id));
    let service_schema = ServiceSchema::builder()
        .event_schema_str(COMMON_EVENTS_DWSCHEMA)
        .build()
        .unwrap_or_else(|e| panic!("[{}] event schema build failed: {e}", problem.id));
    let lhs = CompiledDogwoodBundle::from_source(
        problem.lhs_policy,
        &service_schema,
        &policy_schema,
        cfg,
    )
    .unwrap_or_else(|e| panic!("[{}] lhs compile failed: {e}", problem.id));
    let rhs = CompiledDogwoodBundle::from_source(
        problem.rhs_policy,
        &service_schema,
        &policy_schema,
        cfg,
    )
    .unwrap_or_else(|e| panic!("[{}] rhs compile failed: {e}", problem.id));
    (lhs, rhs)
}

#[derive(Debug, Clone)]
struct GrimselRunSnapshot {
    verdict: String,
    proof_scope: Option<ProofScope>,
    tier_classified: String,
    fragment_classified: Option<String>,
    replayed_event_count: Option<usize>,
    witness_status: Option<String>,
    witness_events: Option<Vec<JsonValue>>,
    detail: Option<String>,
    timed_out: bool,
}

fn simplify_witness_events(witness: &TraceWitness) -> Vec<JsonValue> {
    witness
        .events
        .iter()
        .map(|ev| {
            let short_action = ev
                .action
                .rsplit("::")
                .next()
                .unwrap_or(&ev.action)
                .trim_matches('"')
                .to_string();
            let input = ev
                .logged
                .get("input")
                .cloned()
                .or_else(|| ev.request_context.get("input").cloned())
                .unwrap_or_else(|| json!({}));
            let output = ev
                .logged
                .get("output")
                .cloned()
                .unwrap_or_else(|| json!({}));
            json!({
                "index": ev.index,
                "timestamp": ev.timestamp,
                "action": short_action,
                "kind": ev.kind,
                "input": input,
                "output": output,
            })
        })
        .collect()
}

fn outcome_to_snapshot(
    outcome: &CheckOutcome,
    tier_classified: String,
    fragment_classified: Option<String>,
) -> GrimselRunSnapshot {
    match outcome {
        CheckOutcome::Proved { scope } => {
            let verdict = if scope.is_unbounded_global_proof() {
                "unbounded_proved"
            } else {
                "bounded_inconclusive"
            };
            GrimselRunSnapshot {
                verdict: verdict.to_string(),
                proof_scope: Some(scope.clone()),
                tier_classified,
                fragment_classified,
                replayed_event_count: None,
                witness_status: None,
                witness_events: None,
                detail: None,
                timed_out: false,
            }
        }
        CheckOutcome::Counterexample { witness } => {
            let verdict = if witness.status == WitnessStatus::VerifiedReplay {
                "sat_verified_replay"
            } else {
                "sat_unverified"
            };
            GrimselRunSnapshot {
                verdict: verdict.to_string(),
                proof_scope: None,
                tier_classified,
                fragment_classified,
                replayed_event_count: Some(witness.events.len()),
                witness_status: Some(format!("{:?}", witness.status)),
                witness_events: Some(simplify_witness_events(witness)),
                detail: None,
                timed_out: false,
            }
        }
        CheckOutcome::SymbolicSat {
            scope,
            required_len,
            reason,
            ..
        } => GrimselRunSnapshot {
            verdict: "symbolic_sat".to_string(),
            proof_scope: Some(scope.clone()),
            tier_classified,
            fragment_classified,
            replayed_event_count: usize::try_from(*required_len).ok(),
            witness_status: None,
            witness_events: None,
            detail: Some(reason.clone()),
            timed_out: false,
        },
        CheckOutcome::Unknown { reason } => {
            let low = reason.to_ascii_lowercase();
            let timed_out = low.contains("timeout")
                || low.contains("timed out")
                || low.contains("tlimit")
                || low.contains("time limit");
            GrimselRunSnapshot {
                verdict: if timed_out {
                    "timeout".to_string()
                } else {
                    "unknown".to_string()
                },
                proof_scope: None,
                tier_classified,
                fragment_classified,
                replayed_event_count: None,
                witness_status: None,
                witness_events: None,
                detail: Some(reason.clone()),
                timed_out,
            }
        }
    }
}

async fn run_single_grimsel(problem: &CommonProblem, timeout_ms: u64) -> (f64, GrimselRunSnapshot) {
    let cfg = strict_ticks_config(timeout_ms);
    let t0 = Instant::now();

    let fut = async {
        let (lhs, rhs) = compile_pair(problem, &cfg);
        let cert = classify_bundles_pair_for_query(
            &lhs,
            &rhs,
            None,
            ComparisonKind::Implies,
            DeploymentSchedule::ColdStart,
            &cfg,
        )
        .unwrap_or_else(|e| panic!("[{}] classify failed: {e}", problem.id));
        let tier_classified = format!("{:?}", cert.tier);
        let fragment_classified = cert.fragment.as_ref().map(|f| format!("{f:?}"));

        let report = check_implies(&lhs, &rhs, DeploymentSchedule::ColdStart, &cfg).await;
        (report, tier_classified, fragment_classified)
    };

    match tokio::time::timeout(Duration::from_millis(timeout_ms), fut).await {
        Err(_) => {
            let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
            (
                elapsed_ms,
                GrimselRunSnapshot {
                    verdict: "timeout".to_string(),
                    proof_scope: None,
                    tier_classified: "Timeout".to_string(),
                    fragment_classified: None,
                    replayed_event_count: None,
                    witness_status: None,
                    witness_events: None,
                    detail: Some(format!("wall-clock timeout after {timeout_ms} ms")),
                    timed_out: true,
                },
            )
        }
        Ok((Err(err), tier_classified, fragment_classified)) => {
            let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let timed_out = err.is_solver_unknown();
            (
                elapsed_ms,
                GrimselRunSnapshot {
                    verdict: if timed_out {
                        "timeout".to_string()
                    } else {
                        "error".to_string()
                    },
                    proof_scope: None,
                    tier_classified,
                    fragment_classified,
                    replayed_event_count: None,
                    witness_status: None,
                    witness_events: None,
                    detail: Some(err.to_string()),
                    timed_out,
                },
            )
        }
        Ok((Ok(report), tier_classified, fragment_classified)) => {
            let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
            let env_outcome = report
                .env_outcomes
                .iter()
                .find(|eo| eo.env.action.contains(problem.decision_action))
                .or_else(|| report.env_outcomes.first())
                .unwrap_or_else(|| panic!("[{}] empty env_outcomes", problem.id));
            let snap =
                outcome_to_snapshot(&env_outcome.outcome, tier_classified, fragment_classified);
            (elapsed_ms, snap)
        }
    }
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
}

fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    if sorted.len() == 1 {
        return sorted[0];
    }
    let idx = p * (sorted.len() - 1) as f64;
    let lo = idx.floor() as usize;
    let hi = idx.ceil() as usize;
    if lo == hi {
        sorted[lo]
    } else {
        let frac = idx - lo as f64;
        sorted[lo] * (1.0 - frac) + sorted[hi] * frac
    }
}

fn timing_stats_json(samples: &[f64]) -> JsonValue {
    let mut s = samples.to_vec();
    s.sort_by(f64::total_cmp);
    let median = percentile_sorted(&s, 0.50);
    let q1 = percentile_sorted(&s, 0.25);
    let q3 = percentile_sorted(&s, 0.75);
    let mean = s.iter().sum::<f64>() / s.len() as f64;
    json!({
        "samples_ms": samples.iter().map(|v| round3(*v)).collect::<Vec<_>>(),
        "median_ms": round3(median),
        "iqr_ms": round3((q3 - q1).max(0.0)),
        "min_ms": round3(s[0]),
        "max_ms": round3(s[s.len() - 1]),
        "mean_ms": round3(mean),
    })
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn command_stdout_opt(cmd: &mut Command) -> Option<String> {
    cmd.output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string())
}

fn read_cpu_model() -> String {
    if let Ok(raw) = fs::read_to_string("/proc/cpuinfo") {
        for line in raw.lines() {
            if let Some(rest) = line.strip_prefix("model name")
                && let Some((_, val)) = rest.split_once(':')
            {
                let trimmed = val.trim();
                if !trimmed.is_empty() {
                    return trimmed.to_string();
                }
            }
        }
    }
    command_stdout_opt(Command::new("uname").arg("-p")).unwrap_or_else(|| "unavailable".into())
}

fn read_memory_total_mib() -> Option<u64> {
    let raw = fs::read_to_string("/proc/meminfo").ok()?;
    for line in raw.lines() {
        if let Some(rest) = line.strip_prefix("MemTotal:") {
            let kb: u64 = rest.split_whitespace().next()?.parse().ok()?;
            return Some(kb / 1024);
        }
    }
    None
}

fn capture_rust_metadata(timeout_ms: u64) -> JsonValue {
    let rustc_path = Path::new(env!("CARGO")).with_file_name("rustc");
    let cvc5_version = resolve_cvc5_path(None)
        .ok()
        .and_then(|p| command_stdout_opt(Command::new(p).arg("--version")))
        .and_then(|s| s.lines().next().map(str::to_string))
        .unwrap_or_else(|| "unavailable".into());
    let root = repo_root();
    let git_commit = command_stdout_opt(
        Command::new("git")
            .current_dir(&root)
            .args(["rev-parse", "HEAD"]),
    )
    .unwrap_or_else(|| "unavailable".into());
    let git_dirty = match Command::new("git")
        .current_dir(&root)
        .args(["status", "--porcelain"])
        .output()
    {
        Ok(out) if out.status.success() => Some(!out.stdout.is_empty()),
        _ => None,
    };

    json!({
        "git_commit": git_commit,
        "git_dirty": git_dirty,
        "timestamp_utc": command_stdout_opt(Command::new("date").arg("-u").arg("+%Y-%m-%dT%H:%M:%SZ"))
            .unwrap_or_else(|| "unavailable".into()),
        "timestamp_unix_secs": SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after UNIX_EPOCH")
            .as_secs(),
        "rustc_version": command_stdout_opt(Command::new(rustc_path).arg("--version"))
            .unwrap_or_else(|| "unavailable".into()),
        "cvc5_version": cvc5_version,
        "profile": if cfg!(debug_assertions) { "debug" } else { "release" },
        "solver_timeout_ms": timeout_ms,
        "clock_discipline": "strict-ticks",
        "host_info": {
            "os": std::env::consts::OS,
            "arch": std::env::consts::ARCH,
            "kernel": command_stdout_opt(Command::new("uname").arg("-sr"))
                .unwrap_or_else(|| "unavailable".into()),
            "cpu_cores": std::thread::available_parallelism().map(usize::from).unwrap_or(0),
            "cpu_model": read_cpu_model(),
            "memory_total_mib": read_memory_total_mib(),
        },
    })
}

fn check_soundness_match(expected: ExpectedVerdict, verdict: &str) -> bool {
    match expected {
        ExpectedVerdict::UnboundedUnsat => {
            matches!(
                verdict,
                "unbounded_proved" | "bounded_inconclusive" | "timeout"
            )
        }
        ExpectedVerdict::Sat => {
            matches!(verdict, "sat_verified_replay" | "timeout")
        }
    }
}

// ---------------------------------------------------------------------------
// Normal Tests (always run under `cargo test --frozen --test eval_legos_common`)
// ---------------------------------------------------------------------------

#[test]
fn schema_has_no_hidden_pins_and_balanced_categories() {
    assert_eq!(COMMON_PROBLEMS.len(), 20, "must define exactly 20 problems");
    let mut per_cat: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
    let mut seen_ids = std::collections::BTreeSet::new();
    let cfg = strict_ticks_config(DEFAULT_TIMEOUT_MS);

    for p in COMMON_PROBLEMS {
        assert!(seen_ids.insert(p.id), "duplicate problem id: {}", p.id);
        let entry = per_cat.entry(p.category_id).or_insert((0, 0));
        match p.expected {
            ExpectedVerdict::UnboundedUnsat => entry.0 += 1,
            ExpectedVerdict::Sat => entry.1 += 1,
        }
        let (lhs, rhs) = compile_pair(p, &cfg);
        assert!(
            lhs.lowered().partition_keys().is_empty(),
            "[{}] lhs must have no hidden partition pins",
            p.id
        );
        assert!(
            rhs.lowered().partition_keys().is_empty(),
            "[{}] rhs must have no hidden partition pins",
            p.id
        );
    }

    assert_eq!(per_cat.len(), 5, "must cover all 5 categories C1..C5");
    for (cat, (unsat_n, sat_n)) in per_cat {
        assert_eq!(unsat_n, 2, "category {cat} must have 2 UNSAT problems");
        assert_eq!(sat_n, 2, "category {cat} must have 2 SAT problems");
    }
}

#[tokio::test]
async fn all_20_problems_compile_and_soundness_match() {
    let mut unbounded_proved = 0usize;
    let mut bounded_inconclusive = 0usize;
    let mut sat_replayed = 0usize;

    for p in COMMON_PROBLEMS {
        let (ms, snap) = run_single_grimsel(p, 30_000).await;
        let actual_tier = snap
            .proof_scope
            .as_ref()
            .map(|s| format!("{:?}", s.tier_used))
            .unwrap_or_else(|| snap.tier_classified.clone());
        let actual_cert = snap
            .proof_scope
            .as_ref()
            .and_then(|s| s.bound_certificate.as_ref().map(|c| format!("{c:?}")))
            .or_else(|| snap.fragment_classified.clone())
            .unwrap_or_else(|| "-".into());
        println!(
            "{:<45} | expected={:<15} | grimsel={:<20} | tier={:<20} | cert={:<36} | evs={:<4} | {:.2} ms",
            p.id,
            p.expected.as_str(),
            snap.verdict,
            actual_tier,
            actual_cert,
            snap.replayed_event_count
                .map(|n| n.to_string())
                .unwrap_or_else(|| "-".into()),
            ms,
        );
        assert!(
            check_soundness_match(p.expected, &snap.verdict),
            "[{}] soundness mismatch: expected={}, got={} (detail={:?})",
            p.id,
            p.expected.as_str(),
            snap.verdict,
            snap.detail,
        );
        assert!(
            !snap.timed_out,
            "[{}] unexpected timeout in smoke test",
            p.id
        );
        match snap.verdict.as_str() {
            "unbounded_proved" => unbounded_proved += 1,
            "bounded_inconclusive" => bounded_inconclusive += 1,
            "sat_verified_replay" => sat_replayed += 1,
            other => panic!("[{}] unexpected verdict in smoke test: {other}", p.id),
        }
    }

    assert_eq!(
        unbounded_proved + bounded_inconclusive,
        10,
        "all 10 positive problems must be proved (unbounded or bounded)"
    );
    assert_eq!(
        sat_replayed, 10,
        "all 10 negative problems must produce VerifiedReplay counterexamples"
    );
    println!(
        "SUMMARY: unbounded_proved={unbounded_proved}/10, bounded_inconclusive={bounded_inconclusive}/10, sat_verified_replay={sat_replayed}/10"
    );
}

// ---------------------------------------------------------------------------
// Release Multi-Sample Benchmark Runner (--ignored)
// ---------------------------------------------------------------------------

#[tokio::test]
#[ignore = "Release multi-sample evaluation invoked by scripts/legos_comparison/run_legos_comparison.py"]
async fn run_legos_common_eval() {
    let timeout_ms: u64 = std::env::var("GRIMSEL_LEGOS_TIMEOUT_MS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(DEFAULT_TIMEOUT_MS);
    let warmup: usize = std::env::var("GRIMSEL_LEGOS_WARMUP")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(DEFAULT_WARMUP);
    let runs: usize = std::env::var("GRIMSEL_LEGOS_RUNS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(DEFAULT_RUNS);
    let out_path = std::env::var("GRIMSEL_LEGOS_OUT")
        .unwrap_or_else(|_| "/tmp/grimsel-legos-rust-out.json".to_string());

    let mut results = Vec::with_capacity(COMMON_PROBLEMS.len());
    let mut soundness_mismatches = 0usize;

    for p in COMMON_PROBLEMS {
        for _ in 0..warmup {
            let _ = run_single_grimsel(p, timeout_ms).await;
        }
        let mut samples = Vec::with_capacity(runs);
        let mut timeout_count = 0usize;
        let mut last_snap = None;
        let mut verdict_set = std::collections::BTreeSet::new();

        for _ in 0..runs {
            let (ms, snap) = run_single_grimsel(p, timeout_ms).await;
            samples.push(ms);
            if snap.timed_out {
                timeout_count += 1;
            }
            verdict_set.insert(snap.verdict.clone());
            last_snap = Some(snap);
        }

        let snap = last_snap.expect("at least one measured run");
        if !check_soundness_match(p.expected, &snap.verdict) {
            soundness_mismatches += 1;
        }
        let stats = timing_stats_json(&samples);
        println!(
            "[grimsel] {:<44} | verdict={:<20} | median={:>8.3} ms | iqr={:>7.3} ms | timeouts={}",
            p.id,
            snap.verdict,
            stats["median_ms"].as_f64().unwrap_or(0.0),
            stats["iqr_ms"].as_f64().unwrap_or(0.0),
            timeout_count,
        );

        results.push(json!({
            "id": p.id,
            "category_id": p.category_id,
            "category_name": p.category_name,
            "expected_verdict": p.expected.as_str(),
            "decision_action": p.decision_action,
            "description": p.description,
            "verdict": snap.verdict,
            "verdict_consistent_across_samples": verdict_set.len() == 1,
            "proof_scope": snap.proof_scope,
            "tier_classified": snap.tier_classified,
            "fragment_classified": snap.fragment_classified,
            "replayed_event_count": snap.replayed_event_count,
            "witness_status": snap.witness_status,
            "witness_events": snap.witness_events,
            "detail": snap.detail,
            "samples_ms": stats["samples_ms"],
            "median_ms": stats["median_ms"],
            "iqr_ms": stats["iqr_ms"],
            "min_ms": stats["min_ms"],
            "max_ms": stats["max_ms"],
            "mean_ms": stats["mean_ms"],
            "timeout_count": timeout_count,
        }));
    }

    let payload = json!({
        "metadata": capture_rust_metadata(timeout_ms),
        "sampling": {
            "warmup": warmup,
            "runs": runs,
            "timeout_ms": timeout_ms,
        },
        "soundness_mismatches": soundness_mismatches,
        "problems": results,
    });

    if let Some(parent) = Path::new(&out_path).parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).expect("create output parent directory");
    }
    fs::write(
        &out_path,
        serde_json::to_string_pretty(&payload).expect("serialize JSON"),
    )
    .expect("write Grimsel evaluation JSON");
    assert_eq!(
        soundness_mismatches, 0,
        "Grimsel soundness mismatches must be 0"
    );
}

// ---------------------------------------------------------------------------
// Bidirectional Cross-Replay of External IBSC Counterexamples in Native Dogwood
// ---------------------------------------------------------------------------

#[derive(Debug, Deserialize)]
struct CrossReplayTraceEvent {
    timestamp: i64,
    action: String,
    kind: String,
    #[serde(default)]
    input: BTreeMap<String, i64>,
    #[serde(default)]
    output: BTreeMap<String, i64>,
}

#[derive(Debug, Deserialize)]
struct CrossReplayItem {
    id: String,
    events: Vec<CrossReplayTraceEvent>,
}

fn map_to_dw_record(fields: &BTreeMap<String, i64>) -> Value {
    // Canonical bijection n in Z>=0 <-> "id_{n}" in Sigma* for pure-equality identifier fields
    let mut rec = BTreeMap::new();
    for (k, v) in fields {
        rec.insert(k.clone(), Value::String(format!("id_{v}")));
    }
    Value::Object(rec)
}

#[test]
#[ignore = "Cross-replay IBSC counterexample traces in native Dogwood Authorizer"]
fn cross_replay_ibsc_traces() {
    let in_path = std::env::var("GRIMSEL_LEGOS_CROSS_REPLAY_IN")
        .expect("GRIMSEL_LEGOS_CROSS_REPLAY_IN must be set");
    let out_path = std::env::var("GRIMSEL_LEGOS_CROSS_REPLAY_OUT")
        .expect("GRIMSEL_LEGOS_CROSS_REPLAY_OUT must be set");

    let raw = fs::read_to_string(&in_path).expect("read cross-replay input JSON");
    let items: Vec<CrossReplayItem> =
        serde_json::from_str(&raw).expect("parse cross-replay items JSON");

    let cfg = strict_ticks_config(DEFAULT_TIMEOUT_MS);
    let verifier = ReplayVerifier::new(cfg.clone());
    let mut reports = Vec::with_capacity(items.len());
    let mut verified_count = 0usize;

    for item in &items {
        let problem = COMMON_PROBLEMS
            .iter()
            .find(|p| p.id == item.id)
            .unwrap_or_else(|| panic!("unknown problem id in cross-replay: {}", item.id));
        let (lhs, rhs) = compile_pair(problem, &cfg);

        // Verify StrictTicks monotonicity on IBSC trace.
        for pair in item.events.windows(2) {
            assert!(
                pair[0].timestamp < pair[1].timestamp,
                "[{}] IBSC trace violates StrictTicks: {} >= {}",
                item.id,
                pair[0].timestamp,
                pair[1].timestamp
            );
        }

        let events: Vec<Event> = item
            .events
            .iter()
            .map(|ev| {
                let input_val = map_to_dw_record(&ev.input);
                let mut builder = Event::builder_for(&["App", "Action"], &ev.action, &ev.kind)
                    .timestamp(ev.timestamp)
                    .principal_for("App::Agent", "agent0")
                    .resource_for("App::Gateway", "gw0")
                    .logged_field("input", input_val.clone());
                if ev.kind == "response" {
                    builder = builder.logged_field("output", map_to_dw_record(&ev.output));
                }
                if ev.kind == "request" {
                    builder = builder.request_context_field("input", input_val);
                }
                builder.build()
            })
            .collect();

        let witness = verifier
            .verify_trace(
                &[
                    ("lhs", lhs.lowered(), DecisionKind::Allow),
                    ("rhs", rhs.lowered(), DecisionKind::Deny),
                ],
                DeploymentSchedule::ColdStart,
                &events,
            )
            .unwrap_or_else(|e| {
                panic!(
                    "[{}] IBSC counterexample failed native Dogwood replay: {e}",
                    item.id
                )
            });

        assert_eq!(
            witness.status,
            WitnessStatus::VerifiedReplay,
            "[{}] expected VerifiedReplay on IBSC trace",
            item.id
        );
        verified_count += 1;
        reports.push(json!({
            "id": item.id,
            "event_count": events.len(),
            "dogwood_lhs_decision": "Allow",
            "dogwood_rhs_decision": "Deny",
            "verified_replay": true,
        }));
    }

    let out = json!({
        "checked_count": items.len(),
        "verified_count": verified_count,
        "all_verified": verified_count == items.len(),
        "items": reports,
    });
    fs::write(
        &out_path,
        serde_json::to_string_pretty(&out).expect("serialize cross-replay report"),
    )
    .expect("write cross-replay report");
}
