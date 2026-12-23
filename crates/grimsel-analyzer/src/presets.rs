use serde::{Deserialize, Serialize};

use crate::perimeter::{
    FlowPerimeter, IdentityPerimeter, NetworkPerimeter, PerimeterConfig, RequiredContextAttrRule,
    ResourcePerimeter, TransitionGuardConfig,
};

/// Unified Security Model Bundle schema version embedded in `grimsel-analyzer`.
pub const GRIMSEL_SCHEMA_VERSION: &str = "2.1.0";

/// Static snapshot of Grimsel's augmented Cedar action schema (`.cedarschema`),
/// combining the `Box` action vocabulary with `Role` hierarchy, white-box `DboxCtx` /
/// `DboxDelegation` / `DboxTransition` context overlays, and the `agent:handoff`,
/// `agent:message`, `taint:declassify`, `taint:endorse`, and `operation:review_status` actions.
pub const GRIMSEL_ACTIONS_CEDARSCHEMA_SNAPSHOT: &str = r#"// Grimsel Security Model Bundle action schema (version 2.1.0).
// The fixed action vocabulary enforced by grimsel-box, augmented with Role hierarchy
// and white-box DboxCtx / DboxTransition context types.
//
// The action names the mechanism. The principal and resource are fixed identities, and
// every per-call argument lives under `context.input`.
//
// Two constraints shape every declaration:
//
// - The `input` group is required by the engine: the temporal extension derives an
//   event's declared fields from the action's `input` record and nothing else, so a
//   flat context makes every `when temporal { … }` predicate a hard load error.
// - Cedar treats each context declaration as a closed record, and the schema is bound
//   to every request, so a missing, extra, or mistyped field is a hard error instead
//   of a silent policy miss.
//
// A binding whose inputs are all fixed at composition time is configuration, not an
// action, and is declared in grimsel-box.toml instead.

namespace Box {

// ─────────────────────────────────────────────────────────────────────────────
// ── Fixed identities ─────────────────────────────────────────────────────────
// ─────────────────────────────────────────────────────────────────────────────

// Roles form a DAG; agents inherit from assigned roles.
entity Role in [Role];

// The agent is the principal
entity Agent in [Role];

// Dogwood requires a resource. The runtime always supplies Box::Resource::"unused"
entity Resource;

// ──────────────────────────────────────────────────────────────────────────────
// ── Filesystem ────────────────────────────────────────────────────────────────
// ──────────────────────────────────────────────────────────────────────────────

// Granular operations for the different filesystem calls using the Kernel verbs.
// Each action declares its own operation enum, so a verb the enum does not declare is a
// load error, not a rule that quietly never matches. This allows customers to write
// policies like this one:
//
//   forbid (principal, action == Box::Action::"fs:write", resource)
//   when { context.input.operation == Box::FsWriteOperation::"set_permissions" };
//
// Every filesystem input declares `operation`, and no other input does. `fs:move` raises
// one verb today. `fs:other` is declared, never produced: no kernel verb maps to it, and it
// is reserved for a verb upstream has not yet added. Their enums exist so a verb added
// later is an addition, not a new field.

entity FsReadOperation enum [
  "read_content", 
  "read_metadata", 
  "enumerate", 
  "read_link", 
  "change_dir", 
  "exec"
];

entity FsWriteOperation enum [
  "write_content",
  "create_dir", 
  "set_permissions", 
  "symlink"
];

entity FsDeleteOperation enum [ 
  "remove_file", 
  "remove_dir" 
];

entity FsMoveOperation enum [
  "rename"
];

entity FsOtherOperation enum [
  "other"
];

// How an effect ended, on the `output` of a filesystem response event. A failed
// effect raises `::error` instead, so there is no failure value here; a response
// means the effect happened or may have happened. An open issues a descriptor whose
// bytes move later, and a dropped permit records `indeterminate`, so a rule that
// counts completed effects reads `output.result` and excludes both.
entity FsResponseResult enum ["completed", "descriptor_issued", "indeterminate"];

type FsResponseOutput = {
  result: FsResponseResult
};

type FsReadInput = {
  path: String, // the target, trusted-canonicalized before authorization
  operation: FsReadOperation
};

type FsWriteInput = {
  path: String,
  operation: FsWriteOperation
};

type FsDeleteInput = {
  path: String,
  operation: FsDeleteOperation
};

type FsMoveInput = {
  path: String,
  operation: FsMoveOperation
};

type FsOtherInput = {
  path: String,
  operation: FsOtherOperation
};

// Read content or metadata, enumerate a directory, read a link, change directory, or
// test executability. Running a program is a shell decision, never a filesystem one.
action "fs:read" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: FsReadInput, output?: FsResponseOutput, dbox?: DboxCtx }
};

// Write content, create a directory, change permission bits, or create a symlink.
action "fs:write" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: FsWriteInput, output?: FsResponseOutput, dbox?: DboxCtx }
};

// Remove a file or an empty directory. A recursive delete decomposes into one decision
// per entry.
action "fs:delete" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: FsDeleteInput, output?: FsResponseOutput, dbox?: DboxCtx }
};

// Rename or move a path. Each identity is judged separately — one decision per path —
// so a rule bounds a move by bounding each side.
action "fs:move" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: FsMoveInput, output?: FsResponseOutput, dbox?: DboxCtx }
};

// Declared, never produced: an operation the four verbs do not name, reserved for a verb
// upstream has not yet added. A rule reaches it only by naming `fs:other`, so an unmapped
// verb never inherits a permit.
action "fs:other" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: FsOtherInput, output?: FsResponseOutput, dbox?: DboxCtx }
};

// ─────────────────────────────────────────────────────────────────────────────
// ── Network ──────────────────────────────────────────────────────────────────
// ─────────────────────────────────────────────────────────────────────────────

// The L4 connect input. `ip4` and `ip6` are the pinned address after resolution, each absent
// before it. An IPv6 destination that carries an IPv4 address populates both; a plain IPv4
// destination populates `ip4` alone, because one IPv4 address has many IPv6 encodings.
type NetworkConnectInput = {
  host: String,
  ip4?: String,
  ip6?: String,
  port: Long
};

// The L7 HTTP input. `body_bytes` is the offer on a `::request` and the delivery on a
// `::response`, so an outbound budget sums `::response`.
type NetworkRequestInput = {
  host: String,
  port: Long,
  method: String,
  // The URL path. The same name is a filesystem path on `fs:*`, so a rule that reads
  // `context.input` names actions of one family.
  path: String,
  body_bytes: Long,
  // Whether the gateway terminated TLS and parsed the exchange.
  intercepted: Bool
};

// The reply, on the `output` of an `http:request` response event. `status` is the
// upstream's status code. A `::response` with no `output` is a request that left the box
// and got no reply, so a rule on `output.status` does not match it.
type NetworkResponseOutput = {
  status: Long
};

// How a connect ended, on the `output` of a `net:connect` response event. `connected` is
// false only for a connect that definitely failed, so a rule that counts opened sockets
// names `output.connected: true`.
type NetworkConnectOutput = {
  connected: Bool
};

// The L4 connect, raised once per pinned address. Holds even against an agent that
// links its own TLS. Every dial records one `net:connect::response`, failed or not.
action "net:connect" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: NetworkConnectInput, output?: NetworkConnectOutput, dbox?: DboxCtx }
};

// The L7 HTTP decision. The reply decides nothing. One exchange records exactly one
// `http:request::response`, at reply time, carrying the delivered `input.body_bytes` and
// the reply's `output.status` — a safe one-per-exchange key for a counting rule.
action "http:request" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: NetworkRequestInput, output?: NetworkResponseOutput, dbox?: DboxCtx }
};

type WebSocketConnectInput = {
  host: String,
  port: Long,
  method: String,
  path: String,
  intercepted: Bool
};

action "websocket:connect" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: WebSocketConnectInput, output?: NetworkResponseOutput, dbox?: DboxCtx }
};

// ─────────────────────────────────────────────────────────────────────────────
// ── Shell ────────────────────────────────────────────────────────────────────
// ─────────────────────────────────────────────────────────────────────────────
//
// A command line is judged once, after the Shell has parsed it, expanded it, and
// resolved its first word to a program — at every dispatch route, so `sh <file>`,
// traps, `find -exec`, `xargs`, and `io.popen` each get their own decision
// (docs/design/decisions.md#one-admission-point-after-resolution). A resolved line
// raises exactly one of `shell:exec` or `shell:spawn`.

// The resolved command line. `program` is what the first word RESOLVED to, never how
// it was spelled — `alias safe=rm` makes the spelling `safe`. `arg1`/`arg2` are named
// fields because Cedar's `Set` is unordered with no index operator; `arg_count` lets a
// rule refuse a line longer than the positions this schema exposes. A rule MUST guard
// `arg1`/`arg2` with `has` — an unguarded read is a load error. `cwd` is tracked by
// the box (`cd` is admitted as `fs:read`), never reported by the workload.
type ShellExecInput = {
  command: String,
  program: String,
  arg1?: String,
  arg2?: String,
  arg_count: Long,
  cwd: String
};

// `ShellExecInput` plus `program_path`, the resolved absolute path of the binary that
// will run. Deliberately not `path`: that name already means a filesystem path on
// `fs:*` and a URL path on `http:request`.
type ShellSpawnInput = {
  command: String,
  program: String,
  program_path: String,
  credential_reads?: Set<String>,
  arg1?: String,
  arg2?: String,
  arg_count: Long,
  cwd: String
};

// The end of a command, on the `output` of a `shell:exec` or `shell:spawn` response
// event. `status` is the exit status of the command, and a non-zero status is still a
// `::response`. A process that a signal ends reports 128 plus the signal number. A
// permitted host binary that the box cannot start reports 126. A command that ends with
// no reported status, because its deadline or its client stopped it, reports -1. A
// background command (`&`) records its own status when it ends, not when it starts.
// The workload can set the status of a `shell:exec` command, for example with a shell
// function of the same name. A rule that needs the status of a host binary reads
// `shell:spawn` and pins `program_path`.
type ShellResponseOutput = {
  status: Long
};

// A resolved command line whose program the Shell implements.
action "shell:exec" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: ShellExecInput, output?: ShellResponseOutput, dbox?: DboxCtx }
};

// A resolved command line handed to a host binary inside the containment domain. A
// separate action, so a permit on `shell:exec` cannot silently grant host-binary
// execution. The binary runs against the kernel: no `fs:*` decision fires for anything
// it does and one verdict covers its process tree; its network still meets the egress
// gateway.
action "shell:spawn" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: ShellSpawnInput, output?: ShellResponseOutput, dbox?: DboxCtx }
};

// ─────────────────────────────────────────────────────────────────────────────
// ── MCP ──────────────────────────────────────────────────────────────────────
// ─────────────────────────────────────────────────────────────────────────────

// One request to a connected MCP server, for every MCP method. `server` is the name
// the operator's file assigns; `method` is the JSON-RPC method. The per-item identity
// is optional and present only for the method that carries it: `tool` for `tools/call`,
// `prompt` for `prompts/get`, `uri` for `resources/read`. A `*/list` or other method
// with no per-item identity carries `server` and `method` alone.
type McpCallInput = {
  server: String,
  method: String,
  tool?: String,
  prompt?: String,
  uri?: String
};

// The reply on the `output` of an `mcp:call` or per-tool MCP response event.
type McpCallOutput = {
  outcome?: String,
  content_sha256?: String,
  scope?: String
};

// One action with a typed context, for EVERY MCP method, NOT one generated action per
// tool: a generated group action is never raised, so a temporal rule against it counts
// nothing — a fail-open (groups removed by commit `cbd983e`). The
// rule shapes fire:
//
//   every request on one server:  when { context.input.server == "issues-mcp" }
//   one method on a server:        when { context.input.method == "resources/read" }
//   one tool refused by name:      forbid … when { context.input has tool && context.input.tool == "AddComment" }
//   one resource by uri:           forbid … when { context.input has uri && context.input.uri like "file:///etc/*" }
action "mcp:call" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: McpCallInput, output?: McpCallOutput, dbox?: DboxCtx }
};

// ── Per-tool typed actions ──────────────────────────────────────────────────
//
// Each server-namespaced tool action is emitted by `box policy generate-schema` from a server's
// `tools/list` and composed onto this canonical schema at load.


type DboxDelegation = {
  origin: String,
  chain: Set<String>,
  hop_count: Long,
  scopes: Set<String>,
  task_id: String,
  in_scope: Bool,
  clearance?: Set<String>
};
type DboxTransition = {
  object_version: Long,
  from_conf: Set<String>,
  to_conf: Set<String>,
  removed_conf: Set<String>,
  from_conf_classes: Set<String>,
  removed_conf_classes: Set<String>,
  from_integ: Set<String>,
  to_integ: Set<String>,
  removed_integ: Set<String>,
  from_integ_classes: Set<String>,
  removed_integ_classes: Set<String>,
  provenance_clean: Bool,
  approval_verified: Bool,
  submitter: String,
  requester: String,
  approver: String
};
type DboxCtx = {
  delegation?: DboxDelegation,
  direct_roles: Set<String>,
  conf: Set<String>,
  integ: Set<String>,
  conf_classes: Set<String>,
  integ_classes: Set<String>,
  payload_conf: Set<String>,
  payload_integ: Set<String>,
  payload_conf_classes: Set<String>,
  payload_integ_classes: Set<String>,
  res_conf?: Set<String>,
  res_integ?: Set<String>,
  res_tags?: Set<String>,
  scoped_targets: Set<String>,
  scoped_channels: Set<String>,
  scoped_pair_matched: Bool,
  transition?: DboxTransition,
  risk: Long
};
type AgentHandoffInput = {
  from_agent: String,
  to_agent: String,
  to_group: String,
  task_id: String,
  session_id?: String,
  direction?: String,
  message_id?: String,
  content_sha256?: String
};
type AgentMessageInput = {
  from_agent: String,
  to_agent: String,
  to_group: String,
  task_id: String,
  channel?: String,
  session_id?: String,
  message_id?: String,
  content_sha256?: String
};
type TaintDeclassifyInput = {
  object_id: String,
  content_sha256: String,
  requester: String,
  approver: String,
  reason: String
};
type TaintEndorseInput = {
  object_id: String,
  content_sha256: String,
  requester: String,
  approver: String,
  reason: String
};
action "agent:handoff" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: AgentHandoffInput, dbox?: DboxCtx }
};
action "agent:message" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: AgentMessageInput, dbox?: DboxCtx }
};
action "taint:declassify" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: TaintDeclassifyInput, dbox?: DboxCtx }
};
action "taint:endorse" appliesTo {
  principal: Agent,
  resource: Resource,
  context: { input: TaintEndorseInput, dbox?: DboxCtx }
};
action "operation:review_status" appliesTo {
  principal: [Agent],
  resource: [Resource],
  context: {
    input: {
      completion_id: Long,
      status: String,
      object_ref: String,
      path: String
    },
    dbox?: DboxCtx
  }
};
}
"#;

/// Static snapshot of Grimsel's pinned Dogwood event schema (`.dwschema`)
/// with `callerResource` pinned to `resource` for group-sharded temporal evaluation.
pub const GRIMSEL_EVENTS_DWSCHEMA_SNAPSHOT: &str = r#"// The request/response/error event-schema convention: for every action A, derive a
// `request` decision event (input fields + reserved scope/uid), a `response`
// history event (input + output fields + reserved), and an `error` history event.
//
// `callerPrincipal`/`callerResource`, not AgentCore's `eventPrincipal`/
// `eventResource` spelling: the vendored engine hardcodes the scope mirror under
// the `caller*` names, so a differently named field is never populated and a
// pattern on it silently matches nothing. Adopt the AgentCore names at the next
// vendored re-sync.

decision event <A>::request {
    ...inputs(A),
    callerPrincipal: principalType(A),
    pin callerResource: resourceType(A) = resource,
    requestId:      String,
}

event <A>::response {
    ...inputs(A),
    ...outputs(A),
    callerPrincipal: principalType(A),
    pin callerResource: resourceType(A) = resource,
    requestId:      String,
}

// Carries the failing call's inputs; a failure has no outputs to record.
event <A>::error {
    ...inputs(A),
    callerPrincipal: principalType(A),
    pin callerResource: resourceType(A) = resource,
    requestId:      String,
}
"#;

/// Built-in 4D data perimeter baseline preset targeting the Grimsel extended schema.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PerimeterPreset {
    pub id: String,
    pub name: String,
    pub description: String,
    pub config: PerimeterConfig,
}

/// Compatibility verdict for a verification bundle's declared `schema_version` against the
/// analyzer's supported Grimsel schema contract ([`GRIMSEL_SCHEMA_VERSION`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BundleSchemaCompatibility {
    /// `schema_version` was omitted or blank; legacy/unspecified contract.
    Unspecified,
    /// `schema_version` matches [`GRIMSEL_SCHEMA_VERSION`].
    Compatible,
    /// `schema_version` is present and unsupported by this analyzer build.
    Incompatible {
        declared: String,
        supported: &'static str,
        message: String,
    },
}

impl BundleSchemaCompatibility {
    /// Returns `true` when `schema_version` was explicitly declared and is unsupported.
    pub fn is_incompatible(&self) -> bool {
        matches!(self, Self::Incompatible { .. })
    }

    /// Returns the blocking compatibility error message when incompatible.
    pub fn error_message(&self) -> Option<&str> {
        match self {
            Self::Incompatible { message, .. } => Some(message.as_str()),
            Self::Unspecified | Self::Compatible => None,
        }
    }
}

/// Unified compatibility check for a Security Model Bundle's `schema_version` shared across
/// all CLI bundle commands and `grimsel-analyzer-service` jobs.
///
/// Any explicitly supplied non-empty `schema_version` other than [`GRIMSEL_SCHEMA_VERSION`]
/// (`"2.1.0"`) is rejected as incompatible so verified status is declined.
pub fn check_bundle_schema_compatibility(
    schema_version: Option<&str>,
) -> BundleSchemaCompatibility {
    let Some(raw) = schema_version else {
        return BundleSchemaCompatibility::Unspecified;
    };
    let ver = raw.trim();
    if ver.is_empty() {
        return BundleSchemaCompatibility::Unspecified;
    }
    if ver == GRIMSEL_SCHEMA_VERSION {
        return BundleSchemaCompatibility::Compatible;
    }
    BundleSchemaCompatibility::Incompatible {
        declared: ver.to_string(),
        supported: GRIMSEL_SCHEMA_VERSION,
        message: format!(
            "Incompatible verification bundle schema_version `{ver}`: analyzer requires Grimsel schema_version `{GRIMSEL_SCHEMA_VERSION}`; verified status is declined."
        ),
    }
}

/// Returns a canonicalized representation of a Cedar action schema (`.cedarschema`) suitable
/// for comment- and formatting-insensitive digest computation.
pub fn canonicalize_cedar_schema_for_digest(src: &str) -> String {
    if let Ok((frag, _)) = cedar_policy::SchemaFragment::from_cedarschema_str(src)
        && let Ok(json_val) = frag.to_json_value()
        && let Ok(rendered) = serde_json::to_string(&json_val)
    {
        return rendered;
    }
    strip_comments_and_normalize_ws(src)
}

/// Returns a canonicalized representation of a Dogwood event schema (`.dwschema`) suitable
/// for comment- and formatting-insensitive digest computation.
pub fn canonicalize_event_schema_for_digest(src: &str) -> String {
    strip_comments_and_normalize_ws(src)
}

/// Returns `(actions_cedarschema, events_dwschema)` static snapshots matching Grimsel.
pub fn grimsel_schema_snapshot() -> (&'static str, &'static str) {
    (
        GRIMSEL_ACTIONS_CEDARSCHEMA_SNAPSHOT,
        GRIMSEL_EVENTS_DWSCHEMA_SNAPSHOT,
    )
}

/// Strips `//` line comments and normalizes whitespace outside string literals so two schema
/// texts differing only in header comments or formatting compare equal.
fn strip_comments_and_normalize_ws(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut chars = src.chars().peekable();
    let mut in_string = false;
    let mut escaped = false;
    let mut pending_space = false;

    while let Some(ch) = chars.next() {
        if in_string {
            out.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_string = false;
            }
            continue;
        }
        if ch == '/' && chars.peek() == Some(&'/') {
            for c in chars.by_ref() {
                if c == '\n' {
                    break;
                }
            }
            pending_space = !out.is_empty();
            continue;
        }
        if ch.is_whitespace() {
            pending_space = !out.is_empty();
            continue;
        }
        if pending_space {
            out.push(' ');
            pending_space = false;
        }
        if ch == '"' {
            in_string = true;
        }
        out.push(ch);
    }
    out
}

/// Compares two Cedar action schemas (`.cedarschema`) structurally by parsed AST/JSON
/// representation (ignoring comments and formatting differences).
pub fn cedar_schemas_equivalent(a: &str, b: &str) -> bool {
    if a == b {
        return true;
    }
    if let (Ok((frag_a, _)), Ok((frag_b, _))) = (
        cedar_policy::SchemaFragment::from_cedarschema_str(a),
        cedar_policy::SchemaFragment::from_cedarschema_str(b),
    ) && let (Ok(json_a), Ok(json_b)) = (frag_a.to_json_value(), frag_b.to_json_value())
    {
        return json_a == json_b;
    }
    strip_comments_and_normalize_ws(a) == strip_comments_and_normalize_ws(b)
}

/// Compares two Dogwood event schemas (`.dwschema`) ignoring comments and formatting differences.
pub fn event_schemas_equivalent(a: &str, b: &str) -> bool {
    if a == b {
        return true;
    }
    strip_comments_and_normalize_ws(a) == strip_comments_and_normalize_ws(b)
}

/// Returns `true` when `schema_src` is the Grimsel `Box` schema (either matching the embedded
/// snapshot or declaring `DboxCtx` / `DboxTransition` in `namespace Box`).
pub fn is_grimsel_action_schema(schema_src: &str) -> bool {
    cedar_schemas_equivalent(schema_src, GRIMSEL_ACTIONS_CEDARSCHEMA_SNAPSHOT)
        || (schema_src.contains("namespace Box") && schema_src.contains("type DboxCtx"))
}

/// Returns the 3 built-in Grimsel 4D `PerimeterConfig` baseline presets.
pub fn builtin_presets() -> Vec<PerimeterPreset> {
    vec![
        grimsel_standard_preset(),
        grimsel_secret_exfil_strict_preset(),
        grimsel_delegation_guard_preset(),
    ]
}

/// Looks up a built-in `PerimeterPreset` by its stable `id`.
pub fn get_preset(id: &str) -> Option<PerimeterPreset> {
    builtin_presets().into_iter().find(|p| p.id == id)
}

fn grimsel_transition_guard() -> TransitionGuardConfig {
    TransitionGuardConfig {
        actions: vec![
            r#"Box::Action::"taint:declassify""#.to_string(),
            r#"Box::Action::"taint:endorse""#.to_string(),
        ],
        provenance_clean_attr: Some("dbox.transition.provenance_clean".to_string()),
        approval_verified_attr: Some("dbox.transition.approval_verified".to_string()),
        direct_roles_attr: Some("dbox.direct_roles".to_string()),
        from_conf_classes_attr: Some("dbox.transition.from_conf_classes".to_string()),
        to_conf_attr: Some("dbox.transition.to_conf".to_string()),
        from_integ_attr: Some("dbox.transition.from_integ".to_string()),
        removed_integ_attr: Some("dbox.transition.removed_integ".to_string()),
        from_integ_classes_attr: Some("dbox.transition.from_integ_classes".to_string()),
        removed_integ_classes_attr: Some("dbox.transition.removed_integ_classes".to_string()),
        to_integ_attr: None,
        require_authority: true,
        direct_role_rules: Vec::new(),
        require_positive_from_conf_bound: true,
        from_conf_bound_actions: vec![r#"Box::Action::"taint:declassify""#.to_string()],
        require_positive_from_integ_bound: true,
        from_integ_bound_actions: vec![r#"Box::Action::"taint:endorse""#.to_string()],
    }
}

fn grimsel_required_context_attrs() -> Vec<RequiredContextAttrRule> {
    vec![
        RequiredContextAttrRule {
            actions: vec![
                r#"Box::Action::"http:request""#.to_string(),
                r#"Box::Action::"net:connect""#.to_string(),
                r#"Box::Action::"websocket:connect""#.to_string(),
                r#"Box::Action::"mcp:call""#.to_string(),
                r#"Box::Action::"fs:delete""#.to_string(),
                r#"Box::Action::"shell:exec""#.to_string(),
                r#"Box::Action::"shell:spawn""#.to_string(),
                r#"Box::Action::"agent:handoff""#.to_string(),
                r#"Box::Action::"agent:message""#.to_string(),
                r#"Box::Action::"taint:declassify""#.to_string(),
                r#"Box::Action::"taint:endorse""#.to_string(),
            ],
            attr: "dbox".to_string(),
        },
        RequiredContextAttrRule {
            actions: vec![
                r#"Box::Action::"taint:declassify""#.to_string(),
                r#"Box::Action::"taint:endorse""#.to_string(),
            ],
            attr: "dbox.transition".to_string(),
        },
    ]
}

fn grimsel_delegation_required_context_attrs() -> Vec<RequiredContextAttrRule> {
    grimsel_required_context_attrs()
}

fn grimsel_standard_preset() -> PerimeterPreset {
    PerimeterPreset {
        id: "grimsel-standard".to_string(),
        name: "Grimsel Standard 4D Baseline".to_string(),
        description: "Comprehensive white-box 4D data perimeter baseline for Grimsel enforcing delegation scope/depth/risk bounds, sensitive credential path blocking, positive set-inclusion outbound clearance, destructive sink integrity guards, fail-closed context completeness, and taint transition provenance and authority.".to_string(),
        config: PerimeterConfig {
            identity: IdentityPerimeter {
                require_delegation_in_scope_attr: Some("dbox.delegation.in_scope".to_string()),
                max_delegation_hops_attr: Some("dbox.delegation.hop_count".to_string()),
                max_delegation_hops: Some(3),
                max_risk_attr: Some("dbox.risk".to_string()),
                max_risk_score: Some(1),
                max_risk_requires_attr: Some("dbox.delegation".to_string()),
                ..IdentityPerimeter::default()
            },
            resource: ResourcePerimeter {
                sensitive_path_actions: vec![r#"Box::Action::"fs:read""#.to_string()],
                sensitive_path_attr: Some("input.path".to_string()),
                sensitive_path_patterns: vec![
                    "~/.ssh/*".to_string(),
                    "*/.ssh/*".to_string(),
                    "~/.aws/*".to_string(),
                    "*/.aws/*".to_string(),
                    "/etc/shadow".to_string(),
                    "/etc/passwd".to_string(),
                ],
                ..ResourcePerimeter::default()
            },
            network: NetworkPerimeter {
                egress_actions: vec![
                    r#"Box::Action::"http:request""#.to_string(),
                    r#"Box::Action::"net:connect""#.to_string(),
                    r#"Box::Action::"websocket:connect""#.to_string(),
                    r#"Box::Action::"mcp:call""#.to_string(),
                ],
                egress_payload_conf_attr: Some("dbox.payload_conf_classes".to_string()),
                egress_payload_integ_attr: Some("dbox.payload_integ_classes".to_string()),
                egress_res_tags_attr: Some("dbox.res_tags".to_string()),
                require_positive_conf_bound: true,
                require_target_tag_for_conf: true,
                require_clean_integ_for_conf: true,
                block_all_providers: true,
                ..NetworkPerimeter::default()
            },
            flow: FlowPerimeter {
                sensitive_sinks: vec![
                    r#"Box::Action::"http:request""#.to_string(),
                    r#"Box::Action::"net:connect""#.to_string(),
                    r#"Box::Action::"websocket:connect""#.to_string(),
                    r#"Box::Action::"shell:exec""#.to_string(),
                    r#"Box::Action::"shell:spawn""#.to_string(),
                    r#"Box::Action::"fs:delete""#.to_string(),
                    r#"Box::Action::"mcp:call""#.to_string(),
                ],
                sink_integ_clearance_attr: Some("dbox.integ_classes".to_string()),
                sink_integ_cleared_classes: Vec::new(),
                sink_integ_clearance_actions: vec![
                    r#"Box::Action::"fs:delete""#.to_string(),
                    r#"Box::Action::"shell:exec""#.to_string(),
                    r#"Box::Action::"shell:spawn""#.to_string(),
                ],
                transition_guard: Some(grimsel_transition_guard()),
                required_context_attrs: grimsel_required_context_attrs(),
                ..FlowPerimeter::default()
            },
            expected_isolation_keys: vec![vec!["callerResource".to_string()]],
            quota_rules: Vec::new(),
            static_exemptions: Vec::new(),
            registry: None,
        },
    }
}

fn grimsel_secret_exfil_strict_preset() -> PerimeterPreset {
    PerimeterPreset {
        id: "grimsel-secret-exfil-strict".to_string(),
        name: "Grimsel Secret Exfiltration Strict".to_string(),
        description: "Strict zero-secret-egress information-flow perimeter blocking credential and .env reads, forbidding any confidentiality classes on outbound sinks, enforcing fail-closed context completeness and taint transition provenance, and requiring explicit declassification between untrusted responses and sensitive sinks.".to_string(),
        config: PerimeterConfig {
            identity: IdentityPerimeter::default(),
            resource: ResourcePerimeter {
                sensitive_path_actions: vec![r#"Box::Action::"fs:read""#.to_string()],
                sensitive_path_attr: Some("input.path".to_string()),
                sensitive_path_patterns: vec![
                    "~/.ssh/*".to_string(),
                    "*/.ssh/*".to_string(),
                    "~/.aws/*".to_string(),
                    "*/.aws/*".to_string(),
                    "*.env".to_string(),
                    "*/.env".to_string(),
                    "*/.env.*".to_string(),
                    "/etc/shadow".to_string(),
                    "/etc/passwd".to_string(),
                ],
                ..ResourcePerimeter::default()
            },
            network: NetworkPerimeter {
                egress_actions: vec![
                    r#"Box::Action::"http:request""#.to_string(),
                    r#"Box::Action::"net:connect""#.to_string(),
                    r#"Box::Action::"websocket:connect""#.to_string(),
                    r#"Box::Action::"mcp:call""#.to_string(),
                ],
                egress_payload_conf_attr: Some("dbox.payload_conf_classes".to_string()),
                egress_payload_integ_attr: Some("dbox.payload_integ_classes".to_string()),
                egress_res_tags_attr: Some("dbox.res_tags".to_string()),
                cleared_targets: Vec::new(),
                enforce_cleared_targets: true,
                require_positive_conf_bound: true,
                block_all_providers: true,
                ..NetworkPerimeter::default()
            },
            flow: FlowPerimeter {
                untrusted_sources: vec![
                    r#"Box::Action::"http:request"::response"#.to_string(),
                    r#"Box::Action::"mcp:call"::response"#.to_string(),
                ],
                sensitive_sinks: vec![
                    r#"Box::Action::"http:request""#.to_string(),
                    r#"Box::Action::"net:connect""#.to_string(),
                    r#"Box::Action::"websocket:connect""#.to_string(),
                    r#"Box::Action::"shell:exec""#.to_string(),
                    r#"Box::Action::"shell:spawn""#.to_string(),
                    r#"Box::Action::"fs:delete""#.to_string(),
                    r#"Box::Action::"mcp:call""#.to_string(),
                ],
                trusted_approvals: vec![
                    r#"Box::Action::"taint:declassify"::response"#.to_string(),
                    r#"Box::Action::"taint:endorse"::response"#.to_string(),
                ],
                approval_lifetime_secs: Some(900),
                sink_integ_clearance_attr: Some("dbox.integ_classes".to_string()),
                sink_integ_cleared_classes: Vec::new(),
                sink_integ_clearance_actions: vec![
                    r#"Box::Action::"fs:delete""#.to_string(),
                    r#"Box::Action::"shell:exec""#.to_string(),
                    r#"Box::Action::"shell:spawn""#.to_string(),
                ],
                transition_guard: Some(grimsel_transition_guard()),
                required_context_attrs: grimsel_required_context_attrs(),
                ..FlowPerimeter::default()
            },
            expected_isolation_keys: vec![vec!["callerResource".to_string()]],
            quota_rules: Vec::new(),
            static_exemptions: Vec::new(),
            registry: None,
        },
    }
}

fn grimsel_delegation_guard_preset() -> PerimeterPreset {
    PerimeterPreset {
        id: "grimsel-delegation-guard".to_string(),
        name: "Grimsel Delegation Guard".to_string(),
        description: "Multi-hop delegation perimeter enforcing delegation scope intersection, hop depth limits, and upstream risk propagation on high-risk actions along with white-box set-inclusion egress clearance, destructive sink integrity, context completeness, and transition authority guards.".to_string(),
        config: PerimeterConfig {
            identity: IdentityPerimeter {
                require_delegation_in_scope_attr: Some("dbox.delegation.in_scope".to_string()),
                max_delegation_hops_attr: Some("dbox.delegation.hop_count".to_string()),
                max_delegation_hops: Some(3),
                max_risk_attr: Some("dbox.risk".to_string()),
                max_risk_score: Some(1),
                max_risk_requires_attr: Some("dbox.delegation".to_string()),
                guarded_actions: vec![
                    r#"Box::Action::"shell:exec""#.to_string(),
                    r#"Box::Action::"shell:spawn""#.to_string(),
                    r#"Box::Action::"fs:delete""#.to_string(),
                    r#"Box::Action::"http:request""#.to_string(),
                    r#"Box::Action::"net:connect""#.to_string(),
                    r#"Box::Action::"websocket:connect""#.to_string(),
                    r#"Box::Action::"mcp:call""#.to_string(),
                    r#"Box::Action::"agent:handoff""#.to_string(),
                    r#"Box::Action::"agent:message""#.to_string(),
                ],
                ..IdentityPerimeter::default()
            },
            resource: ResourcePerimeter::default(),
            network: NetworkPerimeter {
                egress_actions: vec![
                    r#"Box::Action::"http:request""#.to_string(),
                    r#"Box::Action::"net:connect""#.to_string(),
                    r#"Box::Action::"websocket:connect""#.to_string(),
                    r#"Box::Action::"mcp:call""#.to_string(),
                ],
                egress_payload_conf_attr: Some("dbox.payload_conf_classes".to_string()),
                egress_payload_integ_attr: Some("dbox.payload_integ_classes".to_string()),
                egress_res_tags_attr: Some("dbox.res_tags".to_string()),
                require_positive_conf_bound: true,
                require_target_tag_for_conf: true,
                require_clean_integ_for_conf: true,
                block_all_providers: true,
                ..NetworkPerimeter::default()
            },
            flow: FlowPerimeter {
                sensitive_sinks: vec![
                    r#"Box::Action::"shell:exec""#.to_string(),
                    r#"Box::Action::"shell:spawn""#.to_string(),
                    r#"Box::Action::"fs:delete""#.to_string(),
                    r#"Box::Action::"http:request""#.to_string(),
                    r#"Box::Action::"net:connect""#.to_string(),
                    r#"Box::Action::"websocket:connect""#.to_string(),
                    r#"Box::Action::"mcp:call""#.to_string(),
                ],
                sink_integ_clearance_attr: Some("dbox.integ_classes".to_string()),
                sink_integ_cleared_classes: Vec::new(),
                sink_integ_clearance_actions: vec![
                    r#"Box::Action::"fs:delete""#.to_string(),
                    r#"Box::Action::"shell:exec""#.to_string(),
                    r#"Box::Action::"shell:spawn""#.to_string(),
                ],
                transition_guard: Some(grimsel_transition_guard()),
                required_context_attrs: grimsel_delegation_required_context_attrs(),
                ..FlowPerimeter::default()
            },
            expected_isolation_keys: vec![vec!["callerResource".to_string()]],
            quota_rules: Vec::new(),
            static_exemptions: Vec::new(),
            registry: None,
        },
    }
}

#[cfg(test)]
mod tests {
    use dogwood_language::{PolicySchema, ServiceSchema};

    use super::*;

    #[test]
    fn grimsel_schema_snapshot_parses_cleanly() {
        let (actions, events) = grimsel_schema_snapshot();
        assert!(
            !actions.contains("flow_ok"),
            "flow_ok must be removed from Grimsel schema"
        );
        assert!(actions.contains("entity Role in [Role];"));
        assert!(actions.contains("entity Agent in [Role];"));
        assert_eq!(GRIMSEL_SCHEMA_VERSION, "2.1.0");
        assert!(actions.contains("type DboxTransition ="));
        assert!(actions.contains("from_integ_classes: Set<String>"));
        assert!(actions.contains("removed_integ_classes: Set<String>"));
        assert!(actions.contains("clearance?: Set<String>"));
        assert!(actions.contains("res_tags?: Set<String>"));
        assert!(actions.contains("scoped_targets: Set<String>"));
        assert!(actions.contains("scoped_channels: Set<String>"));
        assert!(actions.contains("scoped_pair_matched: Bool"));
        assert!(actions.contains("type McpCallOutput ="));
        assert!(actions.contains("scope?: String"));
        assert!(actions.contains("output?: McpCallOutput"));
        assert!(actions.contains(r#"action "operation:review_status""#));
        assert!(actions.contains("payload_conf_classes: Set<String>"));
        assert!(actions.contains("direct_roles: Set<String>"));
        PolicySchema::from_cedarschema_str(actions)
            .expect("GRIMSEL_ACTIONS_CEDARSCHEMA_SNAPSHOT must parse");
        ServiceSchema::builder()
            .event_schema_str(events)
            .build()
            .expect("GRIMSEL_EVENTS_DWSCHEMA_SNAPSHOT must parse");

        // Comment-stripped structural equivalence check.
        let with_extra_header = format!("// Different header comment\n\n{actions}");
        assert!(cedar_schemas_equivalent(actions, &with_extra_header));
        let with_extra_ev_header = format!("// Extra event header\n{events}");
        assert!(event_schemas_equivalent(events, &with_extra_ev_header));
    }

    #[test]
    fn builtin_presets_roundtrip_serde_and_lookup() {
        let presets = builtin_presets();
        assert_eq!(presets.len(), 3);
        for id in [
            "grimsel-standard",
            "grimsel-secret-exfil-strict",
            "grimsel-delegation-guard",
        ] {
            let preset = get_preset(id).expect("preset id must exist");
            assert_eq!(preset.id, id);
            let json = serde_json::to_string(&preset).expect("preset must serialize");
            let back: PerimeterPreset =
                serde_json::from_str(&json).expect("preset must deserialize");
            assert_eq!(back, preset);
        }
        assert_eq!(get_preset("nonexistent-preset"), None);
    }

    #[test]
    fn bundle_schema_compatibility_enforces_exact_supported_version() {
        assert_eq!(
            check_bundle_schema_compatibility(None),
            BundleSchemaCompatibility::Unspecified
        );
        assert_eq!(
            check_bundle_schema_compatibility(Some("")),
            BundleSchemaCompatibility::Unspecified
        );
        assert_eq!(
            check_bundle_schema_compatibility(Some("   ")),
            BundleSchemaCompatibility::Unspecified
        );
        assert_eq!(
            check_bundle_schema_compatibility(Some(GRIMSEL_SCHEMA_VERSION)),
            BundleSchemaCompatibility::Compatible
        );
        assert_eq!(
            check_bundle_schema_compatibility(Some(" 2.1.0 ")),
            BundleSchemaCompatibility::Compatible
        );

        for bad in ["0.0.1", "2.0.0", "2.2.0", "3.0.0"] {
            let verdict = check_bundle_schema_compatibility(Some(bad));
            assert!(
                verdict.is_incompatible(),
                "version `{bad}` must be incompatible"
            );
            let msg = verdict
                .error_message()
                .expect("incompatible verdict must provide explicit message");
            assert!(msg.contains(bad), "message must name `{bad}`: {msg}");
            assert!(
                msg.contains(GRIMSEL_SCHEMA_VERSION),
                "message must name supported `{GRIMSEL_SCHEMA_VERSION}`: {msg}"
            );
        }
    }
}
