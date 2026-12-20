# Grimsel Analyzer

[![Website](https://img.shields.io/badge/Website-grimselstack.com-2563eb.svg)](https://grimselstack.com)
[![Rust: 1.90+](https://img.shields.io/badge/Rust-1.90%2B-orange.svg)](Cargo.toml)
[![Dogwood: 1.2.0](https://img.shields.io/badge/Dogwood-1.2.0-2ea44f.svg)](https://github.com/dogwood-policy/dogwood)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

English | [简体中文](README_zh.md) | [Website (grimselstack.com)](https://grimselstack.com)

**Grimsel Analyzer** is a pre-deployment static analysis and formal verification tool for [Dogwood](https://github.com/dogwood-policy/dogwood) temporal access-control policies and [Grimsel](https://github.com/liusmycroft/grimsel) authorization configurations.

It ships two binaries:

- **`grimsel-analyzer`** — command-line analyzer for access summaries, static defect checks, data perimeter verification, and CI policy-diff gates.
- **`grimsel-analyzer-service`** — asynchronous HTTP/SSE analysis service with bounded solver concurrency, persistent findings tracking, and built-in Grimsel presets.

Explore the architecture, guides, and live overview at [grimselstack.com](https://grimselstack.com).

## Architecture & How It Works

![Grimsel Analyzer Architecture](docs/assets/architecture-en.svg)

Grimsel Analyzer compiles Dogwood temporal policies (`.dw`), Cedar action schemas (`.cedarschema`), event schemas (`.dwschema`), and optional Global Registry snapshots (`registry.toml` or Security Model Bundles) into symbolic constraints solved by the [cvc5](https://cvc5.github.io/) SMT solver:

- **Apps & Scenarios (`grimsel-analyzer` CLI / CI Pipelines / Console)**: Covers CI no-new-access policy gates, four-dimensional safety perimeter proofs (identity, resource, network, and information flow), six static temporal policy defect checks, three-layer access summaries (`Sigma_zero`, `Sigma_may`, `Sigma_cond`, with optional Cedar ceiling export), and policy equivalence / disjointness checks.
- **Core Services (`grimsel-analyzer-service` / Verification Engine)**: Provides an async `/v1/analyzer/*` HTTP/SSE verification service backed by a layered symbolic solver (cold-start folding, conservative over-approximation, exact decidable temporal solving, and bounded-history verification via `--max-history`, defaulting to `partitioned` mode for Grimsel). Every candidate violation is replayed on the official Dogwood engine (`=1.2.0`) before being reported, alongside `model_hash` and Global Registry consistency checks.
- **Infrastructure & Foundation**: Built on Dogwood (`=1.2.0`), Cedar (`cedar-policy` / `cedar-policy-symcc`), the `cvc5` SMT solver with a bounded worker pool, an embedded Grimsel v2.1.0 schema snapshot, and `redb` persistent storage for findings tracking.

## How the Three Components Work Together

![Grimsel Three-Component Collaboration](docs/assets/collaboration-en.svg)

- **Pre-Rollout Verification Loop (`Grimsel ↔ Grimsel Analyzer`)**: Whenever the Global Registry or `.dw` policy pack changes, **Grimsel** compiles an immutable Security Model Bundle (`model_hash`). **Grimsel Analyzer** fetches `GET /v1/verification/bundle` with an `Admin Key`, runs partitioned temporal SMT checks (`cvc5`) for policy validation, no-new-access diffs, and 4D safety perimeters, and returns a gate verdict (with concrete counterexample traces on failure) before production rollout.
- **Runtime Enforcement Loop (`Grimsel ↔ Grimsel Box`)**: Verified models govern AI agents running inside **Grimsel Box** OS-level sandboxes. Every intercepted action calls `dbox-server` (`POST /v1/decide`) fail-closed and reports execution outcomes and file digests (`POST /v1/record`), while `dbox-redactor` (optional) scans mounted outbox files read-only (`:ro`) for controlled release.

## Prerequisites & Installation

1. **Rust 1.90+** (workspace edition 2024).
2. **`cvc5`** (`>= 1.0.5` recommended): download a static binary from [cvc5 Releases](https://github.com/cvc5/cvc5/releases) and place it on `PATH`. You can also pass `--cvc5 <PATH>` or set the `CVC5` environment variable.

Build both binaries from source:

```bash
git clone https://github.com/liusmycroft/grimsel-analyzer.git
cd grimsel-analyzer
cargo build --release
```

Compiled binaries are placed at `target/release/grimsel-analyzer` and `target/release/grimsel-analyzer-service`.

## Quick Start (CLI)

Pass either `--schema <actions.cedarschema>` (with optional `--event-schema <events.dwschema>`), `--grimsel-schema` (for the built-in Grimsel v2.1.0 schema snapshot), or `--bundle <bundle.json>` (from Grimsel `GET /v1/verification/bundle`). When `--grimsel-schema`, `--bundle`, or a Grimsel action schema is active, `--engine` automatically defaults to `partitioned` to match Grimsel runtime partitioning. Use `perimeter --preset <ID>` or `analyze --preset <ID>` (`grimsel-standard`, `grimsel-secret-exfil-strict`, or `grimsel-delegation-guard`) to run four-dimensional data perimeter proofs (`validate` focuses on static defects and Policy-Registry consistency and rejects `--preset` to prevent false-green CI passes; pass `--registry <registry.toml>` on `validate`, `perimeter`, or `analyze` for offline Policy-Registry checks). The examples below run from the repository root against the included sample policies:

```bash
# 1. Summarize effective access across Sigma_zero / Sigma_may / Sigma_cond (exit 0)
./target/release/grimsel-analyzer \
  --schema fixtures/01_zero_history_cold_start/actions.cedarschema \
  --event-schema fixtures/01_zero_history_cold_start/events.dwschema \
  analyze --policy fixtures/01_zero_history_cold_start/policies.dw

# 2. Validate policies and detect static temporal defects (exit 1: detects defects)
./target/release/grimsel-analyzer \
  --schema fixtures/10_defects_and_sa/10a_unsat_and_redundant_guards/actions.cedarschema \
  --event-schema fixtures/10_defects_and_sa/10a_unsat_and_redundant_guards/events.dwschema \
  validate --policy fixtures/10_defects_and_sa/10a_unsat_and_redundant_guards/policies.dw

# 3. Validate with a perimeter & explicit exemption config (exit 0)
./target/release/grimsel-analyzer \
  --schema fixtures/10_defects_and_sa/10c_declared_exemption_clean/actions.cedarschema \
  --event-schema fixtures/10_defects_and_sa/10c_declared_exemption_clean/events.dwschema \
  validate --policy fixtures/10_defects_and_sa/10c_declared_exemption_clean/policies.dw \
  --perimeter fixtures/10_defects_and_sa/10c_declared_exemption_clean/perimeter.json

# 4. Verify a policy update grants no new access (exit 1: detects escalation)
./target/release/grimsel-analyzer \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  check-no-new-access \
  --existing fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --new fixtures/05_host_strict_overflow_escalation/new_policies.dw

# 5. Verify two policy sets are authorization-equivalent (exit 0)
./target/release/grimsel-analyzer \
  --schema fixtures/01_zero_history_cold_start/actions.cedarschema \
  --event-schema fixtures/01_zero_history_cold_start/events.dwschema \
  check-equivalent \
  --left fixtures/01_zero_history_cold_start/policies.dw \
  --right fixtures/01_zero_history_cold_start/policies.dw

# 6. Verify allowed access is disjoint from a disallowed access spec (exit 1: overlap found)
./target/release/grimsel-analyzer \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  check-disjoint \
  --policy fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --access fixtures/05_host_strict_overflow_escalation/new_policies.dw
```

Pass `--format json` for structured output in CI pipelines. Exit codes: `0` passed/proved, `1` finding or counterexample detected (including conservative unknown), `2` input or solver error.

## HTTP Service & Grimsel Integration

Start `grimsel-analyzer-service` to expose asynchronous `/v1/analyzer/*` HTTP/SSE endpoints and connect it to a running Grimsel server. Pass the Grimsel Admin Key via `GRIMSEL_ADMIN_KEY` (or `--grimsel-key`; deprecated fallback: `DBOX_ADMIN_TOKEN`) and protect `/v1/analyzer/*` endpoints via `GRIMSEL_ANALYZER_API_TOKEN` (or `--api-token`; deprecated fallback: `ANALYZER_API_TOKEN`):

```bash
export GRIMSEL_ADMIN_KEY="<your-grimsel-admin-key>"
export GRIMSEL_ANALYZER_API_TOKEN="<your-analyzer-api-token>"
./target/release/grimsel-analyzer-service \
  --listen 127.0.0.1:8081 \
  --grimsel-url http://127.0.0.1:8080 \
  --db-path ./grimsel-analyzer-service.redb
```

When `--grimsel-url` is configured, `--engine` defaults to `partitioned` (overridable via `--engine <partitioned|global>` or per-job `options.engine_mode`), and omitted `policy`, `schema`, `event_schema`, or `registry` fields on `POST /v1/analyzer/jobs` are fetched atomically from Grimsel `GET /v1/verification/bundle` (verifying `model_hash`, `schema_version`, `documents`, `document_spans`, and Global Registry consistency, falling back to legacy endpoints or the embedded Grimsel schema snapshot when unavailable). Omitted `schema` / `event_schema` on `POST /v1/analyzer/explain` also resolve from `--grimsel-url` (falling back to the embedded snapshot), while `policy` is required. Three built-in 4D white-box set-inclusion perimeter presets are available out of the box:

- `grimsel-standard` — balanced baseline covering delegation bounds, host and in-workspace credential paths (`*/.ssh/*`, `*/.aws/*`), positive `containsAll` egress clearance, destructive sink integrity, transition provenance/authority (including `from_integ_classes` / `removed_integ_classes`), and fail-closed context completeness.
- `grimsel-secret-exfil-strict` — strict zero-secret-egress and taint declassification perimeter.
- `grimsel-delegation-guard` — multi-hop delegation scope, depth, risk propagation, and white-box sink clearance guard.

Inspect presets and submit a perimeter verification job:

```bash
curl -s -H "Authorization: Bearer $GRIMSEL_ANALYZER_API_TOKEN" \
  http://127.0.0.1:8081/v1/analyzer/presets

curl -s -X POST http://127.0.0.1:8081/v1/analyzer/jobs \
  -H 'Content-Type: application/json' \
  -H "Authorization: Bearer $GRIMSEL_ANALYZER_API_TOKEN" \
  -d '{"kind":"perimeter","perimeter_preset":"grimsel-standard"}'
```

Poll `GET /v1/analyzer/jobs/{job_id}` or stream live progress over `GET /v1/analyzer/jobs/{job_id}/stream`.

## Running Tests

```bash
cargo test --workspace
```

## Documentation

- [CLI, Perimeter & Defect Guide (Chinese)](docs/guide/cli-and-defects-guide.md) — subcommands, flags, `perimeter.json` format, defect remediation, and HTTP API reference.
- [Sample Policy Fixtures (Chinese)](fixtures/README.md) — ready-to-run Dogwood examples and `dogwood` CLI comparison commands.
- [Benchmarks (Chinese)](docs/benchmarks/benchmarks.md) — benchmark overview and reproduction commands.

## Ecosystem, Attribution & License

- **Grimsel Ecosystem**: [Grimsel](https://github.com/liusmycroft/grimsel) · [Grimsel Analyzer](https://github.com/liusmycroft/grimsel-analyzer) · [Grimsel Box](https://github.com/liusmycroft/grimsel-box) · [grimselstack.com](https://grimselstack.com)
- **Upstream Technologies**: builds on the official [Dogwood](https://github.com/dogwood-policy/dogwood) policy language (`=1.2.0`), [Cedar](https://github.com/cedar-policy/cedar) (`cedar-policy` and `cedar-policy-symcc`), and [cvc5](https://cvc5.github.io/).
- **License**: Licensed under [Apache-2.0](LICENSE).
