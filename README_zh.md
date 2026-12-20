# Grimsel Analyzer

[![Website](https://img.shields.io/badge/Website-grimselstack.com-2563eb.svg)](https://grimselstack.com)
[![Rust: 1.90+](https://img.shields.io/badge/Rust-1.90%2B-orange.svg)](Cargo.toml)
[![Dogwood: 1.2.0](https://img.shields.io/badge/Dogwood-1.2.0-2ea44f.svg)](https://github.com/dogwood-policy/dogwood)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

[English](README.md) | 简体中文 | [项目官网 (grimselstack.com)](https://grimselstack.com)

**Grimsel Analyzer** 是面向 [Dogwood](https://github.com/dogwood-policy/dogwood) 时序访问控制策略与 [Grimsel](https://github.com/liusmycroft/grimsel) 授权配置的部署前静态分析与形式化验证工具。

项目提供两个可执行程序：

- **`grimsel-analyzer`** — 命令行分析工具，用于计算有效访问暴露面、排查策略缺陷、验证四维安全边界以及在 CI 流水线中拦截高风险策略变更。
- **`grimsel-analyzer-service`** — 异步 HTTP/SSE 分析服务，提供受控并发求解、持久化问题跟踪以及内置的 Grimsel 安全边界预设。

项目概览与架构介绍见 [Grimsel 官网（grimselstack.com）](https://grimselstack.com)。

## 架构与工作原理

![Grimsel Analyzer 架构图](docs/assets/architecture-zh.svg)

Grimsel Analyzer 将 Dogwood 时序策略（`.dw`）、Cedar 动作 Schema（`.cedarschema`）、事件 Schema（`.dwschema`）以及全局注册表（`registry.toml` 或安全模型包）编译为符号约束，交由 [cvc5](https://cvc5.github.io/) SMT 求解器完成部署前验证：

- **应用与场景（`grimsel-analyzer` CLI / CI 流水线 / 控制台联动）**：覆盖 CI 策略变更防扩权门禁、四维安全边界证明（身份、资源、网络与信息流）、6 类常见时序策略静态缺陷排查、三层访问暴露面摘要（`Sigma_zero`、`Sigma_may`、`Sigma_cond`，支持导出 Cedar 红线策略），以及策略等价与冲突检查。
- **核心服务（`grimsel-analyzer-service` / 求解与回放引擎）**：提供异步 `/v1/analyzer/*` HTTP/SSE 验证服务，内核整合无历史快速求值、保守过近似分析、常见时序模式精确求解与有界历史验证（`--max-history`），接入 Grimsel 时自动切换 `partitioned` 模式对齐线上分区语义；所有候选违例均经官方 Dogwood 引擎（`=1.2.0`）逐条回放复核，并校验安全模型包哈希（`model_hash`）与策略-全局注册表一致性。
- **基础底座**：基于 Dogwood（`=1.2.0`）、Cedar 语言层与 `cedar-policy-symcc` 符号编译器、受控并发的 `cvc5` SMT 求解器、内置 Grimsel v2.1.0 Schema 快照以及 `redb` 嵌入式存储构建。

## 三组件协作流程

![Grimsel 三组件协作流程](docs/assets/collaboration-zh.svg)

- **上线前验证闭环（`Grimsel ↔ Grimsel Analyzer`）**：调整全局注册表或 `.dw` 策略后，**Grimsel** 编译生成带唯一哈希（`model_hash`）的不可变安全模型包。**Grimsel Analyzer** 持 `Admin Key` 从 `GET /v1/verification/bundle` 拉取完整模型包，按 Partitioned 时序模式执行语法校验、无新增权限对比与四维安全边界证明，在策略上线前拦截越权与数据外泄风险并给出反例轨迹。
- **运行时执行闭环（`Grimsel ↔ Grimsel Box`）**：通过验证的模型下发后，**Grimsel Box** 在操作系统级沙箱内拦截受管 Agent 的每次文件、Shell、网络、HTTP 与 MCP 操作，实时向 `dbox-server` 请求裁决（`POST /v1/decide`）并回传执行结果与文件摘要（`POST /v1/record`）；需要对外交接文件时，可选的只读守护进程 `dbox-redactor` 以 `:ro` 权限扫描出站目录并按规则受控脱敏放行。

## 环境要求与安装

1. **Rust 1.90+**（workspace 使用 edition 2024）。
2. **`cvc5`**（建议 `>= 1.0.5`）：从 [cvc5 Releases](https://github.com/cvc5/cvc5/releases) 下载静态二进制并加入 `PATH`，也可在运行时通过 `--cvc5 <PATH>` 或环境变量 `CVC5` 指定路径。

从源码构建：

```bash
git clone https://github.com/liusmycroft/grimsel-analyzer.git
cd grimsel-analyzer
cargo build --release
```

编译完成后，可执行文件位于 `target/release/grimsel-analyzer` 与 `target/release/grimsel-analyzer-service`。

## 快速上手（命令行）

所有子命令均可通过 `--schema <actions.cedarschema>`（可选 `--event-schema <events.dwschema>`）、`--grimsel-schema`（使用内置 Grimsel v2.1.0 Schema 快照）或 `--bundle <bundle.json>`（直接读取 Grimsel `GET /v1/verification/bundle` 导出的模型包）提供 Schema。启用 `--grimsel-schema`、`--bundle` 或传入 Grimsel 动作 Schema 时，`--engine` 会自动切换为 `partitioned` 以对齐 Grimsel 运行时分区语义。四维安全边界验证请使用 `perimeter --preset <ID>` 或 `analyze --preset <ID>`（可选 `grimsel-standard` / `grimsel-secret-exfil-strict` / `grimsel-delegation-guard`）；`validate` 专注静态缺陷与策略-全局注册表一致性检查，会显式拒绝 `--preset` 以防止 CI 误判通过，且 `validate` / `perimeter` / `analyze` 均支持通过 `--registry <registry.toml>` 执行离线注册表一致性校验。以下命令可在仓库根目录直接运行：

```bash
# 1. 计算三层有效访问摘要 Sigma_zero / Sigma_may / Sigma_cond（退出码 0）
./target/release/grimsel-analyzer \
  --schema fixtures/01_zero_history_cold_start/actions.cedarschema \
  --event-schema fixtures/01_zero_history_cold_start/events.dwschema \
  analyze --policy fixtures/01_zero_history_cold_start/policies.dw

# 2. 校验策略并检测静态时序缺陷（退出码 1：检出缺陷）
./target/release/grimsel-analyzer \
  --schema fixtures/10_defects_and_sa/10a_unsat_and_redundant_guards/actions.cedarschema \
  --event-schema fixtures/10_defects_and_sa/10a_unsat_and_redundant_guards/events.dwschema \
  validate --policy fixtures/10_defects_and_sa/10a_unsat_and_redundant_guards/policies.dw

# 3. 结合安全边界与显式豁免配置执行校验（退出码 0）
./target/release/grimsel-analyzer \
  --schema fixtures/10_defects_and_sa/10c_declared_exemption_clean/actions.cedarschema \
  --event-schema fixtures/10_defects_and_sa/10c_declared_exemption_clean/events.dwschema \
  validate --policy fixtures/10_defects_and_sa/10c_declared_exemption_clean/policies.dw \
  --perimeter fixtures/10_defects_and_sa/10c_declared_exemption_clean/perimeter.json

# 4. 检查新版本策略是否引入新增访问权限（退出码 1：检出权限扩大）
./target/release/grimsel-analyzer \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  check-no-new-access \
  --existing fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --new fixtures/05_host_strict_overflow_escalation/new_policies.dw

# 5. 检查两套策略是否授权等价（退出码 0）
./target/release/grimsel-analyzer \
  --schema fixtures/01_zero_history_cold_start/actions.cedarschema \
  --event-schema fixtures/01_zero_history_cold_start/events.dwschema \
  check-equivalent \
  --left fixtures/01_zero_history_cold_start/policies.dw \
  --right fixtures/01_zero_history_cold_start/policies.dw

# 6. 检查策略允许集与目标禁止访问是否互斥（退出码 1：存在交集）
./target/release/grimsel-analyzer \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  check-disjoint \
  --policy fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --access fixtures/05_host_strict_overflow_escalation/new_policies.dw
```

添加 `--format json` 可输出适合 CI 集成的结构化 JSON 报告。退出码含义：`0` 表示通过或已证，`1` 表示检出缺陷、越界、反例或无法完全判定，`2` 表示输入或求解器错误。

## HTTP 分析服务与接入 Grimsel

启动 `grimsel-analyzer-service` 提供 `/v1/analyzer/*` 异步 HTTP/SSE 接口，通过环境变量 `GRIMSEL_ADMIN_KEY`（或 `--grimsel-key`，兼容旧变量 `DBOX_ADMIN_TOKEN`）接入运行中的 Grimsel 服务，并通过 `GRIMSEL_ANALYZER_API_TOKEN`（或 `--api-token`，兼容旧变量 `ANALYZER_API_TOKEN`）保护分析服务接口：

```bash
export GRIMSEL_ADMIN_KEY="<your-grimsel-admin-key>"
export GRIMSEL_ANALYZER_API_TOKEN="<your-analyzer-api-token>"
./target/release/grimsel-analyzer-service \
  --listen 127.0.0.1:8081 \
  --grimsel-url http://127.0.0.1:8080 \
  --db-path ./grimsel-analyzer-service.redb
```

配置 `--grimsel-url` 后，`--engine` 默认启用 `partitioned`（可通过 `--engine <partitioned|global>` 或单次作业的 `options.engine_mode` 覆盖）；提交 `/v1/analyzer/jobs` 作业时若省略 `policy`、`schema`、`event_schema` 或 `registry`，服务会自动从 Grimsel `GET /v1/verification/bundle` 拉取完整的安全模型包（校验 `model_hash`、`schema_version`、`documents`、`document_spans` 与全局注册表元数据，不可用时给出告警并回退至旧接口或内置 Grimsel Schema 快照）。`POST /v1/analyzer/explain` 要求提供 `policy`，省略的 `schema` / `event_schema` 也会优先从 `--grimsel-url` 拉取并回退至内置快照。服务内置 3 套四维安全边界预设：

- `grimsel-standard` — 通用四维基线，覆盖委托范围与深度、宿主及工作区内凭据路径拦截（含 `*/.ssh/*` 与 `*/.aws/*`）、正向 `containsAll` 白名单外发校验、破坏性操作完整性保护、脱敏与背书审批权限（含 `from_integ_classes` / `removed_integ_classes`）以及上下文完备性。
- `grimsel-secret-exfil-strict` — 严格零机密外泄基线，禁止携带机密类别外发并要求显式脱敏放行。
- `grimsel-delegation-guard` — 多跳委托防护基线，约束高危动作的委托范围、跳数、风险传播以及白盒外发边界校验。

查询可用预设并提交安全边界分析作业：

```bash
curl -s -H "Authorization: Bearer $GRIMSEL_ANALYZER_API_TOKEN" \
  http://127.0.0.1:8081/v1/analyzer/presets

curl -s -X POST http://127.0.0.1:8081/v1/analyzer/jobs \
  -H 'Content-Type: application/json' \
  -H "Authorization: Bearer $GRIMSEL_ANALYZER_API_TOKEN" \
  -d '{"kind":"perimeter","perimeter_preset":"grimsel-standard"}'
```

随后可通过 `GET /v1/analyzer/jobs/{job_id}` 轮询状态，或通过 `GET /v1/analyzer/jobs/{job_id}/stream` 订阅实时进度。

## 运行测试

```bash
cargo test --workspace
```

## 更多文档

- [CLI、安全边界配置与缺陷排查指南](docs/guide/cli-and-defects-guide.md) — 完整子命令参数、`perimeter.json` 格式、6 类缺陷修复方法与 HTTP 接口说明。
- [示例策略集使用说明](fixtures/README.md) — 内置示例策略列表与官方 `dogwood` CLI 对照用法。
- [性能基准说明](docs/benchmarks/benchmarks.md) — 核心性能结论与复现命令。

## 生态项目、上游致谢与许可证

- **Grimsel 生态**：[Grimsel](https://github.com/liusmycroft/grimsel) · [Grimsel Analyzer](https://github.com/liusmycroft/grimsel-analyzer) · [Grimsel Box](https://github.com/liusmycroft/grimsel-box) · [grimselstack.com](https://grimselstack.com)
- **上游技术致谢**：基于官方 [Dogwood](https://github.com/dogwood-policy/dogwood) 时序策略语言（`=1.2.0`）、[Cedar](https://github.com/cedar-policy/cedar)（`cedar-policy` 与 `cedar-policy-symcc`）以及 [cvc5](https://cvc5.github.io/) 构建。
- **许可证**：采用 [Apache-2.0](LICENSE) 开源许可。
