# Grimsel Analyzer

[![Rust: 1.90+](https://img.shields.io/badge/Rust-1.90%2B-orange.svg)](Cargo.toml)
[![Dogwood: 1.2.0](https://img.shields.io/badge/Dogwood-1.2.0-2ea44f.svg)](https://github.com/dogwood-policy/dogwood)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

[English](README.md) | 简体中文

**Grimsel Analyzer** 是面向 [Dogwood](https://github.com/dogwood-policy/dogwood) 时序访问控制策略与 [Grimsel](https://github.com/liusmycroft/grimsel) 授权配置的部署前静态分析与形式化验证工具。

项目提供两个可执行程序：

- **`grimsel-analyzer`** — 命令行分析工具，用于计算有效访问暴露面、排查策略缺陷、验证数据周界以及在 CI 中把关策略变更。
- **`grimsel-analyzer-service`** — 异步 HTTP/SSE 分析服务，提供受控并发求解、持久化问题跟踪以及内置 Grimsel 周界预设。

## 工作原理

Grimsel Analyzer 将 Dogwood 时序策略（`.dw`）、Cedar 动作 schema（`.cedarschema`）与事件 schema（`.dwschema`）编译为符号约束，交由 [cvc5](https://cvc5.github.io/) SMT 求解器验证。

- **分层验证**：结合零历史快速分析、保守过近似、常见时序模式（限流配额、滑动窗口、独立主体去重）的精确可判定求解，以及面向复杂嵌套时序关系的有界历史分析（`--max-history`），并在结果中明确标注证明适用范围。
- **三层访问摘要**：分别给出冷启动即放行的静态暴露面（`Sigma_zero`）、全历史可达的最大静态暴露面（`Sigma_may`）以及附带时序解锁条件的暴露面（`Sigma_cond`），支持导出 Cedar 红线策略。
- **周界验证与缺陷检查**：支持身份、资源、网络、信息流四维数据周界验证，自动检测 6 类常见时序策略缺陷，并可对策略版本执行无新增权限、授权等价与允许集互斥检验。
- **原生反例回放**：所有候选违例在报告前都会经由官方 Dogwood 引擎（`=1.2.0`）回放验证，确保给出真实可复现的反例。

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

所有子命令均可通过 `--schema <actions.cedarschema>`（可选 `--event-schema <events.dwschema>`）、`--grimsel-schema`（使用内置 Grimsel v2.1.0 schema 快照）或 `--bundle <bundle.json>`（直接读取 Grimsel `GET /v1/verification/bundle` 导出的模型包）提供 schema。启用 `--grimsel-schema`、`--bundle` 或传入 Grimsel 动作 schema 时，`--engine` 会自动默认切换为 `partitioned` 以对齐 Grimsel 运行时分区语义。四维数据周界验证请使用 `perimeter --preset <ID>` 或 `analyze --preset <ID>`（`grimsel-standard` / `grimsel-secret-exfil-strict` / `grimsel-delegation-guard`）；`validate` 专注静态缺陷与策略-注册表一致性检查，会显式拒绝 `--preset` 以防误判通过，且 `validate` / `perimeter` / `analyze` 均支持通过 `--registry <registry.toml>` 进行离线注册表一致性校验。以下命令可在仓库根目录直接运行：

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

# 3. 结合周界与显式豁免配置执行校验（退出码 0）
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

添加 `--format json` 可输出适合 CI 集成的结构化 JSON 报告。退出码含义：`0` 表示通过或已证，`1` 表示检出缺陷、越界、反例或保守未决，`2` 表示输入或求解器错误。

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

配置 `--grimsel-url` 后，`--engine` 默认启用 `partitioned`（可通过 `--engine <partitioned|global>` 或单次作业的 `options.engine_mode` 覆盖）；提交 `/v1/analyzer/jobs` 作业时若省略 `policy`、`schema`、`event_schema` 或 `registry`，服务会自动从 Grimsel `GET /v1/verification/bundle` 原子拉取 `Security Model Bundle`（校验 `model_hash`、`schema_version`、`documents`、`document_spans` 与注册表元数据，不可用时给出告警并回退至旧接口或内置 Grimsel schema 快照）。`POST /v1/analyzer/explain` 要求提供 `policy`，省略的 `schema` / `event_schema` 也会优先从 `--grimsel-url` 拉取并回退至内置快照。服务内置 3 套白盒集合子集四维周界预设：

- `grimsel-standard` — 通用四维基线，覆盖委托范围与深度、宿主及工作区内凭据路径拦截（含 `*/.ssh/*` 与 `*/.aws/*`）、正向 `containsAll` 出站清关、破坏性操作完整性保护、降密/背书溯源权限（含 `from_integ_classes` / `removed_integ_classes`）与上下文完备性。
- `grimsel-secret-exfil-strict` — 严格零机密外泄基线，禁止携带机密类别出站并强制显式降密清洗。
- `grimsel-delegation-guard` — 多跳委托防护基线，约束高危动作的委托范围、跳数、风险传播与白盒汇点清关。

查询可用预设并提交周界分析作业：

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

- [CLI、周界配置与缺陷排查指南](docs/guide/cli-and-defects-guide.md) — 完整子命令参数、`perimeter.json` 格式、6 类缺陷修复方法与 HTTP 接口说明。
- [示例策略集使用说明](fixtures/README.md) — 内置示例策略列表与官方 `dogwood` CLI 对照用法。
- [性能基准说明](docs/benchmarks/benchmarks.md) — 核心性能结论与复现命令。

## 生态项目、上游致谢与许可证

- **Grimsel 生态**：[Grimsel](https://github.com/liusmycroft/grimsel) · [Grimsel Analyzer](https://github.com/liusmycroft/grimsel-analyzer) · [Grimsel Box](https://github.com/liusmycroft/grimsel-box) · [grimsel.dev](https://grimsel.dev)
- **上游技术致谢**：基于官方 [Dogwood](https://github.com/dogwood-policy/dogwood) 时序策略语言（`=1.2.0`）、[Cedar](https://github.com/cedar-policy/cedar)（`cedar-policy` 与 `cedar-policy-symcc`）以及 [cvc5](https://cvc5.github.io/) 构建。
- **许可证**：采用 [Apache-2.0](LICENSE) 开源许可。
