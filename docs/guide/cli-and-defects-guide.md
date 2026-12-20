# Grimsel Analyzer 使用与缺陷排查指南

本指南面向策略作者与平台运维人员，介绍 `grimsel-analyzer` 命令行工具、`perimeter.json` 四维周界配置、6 类常见时序策略缺陷的修复方法，以及 `grimsel-analyzer-service` HTTP 服务接口。

## 1. CLI 子命令与常用参数

### 1.1 子命令概览

| 子命令 | 必选参数 | 用途 |
| :--- | :--- | :--- |
| `analyze` | `--policy <DW>`（或 `--bundle <JSON>`） | 计算三层有效访问摘要（`Sigma_zero` / `Sigma_may` / `Sigma_cond`），可选 `--perimeter` 或 `--preset`（互斥）周界验证、`--registry` 离线注册表检查与 Cedar 红线导出 |
| `validate` | `--policy <DW>`（或 `--bundle <JSON>`） | 执行严格策略校验、6 类 Dogwood 静态时序缺陷检测与策略-注册表一致性检查（支持 `--registry <TOML/JSON>` 与 `--perimeter <JSON>`；不支持 `--preset`，四维周界请改用 `perimeter` 或 `analyze`） |
| `perimeter` | `--policy <DW>`（或 `--bundle <JSON>`） | 直接执行四维数据周界形式化验证（`--preset <ID>` 与 `--perimeter <JSON>` 互斥，均省略时默认 `grimsel-standard`，支持 `--registry <TOML/JSON>`） |
| `check-no-new-access`（别名 `check-implies`） | `--existing <DW>`（别名 `--old`）、`--new <DW>` | 验证新版本策略未相对旧版本引入新增访问权限 |
| `check-equivalent` | `--left <DW>`（别名 `--new`）、`--right <DW>`（别名 `--old`） | 验证两套策略在所选裁决模式下授权等价 |
| `check-disjoint` | `--policy <DW>`、`--access <DW>` | 验证策略允许集与目标禁止访问规约在冷启动下互不相交 |

### 1.2 常用全局参数

| 参数 | 默认值 | 说明 |
| :--- | :--- | :--- |
| `--schema <PATH>` | 必选（使用 `--grimsel-schema` 或 `--bundle` 时可省略） | Cedar 动作 schema 文件（`.cedarschema`） |
| `--event-schema <PATH>` | Dogwood 默认事件 schema | Dogwood 事件 schema 文件（`.dwschema`） |
| `--grimsel-schema` | 关闭 | 使用内置的 Grimsel v2.1.0 扩展动作与事件 schema 快照（无需手动提供 `--schema` / `--event-schema`，并默认启用 `--engine partitioned`） |
| `--bundle <PATH>` | 无 | 读取 Grimsel `GET /v1/verification/bundle` 导出的 Security Model Bundle JSON，自动加载 `assembled_source`、schema、`registry`、`effective_roles`、`documents`、`document_spans` 并校验 `schema_version`（默认启用 `--engine partitioned`） |
| `--providers <PATH>` | 无 | 外部信息 Provider 声明 JSON 文件 |
| `--macros <PATH>` | 无 | 自定义 Dogwood 宏库文件（`.dw`） |
| `--config <PATH>` | 无 | JSON 配置文件（CLI 显式参数优先覆盖配置文件中的同名字段） |
| `--clock <nondecreasing\|arrival\|strict-ticks>` | `nondecreasing` | 时间戳单调性规则（`arrival` 允许乱序到达，`strict-ticks` 要求严格递增） |
| `--mirror <strict\|current\|unchecked>` | `strict` | 事件镜像与 `pin` 字段校验规则 |
| `--decision-mode <host-strict\|cedar-raw>` | `host-strict` | 裁决语义（`host-strict` 遇求值错误拒绝，`cedar-raw` 按原生 Cedar 跳过报错规则） |
| `--engine <global\|partitioned>` | Grimsel 模式下默认 `partitioned`，其余默认 `global` | 时序引擎执行形态（全局事件流或按分区键物理隔离；使用 `--grimsel-schema`、`--bundle` 或 Grimsel schema 时自动默认 `partitioned`） |
| `--domain <typed-image\|request\|submit>` | `typed-image` | 形式化验证输入域 |
| `--max-history <K>` | `8` | 复杂嵌套时序关系的有界历史深度上限 |
| `--timeout-ms <MS>` | `60000` | 单次 `cvc5` 求解超时时间（毫秒） |
| `--cvc5 <PATH>` | 自动查找 | 显式指定本地 `cvc5` 可执行文件路径（也可通过 `CVC5` 环境变量设置） |
| `--platform-contract` | 关闭 | 启用平台事件录入契约（请求-响应同键配对、单结果与唯一请求键） |
| `--format <text\|json>` | `text` | 输出人类可读文本或面向 CI 的结构化 JSON 报告 |

### 1.3 子命令常用选项与退出码

- **`analyze`**：`--summary-mode <zero|may|cond|all>`（默认 `all`）、`--perimeter <JSON>` 与 `--preset <ID>`（二选一互斥）、`--registry <PATH>`（离线加载本地 `registry.toml` 或 JSON 注册表）、`--max-dims <N>`、`--max-queries <N>`、`--export-ceiling <PATH>`（导出标准 Cedar `permit` 红线策略）、`--export-static-ceiling <PATH>`（丢弃时序条件导出静态过近似 Cedar 红线策略）、`--single-parent <TYPE>`（可重复，声明经 1-hop 无环核验的单亲实体层级）、`--focus-dim <KEY>`（可重复，仅分析指定维度白名单）、`--trace <PATH>`（导出分层抽象 BFS 追踪 JSON）、`--minimality-mode <domain|target-allow>`（默认 `domain`）、`--no-core-refine`（关闭 unsat-core 引导多轴细化）、`--no-may-projection`（关闭 `Sigma_cond -> Sigma_may` 零查询投影）、`--allow-single-parent-assumptions`（允许导出依赖单亲公理的红线策略）、`--allow-bounded-bmc`。
- **`validate`**：`--perimeter <JSON>`（提供 `registry` / `quota_rules` / `expected_isolation_keys` / `static_exemptions`）、`--registry <PATH>`（离线加载本地 `registry.toml` 或 JSON 注册表，校验角色、`res_tags`、原始污点标签与投影类别、`Box::Agent`/`Box::Resource` UID 以及禁用的 `enabled = false` 资源）。`validate` 显式拒绝 `--preset <ID>` 并引导改用 `perimeter --preset <ID>` 或 `analyze --preset <ID>`，防止在 CI 中产生四维周界假绿灯。
- **`perimeter`**：`--perimeter <JSON>` 与 `--preset <ID>`（二选一互斥；内置预设：`grimsel-standard`、`grimsel-secret-exfil-strict`、`grimsel-delegation-guard`，均省略时默认 `grimsel-standard`）、`--registry <PATH>`（离线 `registry.toml` 或 JSON）、`--allow-bounded-bmc`。
- **`check-no-new-access` / `check-equivalent`**：支持 `--update-mode <cold|live>`（默认 `cold`）与 `--switch-at <N>`（`live` 模式下指定热更新切换步数），以及 `--allow-bounded-bmc`。`check-disjoint` 仅按冷启动语义运行，不提供 `--update-mode` / `--switch-at` 参数。
- **CI 退出码**：
  - `0`：通过或已证明（无阻断级缺陷、无周界越界、无新增访问、等价或互斥成立）。
  - `1`：发现阻断级缺陷（`high` / `medium`）、周界越界、策略校验失败、反例或保守未决结果（仅含 `info` 级别提示时返回 `0`）。
  - `2`：参数错误、文件读取错误、配置/语法解析失败或 `cvc5` 不可用/超时异常。

## 2. 访问摘要与证明范围

`analyze` 按三个层次展示策略的有效访问范围：

- **`Sigma_zero`**：冷启动零历史下即可直接放行的访问区域。
- **`Sigma_may`**：在任意可达历史下可能被放行的最大静态暴露面。
- **`Sigma_cond`**：同时列出静态条件与所需时序前置条件（如"15 分钟内存在审批事件"）的条件暴露面。

当 `--max-queries` 查询预算耗尽时，尚未细分的区域会以安全过近似形式保留（在 JSON 报告中标记 `truncated: true` 与 `budget-capped-over-approx`），确保不漏报任何潜在放行路径。每条验证结论均附带证明范围说明，明确是否属于无界证明或受 `--max-history` 限制的有界验证。

## 3. 四维周界配置（`perimeter.json`）

`perimeter`、`analyze --perimeter` 与 `validate --perimeter` 共用 JSON 周界配置文件（顶层配置以及 `identity` / `resource` / `network` / `flow` / `quota_rules` / `static_exemptions` 启用严格 `deny_unknown_fields` 校验，未知字段会报配置错误；`registry` 段落允许直接兼容完整的 Grimsel `registry.toml` 与 `VerificationBundle.registry` 载荷，自动忽略运行时专用元数据字段并跳过 `enabled = false` 的已禁用资源）。各顶层字段含义如下：

| 顶层字段 | 主要配置项 | 作用 |
| :--- | :--- | :--- |
| `identity` | `trusted_orgs`、`trusted_org_attr`、`delegation_actions`、`require_delegation_in_scope_attr`、`max_delegation_hops_attr`、`max_delegation_hops`、`max_risk_attr`、`max_risk_score`、`max_risk_requires_attr`、`guarded_actions` | 约束可信组织、委托范围交集、委托链跳数与风险分上限（支持仅在存在前置属性如 `dbox.delegation` 时触发风险检查） |
| `resource` | `trusted_owners`、`readonly_public_exemptions`、`sensitive_path_actions`、`sensitive_path_attr`、`sensitive_path_patterns`、`forbidden_res_conf_attr`、`forbidden_res_conf_tags` | 约束资源归属、只读公开豁免、宿主及工作区内敏感凭据路径拦截（如 `*/.ssh/*`、`*/.aws/*`）与机密标签保护 |
| `network` | `expected_vpcs`、`expected_cidrs`、`source_ip_attr`、`vpc_attr`、`trusted_providers`、`block_all_providers`、`egress_actions`、`egress_host_attr`、`allowed_egress_hosts`、`egress_payload_conf_attr`、`egress_payload_integ_attr`、`egress_res_tags_attr`、`cleared_targets`、`enforce_cleared_targets`、`require_positive_conf_bound`、`require_target_tag_for_conf`、`require_clean_integ_for_conf`、`forbidden_conf_tags_*` | 约束源网络边界、外部 Provider 白名单/全封禁及出站主机与正向集合子集机密流控 |
| `flow` | `untrusted_sources`、`sensitive_sinks`、`trusted_approvals`、`critical_params`、`approval_lifetime_secs`、`sink_integ_clearance_*`、`transition_guard`、`required_context_attrs`、`forbidden_sink_conf_*`、`forbidden_sink_integ_*` | 约束不可信外部输入到高敏汇动作间的审批/清洗链路、正向完整性清关、降密/背书溯源权限（含 `from_conf_classes` / `to_conf` / `from_integ` / `removed_integ` / `from_integ_classes` / `removed_integ_classes` 正向边界）与上下文完备性 |
| `registry` | `declared_roles`、`declared_res_tags`、`declared_conf_classes`、`declared_integ_classes`、`declared_agents`、`declared_resources`、`roles`、`agents`、`resources`（含 `enabled`）、`effective_roles` | 可选 World Registry 快照（也可通过 CLI `--registry <registry.toml>` 直接离线加载），验证策略引用的角色、`res_tags`、12 个原始污点字段与投影机密/完整性类别、`Box::Agent` / `Box::Resource` UID 及 `PolicyBindings` 均在已启用注册表中声明 |
| `expected_isolation_keys` | 字符串路径二维数组，如 `[["callerPrincipal"], ["sessionId"]]` | 声明业务期望的隔离分区键，用于检测跨分区状态泄漏 |
| `quota_rules` | `{ request_action, completion_action, intended_limit, window_secs, weight_field? }` | 声明预期并发配额上限与时间窗口，用于检测完成事件限流竞态 |
| `static_exemptions` | `{ guarded_policy_id, exempt_policy_ids }` | 显式登记获准静态旁路的窄范围应急规则，避免合法应急通道被误报阻断 |

典型配置示例（取自 `fixtures/07_agentic_data_perimeter_trifecta/perimeter.json`）：

```json
{
  "identity": { "trusted_orgs": [], "trusted_org_attr": null, "delegation_actions": [] },
  "resource": { "trusted_owners": [], "readonly_public_exemptions": [] },
  "network": {
    "expected_vpcs": [],
    "expected_cidrs": [],
    "trusted_providers": ["Taint::Score"]
  },
  "flow": {
    "untrusted_sources": ["App::Action::\"ExternalRead\""],
    "sensitive_sinks": ["App::Action::\"Exfil\""],
    "trusted_approvals": ["App::Action::\"Cleanse\""],
    "critical_params": { "App::Action::\"Exfil\"": ["payload"] },
    "approval_lifetime_secs": 600
  },
  "expected_isolation_keys": [["callerPrincipal"]],
  "quota_rules": [],
  "static_exemptions": []
}
```

## 4. 6 类静态策略缺陷与修复建议

`validate` 会自动检测以下 6 类 Dogwood 时序策略缺陷；此外，非正时间窗口（如 `0s`、`-5m`）或 schema 校验错误会以 `ValidationError`（`high`）报告并返回退出码 `1`。

| 缺陷类型 | 常见级别 | 触发原因 | 修复方式 |
| :--- | :--- | :--- | :--- |
| `UnsatisfiableTemporalGuard` | `high` | 时序守卫在所有可达历史中恒假（例如 `within 5m Approve && !(within 1h Approve)`，短窗被长窗包含） | 删除矛盾合取项，或让不同时间窗口作用于不同的事件类型或过滤条件 |
| `RedundantTemporalGuard` | `high` | 时序守卫在所有可达请求上恒真（Dogwood 采用先观察后裁决，当前请求入库后再求值，用空谓词 `Transfer::request{}` 守卫 `Transfer` 自身会恒匹配） | 将守卫目标改为真正的前置事件（如 `Approve::request{}`）；删除整条规则前运行 `check-equivalent` 确认策略语义不变 |
| `CrossPartitionStateBleed` | `high` | 事件 schema 缺少与 `expected_isolation_keys` 对齐的对称 `pin` 字段（例如仅 pin 了 `callerPrincipal` 而未 pin `sessionId`），导致同一主体不同会话间的审批互相串扰 | 在 `.dwschema` 的 `request`/`response` 事件中为隔离键补齐对称 `pin`（并在 Cedar schema 的 `context` 中声明对应字段） |
| `UnconditionalPermitBypassingTemporalGuard` | `high` / `medium` | 无时序条件的 `permit` 规则完全遮蔽或局部绕过了带时序护栏的规则（如管理员无条件放行高敏外发） | 为该 `permit` 补齐同等时序护栏；若确为专用应急通道，请收窄主体范围并在 `perimeter.json` 的 `static_exemptions` 中显式登记（登记后降级为 `info`） |
| `ShadowedForbid` | `medium` | 某条 `forbid` 规则被更宽的同作用域 `forbid` 完全覆盖（例如已有 `amount >= 1000` 时再写 `amount >= 2000`），移除后策略语义完全等价 | 删除冗余的窄 `forbid` 或改写为可区分语义的规则，并用 `check-equivalent` 复核 |
| `ResponseBasedRateLimitRace` | `high` | 限流规则仅统计 `response` 完成事件，在途并发 `request` 在响应写入前读到旧计数，从而同时越过 `quota_rules` 声明的并发上限 | 改为统计 `request` 事件（注意先观察后裁决会使当前请求计入总数，上限 `N` 应写作 `< N + 1`），或联合统计请求与完成事件 |

## 5. HTTP 分析服务（`grimsel-analyzer-service`）

`grimsel-analyzer-service` 提供异步作业队列、受控 `cvc5` 并发池、结果短时缓存与持久化问题跟踪，适合与 Grimsel Web Console 或自动化流水线集成。

### 5.1 启动与接入 Grimsel

```bash
export GRIMSEL_ADMIN_KEY="<your-grimsel-admin-key>"
export GRIMSEL_ANALYZER_API_TOKEN="<your-analyzer-api-token>"
./target/release/grimsel-analyzer-service \
  --listen 127.0.0.1:8081 \
  --grimsel-url http://127.0.0.1:8080 \
  --db-path ./grimsel-analyzer-service.redb \
  --cors-allow-origins "http://localhost:5173"
```

常用启动参数：`--listen`（默认 `127.0.0.1:8081`）、`--grimsel-url` 与 `--grimsel-key`（推荐通过环境变量 `GRIMSEL_ADMIN_KEY` 设置，兼容旧参数 `--grimsel-token` / `DBOX_ADMIN_TOKEN`，用于从 `GET /v1/verification/bundle` 原子拉取生效模型包并校验 `model_hash`）、`--engine <partitioned|global>`（配置 `--grimsel-url` 或使用 Grimsel schema/bundle 时默认 `partitioned`，亦可在作业 `options.engine_mode` 中单次覆盖）、`--db-path`（默认 `./grimsel-analyzer-service.redb`）、`--max-concurrency`、`--max-queued-jobs`（默认 `32`，满载返回 `429`）、`--default-timeout-ms`（默认 `60000`）、`--api-token`（推荐通过环境变量 `GRIMSEL_ANALYZER_API_TOKEN` 设置，兼容已弃用的 `ANALYZER_API_TOKEN`；开启后除健康检查外均需携带 `Authorization: Bearer <token>`）、`--cors-allow-origins`、`--cvc5`。

### 5.2 核心 HTTP/SSE 接口

| 方法与路径 | 说明 |
| :--- | :--- |
| `GET /v1/analyzer/health` | 返回服务健康状态、`cvc5` 可用性与并发配置（无需鉴权） |
| `GET /v1/analyzer/presets` | 列出内置 3 套 Grimsel 四维周界预设 |
| `POST /v1/analyzer/jobs` | 提交异步分析作业（返回 `202 Accepted` 与 `job_id`），`kind` 支持 `validate`、`analyze`、`perimeter`、`check_no_new_access`、`check_equivalent`、`check_disjoint`、`health_checks`；`analyze` 同时支持 `export_ceiling`（返回 `ceiling_cedar`）与 `export_static_ceiling`（返回 `static_ceiling_cedar`） |
| `GET /v1/analyzer/jobs/{job_id}` | 查询作业状态、进度、告警与最终报告（`queued` / `running` / `succeeded` / `failed` / `cancelled`） |
| `DELETE /v1/analyzer/jobs/{job_id}` | 取消排队或运行中的作业并回收求解进程 |
| `GET /v1/analyzer/jobs/{job_id}/stream` | 通过 SSE 订阅实时阶段进度与完成事件 |
| `POST /v1/analyzer/explain` | 同步将传入的 `policy` 解释为结构化自然语言规则说明（必填 `policy`；省略的 `schema` / `event_schema` 优先从 `--grimsel-url` 拉取并回退至内置快照） |
| `GET /v1/analyzer/findings` | 查询持久化缺陷与周界违例记录（支持按 `status`、`severity` 与 `kind` 筛选） |
| `PATCH /v1/analyzer/findings/{finding_hash}` | 更新问题生命周期状态（`active` / `archived` / `suppressed`）并记录说明 |

### 5.3 内置 Grimsel 预设与调用示例

服务内置 3 套可直接引用的预设：`grimsel-standard`（通用四维基线）、`grimsel-secret-exfil-strict`（防凭据外泄严格基线）与 `grimsel-delegation-guard`（多跳委托防护基线）。提交作业示例：

```bash
# 使用内置预设验证 Grimsel 当前生效策略
curl -s -X POST http://127.0.0.1:8081/v1/analyzer/jobs \
  -H 'Content-Type: application/json' \
  -H "Authorization: Bearer $GRIMSEL_ANALYZER_API_TOKEN" \
  -d '{
    "kind": "perimeter",
    "perimeter_preset": "grimsel-standard",
    "options": { "timeout_ms": 30000 }
  }'

# 查询作业状态
curl -s http://127.0.0.1:8081/v1/analyzer/jobs/<job_id> \
  -H "Authorization: Bearer $GRIMSEL_ANALYZER_API_TOKEN"
```
