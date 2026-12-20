# 示例策略集使用说明（`fixtures/`）

本目录包含 10 大类、共 17 组真实可运行的 Dogwood 示例策略，覆盖冷启动分析、窗口单调性、大阈值限流、乱序时钟、双裁决模式对比、跨会话隔离、数据周界、并发限流竞态、高级时序算子以及常见静态缺陷。每组目录均包含 `.dw` 策略、`.cedarschema` 动作 schema 与 `.dwschema` 事件 schema，部分场景还提供 `providers.json`、`perimeter.json` 及示例事件迹 `sample_trace.log`。

## 示例一览

| 组别 | 路径 | 演示场景 | 推荐尝试命令 |
| :--- | :--- | :--- | :--- |
| 01 | `01_zero_history_cold_start/` | 冷启动静态权限与时序权限分离 | `analyze` / `check-equivalent` |
| 02 | `02_window_monotonicity_spurious/` | 短窗被长窗包含引起的矛盾条件消除 | `validate` / `analyze` |
| 03 | `03_high_threshold_multiplicity/` | 大阈值计数限流边界（500 次） | `analyze` / `validate` |
| 04 | `04_arrival_clock_divergence/` | 乱序到达事件在 `nondecreasing` 与 `arrival` 时钟下的差异 | `analyze --clock arrival` |
| 05 | `05_host_strict_overflow_escalation/` | 溢出修复在 `host-strict` 与 `cedar-raw` 两种裁决模式下的权限差异 | `check-no-new-access` / `check-disjoint` |
| 06 | `06_cross_partition_state_bleed/` | 缺失 `sessionId` 分区 `pin` 导致的跨会话状态泄漏（含修复版 `events_fixed.dwschema`） | `validate --perimeter` |
| 07 | `07_agentic_data_perimeter_trifecta/` | 外部不可信输入、高敏外发、Provider 集成与管理员旁路周界检查 | `analyze --perimeter --providers` / `validate` |
| 08 | `08_quota_race_and_invalid_window/race/` | 仅统计 `response` 事件引发的并发配额竞态 | `validate --perimeter` |
| 08 | `08_quota_race_and_invalid_window/invalid_negative_window/` | 包含 `0s` 与 `-5m` 非正时间窗口的负向示例 | `validate` |
| 09a | `09_full_operator_matrix/09a_sum_quota_guard/` | `sum` 累计金额配额守卫 | `analyze` / `validate` |
| 09b | `09_full_operator_matrix/09b_since_and_value_binder/` | `since` 撤销阻断与变量绑定 | `analyze` |
| 09c | `09_full_operator_matrix/09c_over_budget_50k_count/` | 超大计数阈值（25,000）的符号存在性判断 | `analyze` |
| 09d | `09_full_operator_matrix/09d_provider_congruence_vs_rhai/` | 外部 Rhai Provider 可达与不可达对照（`policies_sat.dw` / `policies_rhai_blocked.dw`） | `analyze --providers` |
| 10a | `10_defects_and_sa/10a_unsat_and_redundant_guards/` | 不可满足时序守卫与自匹配冗余守卫 | `validate` |
| 10b | `10_defects_and_sa/10b_shadowed_forbid/` | 被更宽 `forbid` 遮蔽的冗余拒绝规则 | `validate` |
| 10c | `10_defects_and_sa/10c_declared_exemption_clean/` | 在 `perimeter.json` 中显式登记应急静态豁免后保持合规 | `validate --perimeter` |
| 10d | `10_defects_and_sa/10d_multi_tier_access_summary/` | 三层访问摘要对比与小查询预算过近似保护（`--max-queries 3`） | `analyze --max-queries 3` |

## 使用 `grimsel-analyzer` 运行示例

以下示例均在仓库根目录运行（先执行 `cargo build --release`）：

```bash
# 1. 检测跨会话状态泄漏（缺陷版 schema 退出码 1；改用 events_fixed.dwschema 后退出码 0）
./target/release/grimsel-analyzer \
  --schema fixtures/06_cross_partition_state_bleed/actions.cedarschema \
  --event-schema fixtures/06_cross_partition_state_bleed/events.dwschema \
  validate \
  --policy fixtures/06_cross_partition_state_bleed/policies.dw \
  --perimeter fixtures/06_cross_partition_state_bleed/perimeter.json

# 2. 检查数据周界与外部 Provider（退出码 1：检出 flow 维越界）
./target/release/grimsel-analyzer \
  --schema fixtures/07_agentic_data_perimeter_trifecta/actions.cedarschema \
  --event-schema fixtures/07_agentic_data_perimeter_trifecta/events.dwschema \
  --providers fixtures/07_agentic_data_perimeter_trifecta/providers.json \
  analyze --summary-mode zero \
  --policy fixtures/07_agentic_data_perimeter_trifecta/policies.dw \
  --perimeter fixtures/07_agentic_data_perimeter_trifecta/perimeter.json

# 3. 对比 host-strict（默认，退出码 1）与 cedar-raw（退出码 0）裁决模式差异
./target/release/grimsel-analyzer \
  --schema fixtures/05_host_strict_overflow_escalation/actions.cedarschema \
  --event-schema fixtures/05_host_strict_overflow_escalation/events.dwschema \
  --decision-mode cedar-raw \
  check-no-new-access \
  --existing fixtures/05_host_strict_overflow_escalation/old_policies.dw \
  --new fixtures/05_host_strict_overflow_escalation/new_policies.dw

# 4. 体验查询预算上限时的安全过近似保护（退出码 0，输出预算告警）
./target/release/grimsel-analyzer \
  --schema fixtures/10_defects_and_sa/10d_multi_tier_access_summary/actions.cedarschema \
  --event-schema fixtures/10_defects_and_sa/10d_multi_tier_access_summary/events.dwschema \
  analyze --summary-mode cond --max-queries 3 \
  --policy fixtures/10_defects_and_sa/10d_multi_tier_access_summary/policies.dw
```

## 与官方 `dogwood` CLI 对照运行

所有正向示例均兼容官方 [Dogwood](https://github.com/dogwood-policy/dogwood) CLI 的 `validate` 与 `replay` 命令。进入任意示例目录后可执行：

```bash
# 校验策略与 schema
dogwood validate policies.dw \
  --policy-schema actions.cedarschema \
  --event-schema events.dwschema

# 按示例事件迹回放授权裁决（07 与 09d 组请追加 --providers providers.json）
dogwood replay policies.dw \
  --policy-schema actions.cedarschema \
  --event-schema events.dwschema \
  --trace sample_trace.log
```

对于负向示例 `08_quota_race_and_invalid_window/invalid_negative_window/`，官方 `dogwood validate` 会拒绝非正窗口并返回退出码 `2`；`grimsel-analyzer validate` 会将该错误归类为 `ValidationError` 缺陷报告，并返回退出码 `1`。
