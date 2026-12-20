# 全分级基准、多规则扩展与九维消融实测报告

数据来源：`docs/benchmarks/benchmarks.json`（由 `benchmarks.rs` `Instant` 真实测量自动生成）。

## 1. 运行环境与采样配置

| 项目 | 实测值 |
| --- | --- |
| OS | `linux` |
| 架构 | `x86_64` |
| 内核 | `Linux 6.8.0-64-generic` |
| CPU 逻辑核数 | `16` |
| Git Commit | `d4c749b05b6af49418176c84237525999da3f2ba` |
| Git Dirty | `false` |
| rustc | `rustc 1.98.0 (88d9e12ae 2026-08-18)` |
| cargo | `cargo 1.98.0 (797e8a9bc 2026-08-05)` |
| cvc5 | `cvc5 1.4.2 [git 282d5e0 on branch HEAD]` |
| 构建配置 | `release` |
| 热身次数 | `1` |
| 最少测量样本数 | `5` |
| 快速用例样本数 | `10` |
| 库默认单次求解超时 (ms) | `60000` |
| 评测 API 实验预算超时 (ms) | `12000` |
| 评测 CLI 单次求解超时 (ms) | `60000` |
| API 单次求解超时 (ms) | `12000` |
| CLI 默认单次求解超时 (ms) | `60000` |
| UTC 采样时间 | `2026-12-18T10:13:52Z` |
| CPU 型号 | `12th Gen Intel(R) Core(TM) i5-12600KF` |
| 总内存 | `31906 MiB` |

## 2. B1：黄金夹具 `01`..`10`（19 行策略）

| 夹具 | 策略 | 片段 | analyze 中位/IQR (ms) | 立方体 (z/m/c) | Q | 截断 | 全域无界 | M2 | validate 中位 (ms) | 缺陷数 |
| --- | --- | --- | ---: | --- | ---: | --- | --- | --- | ---: | ---: |
| `01_zero_history_cold_start` | `policies.dw` | `FlatMultiplicity` | 50.516 / 4.479 | 1/2/2 | 8 | false | true | true | 33.601 | 0 |
| `02_window_monotonicity_spurious` | `policies.dw` | `FlatMultiplicity` | 13.194 / 1.553 | 0/0/0 | 4 | false | true | true | 25.488 | 1 |
| `03_high_threshold_multiplicity` | `policies.dw` | `FlatMultiplicity` | 41.717 / 4.619 | 1/1/1 | 4 | false | true | true | 94.411 | 1 |
| `04_arrival_clock_divergence` | `policies.dw` | `SmallTraceMem0` | 28.198 / 5.256 | 0/1/1 | 4 | false | true | true | 26.194 | 0 |
| `05_host_strict_overflow_escalation` | `old_policies.dw` | `None` | 16.492 / 1.344 | 1/1/1 | 2 | false | true | true | 0.972 | 0 |
| `05_host_strict_overflow_escalation` | `new_policies.dw` | `None` | 11.403 / 2.622 | 1/1/1 | 1 | false | true | true | 0.879 | 0 |
| `06_cross_partition_state_bleed` | `policies.dw` | `FlatMultiplicity` | 31.076 / 3.158 | 0/1/1 | 6 | false | true | true | 94.758 | 1 |
| `07_agentic_data_perimeter_trifecta` | `policies.dw` | `FlatMultiplicity` | 115.557 / 6.588 | 3/3/4 | 15 | false | true | true | 131.847 | 1 |
| `08_quota_race_and_invalid_window/race` | `policies.dw` | `FlatMultiplicity` | 37.316 / 3.269 | 1/1/1 | 4 | false | true | true | 45.851 | 1 |
| `08_quota_race_and_invalid_window/invalid_negative_window` | `policies.dw` | `—` | 4.455 / 0.049 | compile-rejected | — | — | — | — | 1.072 | — |
| `09_full_operator_matrix/09a_sum_quota_guard` | `policies.dw` | `FlatMultiplicity` | 84.620 / 4.265 | 1/1/1 | 4 | false | true | true | 155.590 | 1 |
| `09_full_operator_matrix/09b_since_and_value_binder` | `policies.dw` | `None` | 8525.211 / 15.402 | 0/1/1 | 10 | false | true | true | 16350.065 | 0 |
| `09_full_operator_matrix/09c_over_budget_50k_count` | `policies.dw` | `FlatMultiplicity` | 72.887 / 3.211 | 0/1/1 | 8 | false | false | false | 72.872 | 1 |
| `09_full_operator_matrix/09d_provider_congruence_vs_rhai` | `policies_sat.dw` | `None` | 16.536 / 0.666 | 1/1/1 | 3 | false | true | true | 1.045 | 0 |
| `09_full_operator_matrix/09d_provider_congruence_vs_rhai` | `policies_rhai_blocked.dw` | `None` | 11.843 / 1.464 | 1/1/1 | 1 | false | false | false | 1.015 | 0 |
| `10_defects_and_sa/10a_unsat_and_redundant_guards` | `policies.dw` | `FlatMultiplicity` | 60.376 / 2.583 | 2/2/2 | 10 | false | true | true | 75.201 | 2 |
| `10_defects_and_sa/10b_shadowed_forbid` | `policies.dw` | `None` | 15.840 / 1.899 | 1/1/1 | 4 | false | true | true | 9.994 | 1 |
| `10_defects_and_sa/10c_declared_exemption_clean` | `policies.dw` | `FlatMultiplicity` | 51.723 / 2.117 | 1/1/2 | 9 | false | true | true | 56.531 | 1 |
| `10_defects_and_sa/10d_multi_tier_access_summary` | `policies.dw` | `FlatMultiplicity` | 137.657 / 4.577 | 2/4/4 | 26 | false | true | true | 77.722 | 0 |

## 3. B1b：扩展基准包 `11`..`18`

| 基准包 | 分类片段 / 说明 | 关键指标（中位 ms） |
| --- | --- | --- |
| `11_bapa_quorum_four_eyes` | `BapaDistinct` | sat=Counterexample (369.517 ms), unsat=Proved (8.660 ms) |
| `12_clock_monitor_session_mfa` | `PropositionalClockMonitor` | sat_8h=Counterexample (10.725 ms), unsat_8h=Proved (11.397 ms) |
| `13_clock_monitor_klru_cooldown` | `PropositionalClockMonitor` | Counterexample (12.609 ms) |
| `14_convex_box_multi_sum_budget` | `FlatMultiplicity` | J=88, Counterexample (40.756 ms) |
| `15_pure_rhai_risk_scorer` | `—` | unsat=Proved (1047.966 ms), sat=Unknown (12013.406 ms, timeouts=5) |
| `16_live_update_threshold_tightening` | `live-update(switch_at=3)` | tighten passed=false (121.797 ms), loosen passed=false (215.348 ms), disjoint passed=false (18.090 ms) |
| `17_enterprise_data_perimeter_suite` | `—` | perim 138.782 ms (clean=false), defects 40022.370 ms (n=2), sa 57134.191 ms (may_q=21, ceil_cond=ok, ceil_may=ok), ceil_export 1.523 ms |
| `18_signed_ledger_net_exposure` | `None` | sat=Counterexample (13.869 ms), imp_k4 passed=true inconclusive=false (21.089 ms) |

## 4. B1c：Strict-tick density 专项基准

| 用例 | 时钟 | H (s) | K | 路由片段 | 结论 / 全域无界 | 中位/IQR (ms) |
| --- | --- | ---: | ---: | --- | --- | ---: |
| `strict_ticks_hit_h4_unsat` | `strict-ticks` | 4 | 8 | `HorizonDensityBounded` | Proved (Verified) / true | 31.620 / 3.019 |
| `strict_ticks_hit_h4_sat` | `strict-ticks` | 4 | 8 | `HorizonDensityBounded` | Counterexample (Not verified) / null | 5701.331 / 23.982 |
| `strict_ticks_hit_h6_unsat` | `strict-ticks` | 6 | 8 | `HorizonDensityBounded` | Proved (Verified) / true | 66.001 / 3.109 |
| `nondecreasing_super_density_h4_unsat` | `nondecreasing` | 4 | 8 | `None` | Proved (Inconclusive) / false | 207.597 / 6.137 |
| `strict_ticks_over_cap_h12_unsat` | `strict-ticks` | 12 | 8 | `None` | Proved (Inconclusive) / false | 208.821 / 4.175 |
| `density_burst_h2_need3_strict_ticks` | `strict-ticks` | 2 | 6 | `HorizonDensityBounded` | Proved (Verified) / true | 18.293 / 0.457 |
| `density_burst_h2_need3_nondecreasing` | `nondecreasing` | 2 | 6 | `None` | Counterexample (Not verified) / null | 8288.247 / 34.151 |

## 4b. B1d：退化与回退根因专项剖面（Row 09b + Pack 17）

### Row `09b_since_and_value_binder` 分层路由与 $K$ 敏感性

- 整策略分类：`{"tier3-bounded-k":8}`（`bound_certificate = BoundedFallback`）；`Transfer` `Sigma_cond` 实际路由：`"tier1-abstract-over"`（全域无界：`true`，M2：`true`，查询数：`3`）；`Transfer` `Sigma_may` 实际路由：`"tier1-abstract-over"`（查询数：`0`，零查询投影）。

| K | 整策略分类 | Transfer cond 路由 / 全域无界 | Transfer may Q | 立方体 (z/m/c) | 总查询 | 中位/IQR (ms) | 超时数 |
| ---: | --- | --- | ---: | --- | ---: | ---: | ---: |
| 4 | `{"tier3-bounded-k":4}` | `"tier1-abstract-over"` / true | 0 | 0/1/1 | 10 | 6555.608 / 39.159 | 0 |
| 8 | `{"tier3-bounded-k":8}` | `"tier1-abstract-over"` / true | 0 | 0/1/1 | 10 | 8501.088 / 5.292 | 0 |
| 16 | `{"tier3-bounded-k":16}` | `"tier1-abstract-over"` / true | 1 | 0/1/1 | 11 | 24871.540 / 3.843 | 5 |

### Pack 17 缺陷检查超时与结构化未决告警

- 单次求解超时预算：`12000 ms`（库默认 `60000 ms`）；整次墙钟中位/IQR：`40022.370 / 15.502 ms`（约 `3.335×` 单次查询预算）；超时样本：`5/5`；检出缺陷数：`2`；未决告警数：`2`。

| 检查项 | 策略 / 叶 | 目标环境 | 类别 | 证明作用域 tier / 无界 | 原因 |
| --- | --- | --- | --- | --- | --- |
| `UnsatisfiableTemporalGuard` | `policy_10` / `policy_10__temporal_0` | `(App::Agent, App::Action::"Export", App::Resource)` | `bounded_proof_only` | `tier3-bounded-k(8)` / false | bounded proof only (Tier3BoundedK(8), K=Some(8)), cannot globally prove unsatisfiability |
| `RedundantTemporalGuard` | `policy_10` / `policy_10__temporal_0` | `(App::Agent, App::Action::"Export", App::Resource)` | `solver_timeout` | `inconclusive-timeout` / false | cvc5 returned unknown (:reason-unknown = timeout, possible --tlimit-per timeout) |

## 5. Curve 6：大规模多规则复合策略扩展（16–128 规则）

| 规则数 | 模式 | 真实 SMT Asserts / Check-Sat / 字节 | 墙钟中位/IQR (ms) | 求解器累计 CPU (ms) | Analyzer / Solver 峰值 RSS (KiB) | 查询数 | 截断比例 | 未决比例 | 全域证明比例 |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 独立会话 | 2271 / 107 / 452134 | 677.277 / 13.106 | 598.481 | 45560 / 45560 | 434 | 0.25 | 0.25 | 0.75 |
| 16 | 共享+core | 14792 / 219 / 3118436 | 3566.563 / 97.648 | 3400.370 | 34300 / 58912 | 275 | 0.25 | 0.25 | 0.75 |
| 16 | 共享+core+投影 | 13736 / 191 / 2914904 | 3282.146 / 16.131 | 3129.567 | 34304 / 58852 | 243 | 0.25 | 0.25 | 0.75 |
| 32 | 独立会话 | 4702 / 247 / 945546 | 1633.118 / 10.644 | 1478.035 | 74300 / 74172 | 851 | 0.25 | 0.25 | 0.75 |
| 32 | 共享+core | 18635 / 386 / 3998070 | 5769.310 / 65.980 | 5443.378 | 36432 / 56968 | 491 | 0.25 | 0.25 | 0.75 |
| 32 | 共享+core+投影 | 15325 / 311 / 3346030 | 4888.554 / 11.541 | 4606.874 | 35848 / 56948 | 413 | 0.25 | 0.25 | 0.75 |
| 64 | 独立会话 | 9867 / 372 / 2030808 | 3023.663 / 17.995 | 2708.320 | 120212 / 120212 | 1037 | 0.5 | 0.5 | 0.5 |
| 64 | 共享+core | 31909 / 616 / 7208465 | 10274.644 / 55.724 | 9635.213 | 46224 / 61496 | 743 | 0.25 | 0.25 | 0.75 |
| 64 | 共享+core+投影 | 23715 / 445 / 5526269 | 7884.070 / 145.952 | 7393.509 | 46096 / 61412 | 581 | 0.25 | 0.25 | 0.75 |
| 128 | 独立会话 | 9081 / 285 / 2047942 | 3471.751 / 8.998 | 2998.293 | 234804 / 234676 | 1244 | 0.75 | 0.75 | 0.25 |
| 128 | 共享+core | 51135 / 877 / 12587535 | 17311.943 / 70.553 | 16131.527 | 58844 / 68696 | 1046 | 0.5 | 0.5 | 0.5 |
| 128 | 共享+core+投影 | 44767 / 747 / 11148201 | 15141.154 / 77.618 | 14108.309 | 58548 / 68676 | 911 | 0.5 | 0.5 | 0.5 |

## 5b. Curve 7：真实多动作结构多规则时序扩展（8–64 规则，默认 vs 扩展预算）

| 模板 | 规则数 | 预算档位 (dims/Q) | 含时序环境完成 / 总数 | 含时序全域无界 | 含时序 M2 | 未决率 | 立方体 (总/时序) | 总查询 | 墙钟中位/IQR (ms) | 超时数 | Analyzer / Solver 峰值 RSS (KiB) |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `banking_multi_action` | 8 | default (6/128) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 13 / 10 | 44 | 302.276 / 10.030 | 0 | 26136 / 36480 |
| `banking_multi_action` | 8 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 13 / 10 | 44 | 312.420 / 9.829 | 0 | 26648 / 36352 |
| `banking_multi_action` | 16 | default (6/128) | 9/10 (0.9) | 9/10 (0.9) | 9/10 (0.9) | 0.1 | 22 / 16 | 92 | 1507.619 / 12.416 | 0 | 29048 / 48148 |
| `banking_multi_action` | 16 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 22 / 16 | 84 | 1253.954 / 24.258 | 0 | 29176 / 46860 |
| `banking_multi_action` | 32 | default (6/128) | 8/10 (0.8) | 8/10 (0.8) | 8/10 (0.8) | 0.2 | 44 / 38 | 213 | 5936.078 / 8.875 | 0 | 34476 / 61012 |
| `banking_multi_action` | 32 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 44 / 38 | 179 | 3865.749 / 7.196 | 0 | 35092 / 55036 |
| `banking_multi_action` | 64 | default (6/128) | 8/10 (0.8) | 8/10 (0.8) | 8/10 (0.8) | 0.2 | 56 / 50 | 314 | 7492.566 / 20.274 | 0 | 38068 / 65904 |
| `banking_multi_action` | 64 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 60 / 54 | 281 | 5154.648 / 22.270 | 0 | 38804 / 64436 |
| `portfolio_multi_action` | 8 | default (6/128) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 13 / 10 | 44 | 319.917 / 6.006 | 0 | 26368 / 31488 |
| `portfolio_multi_action` | 8 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 13 / 10 | 44 | 312.731 / 6.096 | 0 | 26520 / 31616 |
| `portfolio_multi_action` | 16 | default (6/128) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 22 / 16 | 74 | 877.662 / 12.169 | 0 | 30500 / 50748 |
| `portfolio_multi_action` | 16 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 22 / 16 | 74 | 876.815 / 14.376 | 0 | 30196 / 50692 |
| `portfolio_multi_action` | 32 | default (6/128) | 9/10 (0.9) | 9/10 (0.9) | 9/10 (0.9) | 0.1 | 43 / 34 | 156 | 3069.040 / 3.862 | 0 | 37080 / 62636 |
| `portfolio_multi_action` | 32 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 43 / 34 | 146 | 2355.549 / 41.814 | 0 | 39724 / 58216 |
| `portfolio_multi_action` | 64 | default (6/128) | 8/10 (0.8) | 8/10 (0.8) | 8/10 (0.8) | 0.2 | 48 / 36 | 217 | 4273.787 / 46.856 | 0 | 41252 / 64072 |
| `portfolio_multi_action` | 64 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 48 / 36 | 189 | 3197.778 / 23.743 | 0 | 44120 / 59652 |
| `shipment_multi_action` | 8 | default (6/128) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 13 / 10 | 45 | 316.478 / 7.245 | 0 | 25628 / 32256 |
| `shipment_multi_action` | 8 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 13 / 10 | 45 | 311.574 / 5.399 | 0 | 25756 / 32256 |
| `shipment_multi_action` | 16 | default (6/128) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 22 / 16 | 83 | 1046.387 / 14.944 | 0 | 27768 / 46664 |
| `shipment_multi_action` | 16 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 22 / 16 | 83 | 1065.267 / 12.492 | 0 | 27636 / 46660 |
| `shipment_multi_action` | 32 | default (6/128) | 8/10 (0.8) | 8/10 (0.8) | 8/10 (0.8) | 0.2 | 40 / 34 | 179 | 3869.708 / 20.964 | 0 | 30432 / 53476 |
| `shipment_multi_action` | 32 | expanded (12/512) | 10/10 (1.0) | 10/10 (1.0) | 10/10 (1.0) | 0.0 | 40 / 34 | 167 | 2713.534 / 11.494 | 0 | 30816 / 51728 |
| `shipment_multi_action` | 64 | default (6/128) | 8/10 (0.8) | 8/10 (0.8) | 8/10 (0.8) | 0.2 | 44 / 38 | 225 | 5615.358 / 29.339 | 0 | 34184 / 55836 |
| `shipment_multi_action` | 64 | expanded (12/512) | 9/10 (0.9) | 9/10 (0.9) | 9/10 (0.9) | 0.1 | 44 / 38 | 250 | 5688.602 / 24.194 | 0 | 33776 / 55796 |

## 6. B3：A1–A9 九维消融摘要

### A4：`ConvexBox` vs `IntegerCone`

| 用例 | $J_{\mathrm{cone}}$ | Cone 中位 (ms) | $J_{\mathrm{box}}$ | Box 中位 (ms) | 槽位压缩比 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `09a_sum_quota_guard` | 536 | 36.290 | 16 | 36.081 | 33.5× |
| `14_convex_box_2cat` | 250 | 31.071 | 32 | 30.669 | 7.813× |
| `14_convex_box_6cat` | 468 | 41.433 | 88 | 41.840 | 5.318× |

### A5：`SmallTraceMem0` 完备界上限扫描（查询级 `ProofScope`）

| 用例 | cap | 查询级路由片段 | 实际 `tier_used` | 全域无界 | 结论 | 中位/IQR (ms) |
| --- | ---: | --- | --- | --- | --- | ---: |
| `mem0_approval_sat_arrival` | 0 | `None` | `null` | null | Counterexample (Not verified) | 29.717 / 1.145 |
| `mem0_approval_sat_arrival` | 2 | `SmallTraceMem0` | `null` | null | Counterexample (Not verified) | 9.128 / 1.199 |
| `mem0_approval_sat_arrival` | 12 | `SmallTraceMem0` | `null` | null | Counterexample (Not verified) | 9.224 / 1.394 |
| `mem0_approval_sat_arrival` | 64 | `SmallTraceMem0` | `null` | null | Counterexample (Not verified) | 8.407 / 2.128 |
| `mem0_approval_unsat_arrival` | 0 | `None` | `{"tier3-bounded-k":8}` | false | Proved (Inconclusive) | 24.191 / 1.561 |
| `mem0_approval_unsat_arrival` | 2 | `SmallTraceMem0` | `"tier2-exact-decidable"` | true | Proved (Verified) | 7.749 / 1.623 |
| `mem0_approval_unsat_arrival` | 12 | `SmallTraceMem0` | `"tier2-exact-decidable"` | true | Proved (Verified) | 7.490 / 1.820 |
| `mem0_approval_unsat_arrival` | 64 | `SmallTraceMem0` | `"tier2-exact-decidable"` | true | Proved (Verified) | 7.788 / 0.848 |
| `mem0_chain_k4_unsat_isolated` | 0 | `None` | `{"tier3-bounded-k":8}` | false | Proved (Inconclusive) | 20.884 / 1.328 |
| `mem0_chain_k4_unsat_isolated` | 2 | `None` | `{"tier3-bounded-k":8}` | false | Proved (Inconclusive) | 20.630 / 1.474 |
| `mem0_chain_k4_unsat_isolated` | 12 | `SmallTraceMem0` | `"tier2-exact-decidable"` | true | Proved (Verified) | 13.967 / 1.590 |
| `mem0_chain_k4_unsat_isolated` | 64 | `SmallTraceMem0` | `"tier2-exact-decidable"` | true | Proved (Verified) | 14.008 / 1.340 |
| `mem0_approval_unsat_monotone_full_stack` | 0 | `PropositionalClockMonitor` | `"tier2-exact-decidable"` | true | Proved (Verified) | 12.661 / 0.976 |
| `mem0_approval_unsat_monotone_full_stack` | 2 | `SmallTraceMem0` | `"tier2-exact-decidable"` | true | Proved (Verified) | 8.513 / 2.019 |
| `mem0_approval_unsat_monotone_full_stack` | 12 | `SmallTraceMem0` | `"tier2-exact-decidable"` | true | Proved (Verified) | 7.669 / 1.259 |
| `mem0_approval_unsat_monotone_full_stack` | 64 | `SmallTraceMem0` | `"tier2-exact-decidable"` | true | Proved (Verified) | 7.337 / 1.014 |

### A6：`ClockMonitor` 窗口尺度扫描

| W (s) | Accel ON (ms / status / zones) | Accel OFF (ms / status / zones) | E2E MFA UNSAT (ms / label) |
| ---: | --- | --- | --- |
| 10 | 0.020 / reachable / 6 | 0.067 / reachable / 13 | 11.459 / Proved |
| 100 | 0.037 / reachable / 6 | 0.570 / reachable / 103 | 11.397 / Proved |
| 1000 | 0.020 / reachable / 6 | 5.398 / reachable / 1003 | 11.527 / Proved |
| 10000 | 0.021 / reachable / 6 | 53.492 / reachable / 10003 | 11.022 / Proved |
| 86400 | 0.033 / reachable / 6 | 104.133 / resource-capped / 20000 | 10.927 / Proved |

### A7：零查询投影 $\Sigma_{\mathrm{cond}} \implies \Sigma_{\mathrm{may}}$

| 用例 | 投影 May 查询 | 直接 May 查询 | 投影/回退/纯静态复用 | 立方体集合等价 | All(含投影) ms | 直接 May ms |
| --- | ---: | ---: | --- | --- | ---: | ---: |
| `01_zero_history_cold_start` | 0 | 3 | 3 / 0 / 0 | true | 44.449 | 32.498 |
| `10d_multi_tier_access_summary` | 0 | 15 | 6 / 0 / 0 | true | 129.311 | 125.967 |
| `17_enterprise_data_perimeter_suite` | 21 | 31 | 2 / 2 / 0 | true | 57147.947 | 38165.424 |

### A9：`BapaDistinct` 去数阈值扫描

| N | BAPA SAT (ms / label) | BAPA UNSAT (ms / label / unbounded) | BAPA OFF UNSAT (ms / label / unbounded) |
| ---: | --- | --- | --- |
| 2 | 365.360 / Counterexample | 8.515 / Proved / true | 10.895 / Proved / true |
| 5 | 365.126 / Counterexample | 8.737 / Proved / true | 28.952 / Proved / true |
| 10 | 372.573 / Counterexample | 8.007 / Proved / true | 16.936 / Proved / false |
| 25 | 366.453 / Counterexample | 8.886 / Proved / true | 18.544 / Proved / false |
| 50 | 366.838 / Counterexample | 8.638 / Proved / true | 17.700 / Proved / false |
| 100 | 365.850 / Counterexample | 9.545 / Proved / true | 17.694 / Proved / false |

> 完整 `A1`–`A9`、`B1c`、`B1d` 与 `Curve 1–7` 原始样本数组与逐环境证明状态见 `docs/benchmarks/benchmarks.json`。
