# ORProof 开发状态与验收证据

> **阶段归档**　保留公开基准阶段的判断和适用范围。当前优先级见[现行开发计划](../../implementation-plan.md)，原始版本与阅读说明见[归档索引](README.md)。

> 写作日期：2026-12-20
>
> 范围：45 条功能需求和 7 条质量需求的实现入口、代表性测试、数学依据及剩余工作。

## 1. 如何判断开发进度

当前开发已推进到 P7-04 的公开基准对照。已登记 P1 至 P6 共 38 个工作包的用例，阶段验收仍需按范围判断。P7-01、P7-02 已有无权匹配程序的两倍界证明和四种评分对照，精确法仅做了有限验证。P7-03 已有原始对偶程序族证明、[参数化舍入的条件程序族定理](p7.md#7-从-lp-证书到参数化舍入程序)和实例重放。公开基准迁移已重放，独立选题盲测和 I1 的真实业务验收尚未完成。已有的双机调度和加权三角形示例属于开发集。

本轮调度主试验中，轮转通过 2/6，最早开工通过 4/6。修订评分与预算分支后[开发集重测](benchmarks.md#42-原预算重测)通过 6/6。三项结果均限于所列输入。调度程序的任意规模保证、真实业务效果仍开放。[独立重放](benchmarks.md#5-独立重放两份原始报告)已核对全部 52 次执行。原始访问隔离仍未验证。

随后进行的[公开留出评价](benchmarks.md#6-冻结选择后的公开留出评价)先冻结选择，再评价六个新实例。固定模板通过 6/6，完工时间总和较修订程序减少 545。结构搜索未取得改进。公开留出与独立未见任务分开验收。

[容量选址](facility.md)已在 OR-Library 的 `cap41` 上复用最小费用流检查器。主试验 15 次分支后仍有费用差 5,141.925。追加实验 30 次分支后原模型上下界均为 1,040,444.375。两次结果均通过 Python 重放。[开仓费用](facility.md#5-lean-核验了哪些命题)已分别通过 31 和 61 个节点的 Lean 核验，另有[原整数模型的 Lean 实例证明](facility.md#9-怎样在-lean-中证明原整数模型的最优性)。它从原约束推出网络可行性与费用下界，合成 40 个不同叶子的结论并核验实际方案。数据翻译和算法族总性仍开放。

[选址九题对照](facility.md#72-逐题结果)中两种分支规则各通过 9/9 的两倍门槛，均未证明最优。按费用差分支降低了全部可行费用，同时削弱了全部下界。[二分覆盖](facility.md#8-如何从叶子证据得到整棵树的下界)在给定叶子前提时已用 Lean 核验共 20 棵树。试验只比较两条手工定义的规则，未验证开放算法发现。

[固定预算选型](facility-selection.md)从十题的已核验轨迹比较 15 个切换点。在九个只改变固定费用的公开变体上，三种策略均通过 9/9 两倍保证，0/9 证明最优。组合策略的差距在九题上都大于费用差规则。选型结果未验证对不同运输网络的泛化。

每行使用[需求规格](requirements.md)的编号。检查器同时读取[详细设计第 10 节](detailed-design.md)的责任映射和[开发计划第 5 节](implementation-plan.md)的工作包映射。使用下面的命令查询单项、核对当前基线或运行完整回归。

```powershell
python -B -m checks.trace --show R14
python -B -m checks.trace --require-current
python -B -m checks.regression
```

`案例核验` 表示列出的有限范围已有正例或反例。`部分` 表示已有相关实现，验收行为仍有缺口。`待实施` 表示缺少该项独立验收。三种状态均不代表整条需求或整个阶段正式关闭。Lean 栏列举可定位的静态声明。横线表示本表没有指定静态声明，动态生成的定理及公理审计以对应测试的实际重放为准。

## 2. 功能需求

### 2.1 语言、程序与证据

Table 2-1-1. 语言、程序与证据的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R01 | 问题族与绑定 | 案例核验 | [problem](../../../core/problem/__init__.py) | [immutable_multi_binding](../../../tests/test_problem.py)、[bad_inputs](../../../tests/test_problem.py) | - | 扩展到新输入域时重验形状和身份 |
| R02 | 数学表达式 | 部分 | [terms.py](../../../core/math/terms.py) | [index_and_short_circuit](../../../tests/test_math.py)、[knapsack](../../../tests/differential/test_replay.py) | - | 补齐一般有限集合、映射和量词的定义域义务 |
| R03 | 独立宿主契约 | 部分 | [spec.py](../../../core/contracts/spec.py) | [cannot_change_host](../../../tests/test_contracts.py)、[finite_preconditions](../../../tests/test_contracts.py) | - | 一般程序前提仍需证明覆盖宿主输入域 |
| R04 | 保证和参照语义 | 部分 | [check.py](../../../core/contracts/check.py) | [zero_and_negative](../../../tests/test_contracts.py)、[nonworse_is_pointwise](../../../tests/test_contracts.py)、[neighborhood_changes](../../../tests/test_contracts.py) | [ratio_of_lower](../../../formal/ORProof/Optimization.lean) | 补齐不同目标域与停止规则的组合验收 |
| R05 | 命令式算法 | 部分 | [lower.py](../../../core/program/lower.py) | [recursive_exact_knapsack](../../../tests/test_program.py)、[mutual_rank_checked_on_each_edge](../../../tests/test_program.py) | [optimal](../../../formal/ORProof/Knapsack.lean) | 一般递归和嵌套循环仍需族级终止证明 |
| R06 | 允许动作与选择器 | 案例核验 | [runtime.py](../../../core/program/runtime.py) | [choice_quantifiers_fallback_and_frontier](../../../tests/test_program.py)、[scalar_checked_export_and_changed_selector](../../../tests/test_refinement.py) | [selectSpec](../../../formal/ORProof/Refinement.lean) | 执行细化覆盖指定选择器 |
| R07 | 开放目标与定位 | 部分 | [lower.py](../../../core/program/lower.py) | [hole_blocks_only_reached_path](../../../tests/test_program.py)、[reject_zero_step_missing_action_and_wrong_exit](../../../tests/test_loop_kernel.py) | - | 跨过程局部缺口的独立重验待补 |
| R08 | 参数化程序证明 | 案例核验 | [loops.py](../../../formal/loops.py)、[vector.py](../../../formal/vector.py) | [universal_optimality_with_all_choices](../../../tests/test_loop_kernel.py)、[universal_and_edge_executions](../../../tests/test_move_first.py)、[generated_loop_and_scope](../../../tests/test_vector_loop.py)、[renaming_and_total_unused_bindings_preserve_goals](../../../tests/test_vector_loop.py)、[rational_parallel_writes_and_conditional_readback](../../../tests/test_vector_loop.py) | [sound](../../../formal/ORProof/Loop.lean) | 证明规则支持选定的程序片段 |
| R09 | 搜索与证书重放 | 案例核验 | [proofs.py](../../../core/search/proofs.py) | [five_jobs_without_search](../../../tests/test_regions.py)、[scope_no_upward_inheritance_and_no_scores](../../../tests/test_regions.py)、[reject_wrong_center_instance_and_neighborhood](../../../tests/test_two_opt.py) | [cover](../../../formal/ORProof/Regions.lean) | 独立重验限已接入的证书类型 |
| R10 | 实现对应 | 部分 | [refinement.py](../../../formal/refinement.py) | [replaced_artifact_never_checked_as_the_current_one](../../../tests/test_refinement.py)、[equal_cost_does_not_hide_a_different_decision](../../../tests/test_refinement.py) | [transfer](../../../formal/ORProof/Refinement.lean) | Python 和二进制实现的普遍细化仍开放 |
| R11 | 算法标准库 | 部分 | [knapsack.py](../../../library/knapsack.py)、[two_opt.py](../../../library/two_opt.py) | [same_contract_with_no_point_enumeration](../../../tests/test_knapsack_proof.py)、[sample_with_no_improvement_is_not_a_proof](../../../tests/test_two_opt.py) | [solve](../../../formal/ORProof/Knapsack.lean) | 精确与启发式组件的统一扩展接口待验收 |

### 2.2 算法搜索、Agent 与扩展

Table 2-2-1. 算法搜索、Agent 与扩展的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R12 | 保证反推条件 | 部分 | [projection.py](../../../core/analysis/projection.py)、[threshold.py](../../../library/threshold.py) | [withdrawn_sources_and_changed_chooser](../../../tests/test_parameter_projection.py)、[non_scheduling_projection_with_nonunit_coefficients](../../../tests/test_parameter_projection.py) | [capacity](../../../formal/ORProof/Allocation.lean) | 扩展单参数仿射推导及必要条件 |
| R13 | 结构搜索 | 部分 | [patches.py](../../../core/synthesis/patches.py)、[schedule_search.py](../../../library/schedule_search.py) | [new_subroutine_and_score_without_proof_rule](../../../tests/test_synthesis.py)、[original_locations_and_lean_recheck](../../../tests/test_schedule_rewrites.py) | [permutation](../../../formal/ORProof/Indexed.lean) | 扫描补丁由 Agent 提交，独立发现未验收 |
| R14 | 反例筛选 | 案例核验 | [queue.py](../../../core/synthesis/queue.py) | [real_counterexample_does_not_transfer_to_repaired_program](../../../tests/test_synthesis.py)、[abstract_violation_cannot_reject](../../../tests/test_synthesis.py) | - | 仅按已重放的具体失败排除当前程序 |
| R15 | 冻结与选择 | 案例核验 | [evaluation.py](../../../core/synthesis/evaluation.py)、[rounds.py](../../../core/synthesis/rounds.py) | [kernel_freeze_then_evaluate](../../../tests/test_selection.py)、[no_retuning_or_repeated_evaluation](../../../tests/test_selection.py)、[no_sufficient_parameter_keeps_class_open](../../../tests/test_selection.py) | - | 同一宿主轮次内隔离留出评价，独立盲测仍需数据保管 |
| R16 | 增量重验 | 案例核验 | [derivation.py](../../../core/derivation.py)、[incremental.py](../../../formal/incremental.py)、[recheck.py](../../../core/recheck.py) | [withdrawal_reselects_independent_path_and_matches_cold_replay](../../../tests/test_instances.py)、[score_rebind_and_cold_agree](../../../tests/test_recheck.py)、[task_and_rule_invalidation_against_cold](../../../tests/test_recheck.py)、[regression_inputs_follow_actual_revision](../../../tests/test_recheck.py) | - | 标量循环可跨评分复用整个证明模块，双机移位使用完整程序身份 |
| R17 | 结构化反馈 | 案例核验 | [agent.py](../../../frontends/agent.py)、[inspection.py](../../../core/synthesis/inspection.py)、[feedback.py](../../../core/feedback.py)、[synthesize.py](../../../frontends/synthesize.py) | [hole_blocks_only_reached_path](../../../tests/test_program.py)、[forged_checkpoint_and_changed_host](../../../tests/test_synthesis.py)、[repair_from_patch_pointer](../../../tests/test_agent.py)、[second_domain_json_lines](../../../tests/test_agent.py)、[local_rank_failure_has_trace_context_and_blocked_parent](../../../tests/test_repair.py)、[json_only_repair_split_run](../../../tests/test_repair.py) | - | 客户端可修复已观察到的循环递减失败，其他失败类型仍需单独验证 |
| R18 | 权限与修订 | 案例核验 | [patches.py](../../../core/synthesis/patches.py)、[agent.py](../../../core/agent.py)、[journal.py](../../../core/journal.py) | [locked_sites_local_writes_and_types](../../../tests/test_synthesis.py)、[seed_and_independent_revision](../../../tests/test_synthesis.py)、[permission_and_scope_failures_are_atomic](../../../tests/test_agent.py)、[conflict_after_undo_and_concurrent_apply](../../../tests/test_agent.py)、[branch_history_and_detached_snapshots](../../../tests/test_agent.py)、[helper_cannot_expand_caller_reads](../../../tests/test_agent.py)、[cross_process_replay_runs_checker](../../../tests/test_recheck.py)、[restore_replays_lean_and_withholds_unavailable_proof](../../../tests/test_recheck.py) | - | 恢复会重放宿主日志，文件保管仍依赖宿主 |
| R19 | 冻结核心扩展 | 部分 | [program.py](../../../frontends/program.py)、[vector.py](../../../formal/vector.py)、[search.py](../../../core/program/search.py)、[runtime.py](../../../core/program/runtime.py) | [exact_and_matching_all_graphs_against_frozen_oracle](../../../tests/test_p7_unweighted.py)、[bad_guard_repeats_edge_and_breaks_rank](../../../tests/test_p7_unweighted.py)、[mathematical_step_missing_endpoint_fails_lean](../../../tests/test_p7_unweighted.py)、[search_preferred_runs_with_universal_proofs](../../../tests/test_p7_unweighted.py)、[wrong_update_or_stronger_bound_cannot_use_matching_rules](../../../tests/test_p7_unweighted.py)、[min_to_max_breaks_balance_and_generated_theorem](../../../tests/test_p7_weighted.py) | [sound](../../../formal/ORProof/Loop.lean) | [精确法](../../../examples/p7/cover/exact.orp)与[匹配法](../../../examples/p7/cover/matching.orp)共用[模型](../../../examples/p7/cover/model.json)。[连接引理](../../../library/p7/Link.lean)在第二轮冻结后核验，仍需未见问题验收 |
| R20 | 旧版兼容 | 案例核验 | [orproof.py](../../../legacy/orproof.py) | [fixtures](../../../tests/compat/test_legacy.py)、[legacy_malformed_nodes_are_not_repaired](../../../tests/test_regions.py) | - | 保留双入口和既有证书的原适用域 |

### 2.3 数学结构、建模与知识库

Table 2-3-1. 数学结构、建模与知识库的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R21 | 用户数学结构 | 案例核验 | [structure.py](../../../core/math/structure.py)、[structures.py](../../../formal/structures.py) | [uninterpreted_law_not_needed_for_execution](../../../tests/test_structures.py)、[law_failure_and_replay](../../../tests/test_structures.py) | - | 已覆盖有限结构及受支持的定理实例 |
| R22 | 可信核验边界 | 部分 | [kernel.py](../../../formal/kernel.py)、[receipts.py](../../../formal/receipts.py) | [missing_goal_cycles_false_verdict_and_scope](../../../tests/test_loop_kernel.py)、[mutated_semantics_fail_in_lean](../../../tests/test_move_first.py)、[cli_replays_host_source_not_cached_result](../../../tests/test_vector_loop.py)、[score_edit_keeps_preservation_but_invalidates_saved_scope](../../../tests/test_p7_unweighted.py) | [audit](../../../formal/ORProof/Audit.lean) | Lean 已接入，Mathlib 完整依赖和翻译正确性待核验 |
| R23 | 变换与恢复 | 案例核验 | [lift.py](../../../core/transforms/lift.py) | [lean_rejects_changed_decision_price_data_and_bound](../../../tests/test_p7_shipping.py)、[lean_rejects_swapped_branch_or_false_aggregate](../../../tests/test_p7_branch_cover.py)、[lean_rejects_false_fee_rate_decision_or_bound](../../../tests/test_p7_opening.py)、[coverage_missing_child_or_falsified_price](../../../tests/test_p7_facility.py)、[remove_nonzero_upper_price_and_recheck](../../../tests/test_p7_rounding.py)、[threshold_or_observed_answer_cannot_be_substituted](../../../tests/test_p7_rounding.py)、[affine_loss_keeps_both_offsets](../../../tests/test_transform.py)、[only_one_way_no_equivalence_or_invented_point](../../../tests/test_transform.py) | [recoveryTrans](../../../formal/ORProof/Transform.lean) | 仅在已检查的映射和损失条件内有效 |
| R24 | 联合搜索 | 案例核验 | [research.py](../../../core/synthesis/research.py)、[cover_research.py](../../../library/cover_research.py)、[relaxation.py](../../../formal/relaxation.py) | [two_original_proofs](../../../tests/test_research.py)、[withdrawal_rechecks_original](../../../tests/test_research.py)、[lean_rejects_stronger_ratio](../../../tests/test_research.py)、[frozen_weighted_program_and_conditional_rounding](../../../tests/test_p7_weighted.py)、[fractional_feasibility_alone_and_broken_prices](../../../tests/test_p7_weighted.py)、[program_composition_and_triangle_exit](../../../tests/test_p7_rounding.py)、[without_optimality_only_fractional_bound_survives](../../../tests/test_p7_rounding.py)、[fallback_has_its_own_original_certificate](../../../tests/test_p7_rounding.py) | [weakDual](../../../formal/ORProof/Dual.lean) | [原始对偶程序](../../../examples/p7/weighted/dual.orp)的族定理已核验。[恢复证明](../../../library/p7/Recover.lean)连接坐标程序与原保证，需原始对偶等值证书。求解器总性和运行时对应仍开放 |
| R25 | 能力声明 | 部分 | [spec.py](../../../core/analysis/spec.py) | [invalid_reference_and_empty](../../../tests/test_analysis.py)、[existence_is_not_a_solver](../../../tests/test_structures.py) | - | 未取得最优值和 Pareto 声明仍缺完整验收 |
| R26 | 业务条款追踪 | 部分 | [formulations.py](../../../core/formulations.py) | [registration](../../../tests/test_production.py)、[no_deadline_is_one_way](../../../tests/test_production.py) | - | 需核对责任人、解释和批准记录 |
| R27 | 数据口径 | 部分 | [data.py](../../../library/allocation/data.py) | [shape_units_lock_and_permission](../../../tests/test_production.py) | - | 预测来源、未知和过期产能待验收 |
| R28 | 多种建模形式 | 案例核验 | [model.py](../../../library/allocation/model.py)、[rewrite.py](../../../library/allocation/rewrite.py) | [opening_recovery_all_modes_and_cut](../../../tests/test_p7_opening.py)、[all_box_decisions_against_small_exhaustive_oracle](../../../tests/test_p7_facility.py)、[no_deadline_is_one_way](../../../tests/test_production.py)、[independent_encoding_all_feasible](../../../tests/test_production.py)、[restriction_cannot_supply_lower_or_infeasible](../../../tests/test_reformulation.py)、[both_branches_required_and_integral](../../../tests/test_reformulation.py) | - | 已核验分配的三种路线和[多仓固定费用](facility.md)，多个相互关联的开班决策未覆盖 |
| R29 | 结构识别与重构 | 案例核验 | [structure.py](../../../library/allocation/structure.py)、[discovery.py](../../../library/allocation/discovery.py)、[allocation.py](../../../formal/allocation.py) | [all_box_decisions_against_small_exhaustive_oracle](../../../tests/test_p7_facility.py)、[kernel_rejects_price_capacity_balance_scale_and_cut_mutations](../../../tests/test_p7_flow_proof.py)、[normalized_rows_and_untreated_coupling](../../../tests/test_reformulation.py)、[opening_invalidates_old_cost_proof](../../../tests/test_reformulation.py)、[opening_can_change_optimal_assignment](../../../tests/test_reformulation.py)、[lean_rejects_false_tie_break](../../../tests/test_reformulation.py)、[budget_and_profile_are_separate](../../../tests/test_reformulation.py) | - | 需要已知分配轴和目标形式。选址网络按已知结构构造，尚未自动识别 |
| R30 | 领域知识检索 | 案例核验 | [knowledge.py](../../../core/knowledge.py) | [cross_domain_kernel_check](../../../tests/test_knowledge.py)、[stronger_claim_cannot_reuse_lemma](../../../tests/test_knowledge.py) | - | 检索结果必须按任务重验前提 |
| R31 | 引理生命周期 | 部分 | [instances.py](../../../library/instances.py)、[derivation.py](../../../core/derivation.py)、[discovery.py](../../../library/allocation/discovery.py) | [user_theorem_substitution_changed_rule_and_removal](../../../tests/test_instances.py)、[withdrawal_and_cycle](../../../tests/test_knowledge.py)、[relaxation_rechecks_original_lower](../../../tests/test_reformulation.py)、[reuse_network_requires_new_transfer](../../../tests/test_reformulation.py) | - | 重构提议限已有规则及可调整的禁用资源，尚未支持任意新形式的自动学习 |

### 2.4 后端、资源与业务决策

Table 2-4-1. 后端、资源与业务决策的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R32 | 成本与复杂度 | 部分 | [cost.py](../../../core/program/cost.py) | [binary_and_unary_are_different_from_capacity](../../../tests/test_cost.py)、[phase_relabel_cannot_avoid_budget](../../../tests/test_cost.py) | - | 实际执行成本与一般位复杂度上界仍开放 |
| R33 | 数值与容差 | 案例核验 | [numeric.py](../../../core/backends/numeric.py) | [rounding_can_break_an_exactly_satisfied_row](../../../tests/test_backend.py)、[interval_must_fit_one_integer_in_original_units](../../../tests/test_backend.py) | - | 覆盖浮点候选重算和既有外部后端 |
| R34 | 多后端协同 | 案例核验 | [portfolio.py](../../../core/backends/portfolio.py)、[isolated.py](../../../core/backends/isolated.py)、[portfolio.py](../../../library/allocation/portfolio.py) | [whole_tree_replay_blocks_local_bound_and_missing_cost](../../../tests/test_p7_merge.py)、[two_sources_rational_scale_and_all_attempts_charged](../../../tests/test_p7_merge.py)、[distinct_sources_can_stop_before_network](../../../tests/test_portfolio.py)、[reference_changes_stop_and_replay](../../../tests/test_portfolio.py)、[reserve_and_slow_verification](../../../tests/test_portfolio.py)、[cancelled_foreign_and_rejected_messages](../../../tests/test_portfolio.py)、[worker_memory_preflight_before_dense_expansion](../../../tests/test_portfolio.py) | - | 整数最小化串行协同和[选址有理数证据合并](facility.md#10-事后合并两份完整报告)，尚未验证多进程并行正确性 |
| R35 | 冲突与授权修复 | 部分 | [model.py](../../../library/allocation/model.py) | [all_cases](../../../tests/test_production.py)、[shape_units_lock_and_permission](../../../tests/test_production.py) | - | 缺少冲突分类和一般授权修复协议 |
| R36 | 事件与快照 | 部分 | [data.py](../../../library/allocation/data.py) | [snapshot_scope_and_repricing](../../../tests/test_production.py) | - | 事件增量、冻结承诺和过期拒发待补 |
| R37 | 发布与回退 | 待实施 | - | - | - | I1 工作流需授权记录、回退及反馈重放 |

### 2.5 分析模型、研究方法与对应关系

Table 2-5-1. 分析模型、研究方法与对应关系的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R38 | 独立性能分析 | 部分 | [spec.py](../../../core/analysis/spec.py)、[schedule_model.py](../../../library/schedule_model.py)、[schedule_research.py](../../../frontends/schedule_research.py) | [independent_identities](../../../tests/test_analysis.py)、[changed_source_threshold_basis_and_rule](../../../tests/test_analysis_bounds.py)、[failed_projection_keeps_the_actual_program_open](../../../tests/test_agent_research.py)、[model_and_floor_cannot_cross_revisions](../../../tests/test_agent_research.py) | [transfer](../../../formal/ORProof/Analysis.lean) | 一般程序的抽象提取待扩展 |
| R39 | 覆盖与细化 | 案例核验 | [performance.py](../../../library/performance.py)、[concretize.py](../../../library/concretize.py)、[research_worker.py](../../../frontends/research_worker.py) | [valid_refinement_requires_parent_and_has_new_identity](../../../tests/test_analysis_bounds.py)、[kernel_refuses_missing_case_and_wrong_dominance](../../../tests/test_performance.py)、[child_requires_a_checked_consequence_and_fresh_bounds](../../../tests/test_agent_research.py) | [domination](../../../formal/ORProof/Performance.lean) | 领域分支和覆盖引理仍由库提供 |
| R40 | 紧性与类下界 | 案例核验 | [performance.py](../../../library/performance.py)、[investigation.py](../../../library/investigation.py)、[schedule_research.py](../../../frontends/schedule_research.py) | [kernel_checks_upper_lower_and_attainment](../../../tests/test_performance.py)、[original_locations_and_lean_recheck](../../../tests/test_schedule_rewrites.py)、[zero_cost_does_not_count_as_attainment](../../../tests/test_performance.py)、[composed_tightness_uses_projected_rows](../../../tests/test_investigation.py)、[template_cannot_claim_class](../../../tests/test_investigation.py)、[scope_before_simulation](../../../tests/test_investigation.py)、[lower_is_independent_of_the_training_trace](../../../tests/test_agent_research.py)、[wrong_metric_class_and_unverified_bounds](../../../tests/test_agent_research.py)、[strictly_weaker_class_lower_leaves_a_gap](../../../tests/test_agent_research.py)、[json_only_analysis_and_tightness_after_restart](../../../tests/test_agent_research.py) | [coverage](../../../formal/ORProof/Performance.lean) | 仅证明双机离线任务相对指定下界的紧性 |
| R41 | 分析证书回传 | 案例核验 | [linear.py](../../../core/analysis/linear.py)、[linear.py](../../../formal/linear.py)、[research.py](../../../core/research.py) | [reject_untrusted_rows_broken_weights_or_missing_path](../../../tests/test_analysis_bounds.py)、[invalid_elimination_origin_scope_or_conclusion](../../../tests/test_parameter_projection.py)、[model_and_floor_cannot_cross_revisions](../../../tests/test_agent_research.py)、[child_requires_a_checked_consequence_and_fresh_bounds](../../../tests/test_agent_research.py) | - | 证书限定在声明的模型及原始行 |
| R42 | 观察权限与计费 | 部分 | [stream.py](../../../core/program/stream.py)、[oracles.py](../../../core/program/oracles.py) | [leaks_through_preprocessing_calls_or_fallback](../../../tests/test_stream.py)、[private_payload_and_no_free_precomputation](../../../tests/test_stream.py) | - | 前缀样例检查未覆盖任意历史的非预见性证明 |
| R43 | 研究方法复用 | 案例核验 | [capacity.py](../../../library/capacity.py)、[knowledge.py](../../../core/knowledge.py)、[methods.py](../../../core/synthesis/methods.py) | [method_has_no_proof_authority](../../../tests/test_knowledge.py)、[cross_domain_kernel_check](../../../tests/test_knowledge.py)、[method_rebinds_to_allocation](../../../tests/test_investigation.py)、[method_blockers_and_authority](../../../tests/test_investigation.py)、[external_instances_and_transfer_controls](../../../tests/test_p7_jobs.py) | - | 冻结后复用同一行组合方法，检查三角形对偶与[机器窗口](../../../library/p7/Window.lean)下界 |
| R44 | 发现来源与归因 | 部分 | [queue.py](../../../core/synthesis/queue.py)、[investigation.py](../../../library/investigation.py) | [explicit_parameter_edit_and_derived_target_share_one_revision](../../../tests/test_synthesis.py)、[existing_threshold_credits_proof_only](../../../tests/test_investigation.py)、[ablation_keeps_failed_attempts_and_projection_fallback](../../../tests/test_investigation.py)、[damage_input_machine_mapping_and_schedules](../../../tests/test_p7_jobs.py)、[window_requires_distinct_indices_and_real_predecessors](../../../tests/test_p7_jobs.py)、[recompute_all_priorities_before_retest](../../../tests/test_p7_dispatch_repair.py)、[no_holdout_search_on_replay_or_missing_attempts](../../../tests/test_p7_facility_holdout.py)、[no_omissions_rule_exchange_or_forged_winner](../../../tests/test_p7_facility_pair.py)、[grid_requires_losing_and_tied_candidates](../../../tests/test_p7_jsp_replay.py)、[access_order_is_not_attestation](../../../tests/test_p7_jsp_replay.py)、[archived_round_preserves_timeouts_and_pairing](../../../tests/test_p7_jsp_archive.py)、[training_split_guard_and_renamed_inputs](../../../tests/test_p7_public_holdout.py) | - | [两批公开样本](benchmarks.md)保留失败、选型消融与逐题退化。独立盲测与资源控制仍待验收 |
| R45 | 从意图到实现 | 部分 | [refinement.py](../../../formal/refinement.py)、[model.py](../../../core/transforms/model.py) | [same_cost_different_decision](../../../tests/test_production.py)、[reject_invalid_maps_bounds_and_relations](../../../tests/test_transform.py) | - | 需串联业务条款、模型与过期快照检查 |

## 3. 质量需求

### 3.1 质量目标

Table 3-1-1. 质量目标的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| Q01 | 可信清单 | 部分 | [receipts.py](../../../formal/receipts.py)、[feedback.py](../../../core/feedback.py) | [timeout_and_forged_receipt](../../../tests/test_refinement.py)、[replay_saved_report_does_not_trust_receipt](../../../tests/test_analysis.py)、[json_only_repair_split_run](../../../tests/test_repair.py) | [audit](../../../formal/ORProof/Audit.lean) | 已登记修复检查的信任依赖，所有入口统一审计仍待验收 |
| Q02 | 结果复现 | 部分 | [implementation.py](../../../core/program/implementation.py)、[queue.py](../../../core/synthesis/queue.py) | [prefix_resume_and_replay](../../../tests/test_synthesis.py)、[replay_counterexample_and_tampering](../../../tests/test_program.py)、[real_receipts_from_distinct_revisions](../../../tests/test_p7_jsp_replay.py) | - | 完整研究任务的环境与原始结果归档待补 |
| Q03 | 资源上限 | 部分 | [runtime.py](../../../core/program/runtime.py)、[queue.py](../../../core/synthesis/queue.py)、[agent.py](../../../core/agent.py)、[research.py](../../../core/research.py) | [resource_gaps_are_not_refutations](../../../tests/test_synthesis.py)、[preflight_precedes_column_and_matrix_expansion](../../../tests/test_backend.py)、[total_check_budget_survives_restart](../../../tests/test_repair.py)、[ticket_cannot_change_scope_or_limits_or_be_reused](../../../tests/test_repair.py)、[search_permissions_and_worker_interruptions](../../../tests/test_agent_research.py)、[restart_recomputes_pending_and_rejects_ticket_changes](../../../tests/test_agent_research.py) | - | 已限制回归、重放和恢复次数，统一解析、内存和后端资源上限待补 |
| Q04 | 增量成本比较 | 案例核验 | [derivation.py](../../../core/derivation.py)、[recheck.py](../../../core/recheck.py) | [withdrawal_reselects_independent_path_and_matches_cold_replay](../../../tests/test_instances.py)、[score_rebind_and_cold_agree](../../../tests/test_recheck.py)、[cold_audit_blocks_divergent_results](../../../tests/test_recheck.py) | - | 峰值内存仅涵盖回归执行进程，宿主和 Lean 总内存尚未统计 |
| Q05 | 扩展审计 | 案例核验 | [receipts.py](../../../formal/receipts.py)、[implementation.py](../../../core/program/implementation.py) | [missing_goal_cycles_false_verdict_and_scope](../../../tests/test_loop_kernel.py)、[changed_removed_and_untracked_files](../../../tests/test_preflight.py)、[independent_pin_detects_rebaselining](../../../tests/test_preflight.py)、[changed_or_missing_criterion_is_rejected](../../../tests/test_preflight.py) | - | 已核对三轮[源文件清单](../../../checks/freeze.py)与[工作包记录](../../../checks/packages.py)。新增证明的适用范围和新增测试的独立性仍需单独审查 |
| Q06 | 跨后端基准 | 案例核验 | [study.py](../../../library/allocation/study.py)、[trial.py](../../../library/allocation/trial.py) | [study_retains_failures_and_replays_all_modes](../../../tests/test_portfolio.py)、[real_worker_interruptions](../../../tests/test_portfolio.py)、[generator_size_density_and_seed](../../../tests/test_portfolio.py) | - | 三档合成样本各运行一次，仍需多种子和独立环境的重复试验 |
| Q07 | 事件重放 | 待实施 | - | - | - | 需测试事件幂等性、修复任务隔离与零过期发布 |

## 4. 重放和维护

[首版选址与参数化舍入的完整回归](../README.md#5-参数化舍入与首版容量选址的回归)通过 485 项。更早的调度回归按快照保留在[阶段档案](../README.md)。

[开仓引理与分支对照的完整回归](../README.md#6-开仓引理与分支规则对照的回归)通过 496 项，包含 53 项针对性测试，不含后续的原模型证明、证据合并器和固定预算选型。同一源码的[归档重放](facility.md#73-再现实验)另行复核了 20 棵树。分版本记录，测试数不累加。

Git 树 `c73594aca1681cd7bfe37830ceb17a1afa0ad910` 的 31 项选址测试通过，已覆盖原模型证明、证据交换、选型和评价。其[归档核验](facility-selection.md#4-如何重放)重新核对两档预算的完整报告。另在独立副本中复算 `cap41` 的 40 个叶子和两个原问题结论，[证明目标与回执](facility.md#93-具体结论和信任范围)一致。

[追踪检查器](../../../checks/trace.py)核对三份源文档中需求的唯一性、范围和条款摘要，检查表内文件、可发现的测试方法与 Lean 声明。`--json` 返回每项设计位置、工作包、测试标识和限制。只读检查不调用 Lean，也不会把条目标成已验收。

只有 R01 至 R37 的历史检出可以运行原有基线的回归，报告会单列 R38 至 R45 的缺失。`--require-current` 要求全部 52 条源文档映射齐全。部分缺失、重复编号、改写验收条件或挪动责任映射都会触发错误。变更已评审的条款时，先核对三份文档和对应测试，再用 `python -B -m checks.trace --print-lock` 查看新的摘要，逐项复核后更新[基线记录](../../../checks/requirements.lock.json)。

[完整回归](../../../checks/regression.py)使用当前检出目录。需安装 [Z3 固定版本](../../../requirements-backend.txt)和 [Lean 固定工具链](../../../formal/lean-toolchain)。报告包含实际运行的测试、工具版本、源文件摘要、归档报告差异与失败原因。重放不接受跳过测试或空测试集。成功仅表示该次检查通过。正式发布还要核对上表的剩余验收和适用域。

在 Windows 上可以使用本地虚拟环境执行完整回归并保存报告。

```powershell
.\.venv\Scripts\python.exe -B -m checks.regression --require-current --output "$env:TEMP\orproof-regression.json"
```

[自动回归配置](../../../.github/workflows/regression.yml)在 Windows 上检查推送和合并请求。手动启动时默认要求完整的 52 条映射。F0 归档包含 Windows 工具链标识，跨平台差异会逐项报告。
