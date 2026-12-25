# 开发入口与归档规则

> 写作日期：2026-12-25
>
> 范围：工程整理 R1 至 R8。沿用[交接原则](../../AGENTS.md)与[正式验收标准](../implementation-plan.md#5-验收追踪与发布)。

## 1. 选择位置

Table 1-1. 不同职责的开发与验收入口

| 要做的事 | 维护位置 | 核对方法 |
| --- | --- | --- |
| 检查、运行、证明和重放算法 | [统一入口](../../orproof/__main__.py)与[语法前端](../../frontends/program_text.py) | [使用同一份程序](agent.md#1720-统一检查执行和证明)，比较修订身份 |
| 定型、解释执行与证明 | [语义](../../core/)、[数学核验](../../formal/)、[知识库](../../library/) | 区分实例、族定理、编译对应和实验观测 |
| 开发控制与验收 | [测试](../../tests/)、[工程检查](../../checks/) | 先运行定向正反例，交付时列出未覆盖范围 |
| 重放旧版本 | [旧原型](../../legacy/)、[阶段索引](../legacy/README.md)、[历史回执](../../tests/p7/receipts/) | 按原提交和摘要独立检出，保留旧命令、失败和证据身份 |

## 2. R1 至 R4 的检查顺序

从仓库根目录运行。将输出保存到忽略目录，避免改变冻结清单。

```sh
mkdir -p .tools
python -B -m checks.layout > .tools/layout.json
python -B -m checks.trace --require-current
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_traceability
```

1. R1 的[职责清单](../../checks/layout.py)按冻结扫描范围列文件，报告静态 Python 导入和使用测试代码的生产或验收模块。扫描不执行实验，无法发现动态导入、字符串路径、外部调用和全部数据依赖。移动文件前还应核对这些引用。
2. R2 的[回归清单](../../checks/regression.py)覆盖公开入口和归档目录。[需求追踪](../../checks/trace.py)允许直接引用公开实现。冻结摘要和需求验收分别核对。
3. R3 保留六份核心文档。状态台账保留需求、安全表及当前结论。[旧版记录](../legacy/milestones/early.md)与[专项命令](commands.md)按阶段或功能分卷，旧标题保留导航。
4. R4 以[开发交接](../../AGENTS.md)和[程序入口](agent.md#1720-统一检查执行和证明)为起点。M1 的换机记录只用于对应候选。

用[当前清单](../legacy/README.md#203-公开题重合检查与执行异常)核对版本。回归时记录报告中的源码摘要，文档另记。离线重放、授权环境、完整回归与独立选题分别签收。

## 3. R5 至 R8 的迁移范围

**R5 按用途运行。** 普通程序用 `python -B -m orproof`。基准读取已登记的外部数据，实验生成研究对照，历史程序保留原来的证据身份。下表两列调用同一实现。

Table 3-1. 从仓库根目录用 python -B -m 调用的模块

| 用途 | 维护入口 | 兼容入口 |
| --- | --- | --- |
| MIPLIB 样本选择 | [benchmarks.miplib.index](../../benchmarks/miplib/index.py) | `tests.p7.miplib_index` |
| 六题输入检查 | [benchmarks.miplib.batch](../../benchmarks/miplib/batch.py) | `tests.p7.miplib` |
| 二元原模型证明 | [benchmarks.miplib.binary](../../benchmarks/miplib/binary.py) | `tests.p7.u11` |
| 审阅过的证明包 | [experiments.reviewed_package](../../experiments/reviewed_package.py) | `tests.p7.m415_package` |
| 跨任务脚本对照 | [experiments.cross_task](../../experiments/cross_task.py) | `tests.p7.u12` |
| 历史有界展开 | [archive.bounded_expansion](../../archive/bounded_expansion.py) | `tests.p7.m415_bridge` |

[稀疏行](../../benchmarks/miplib/sparse_rows.py)、[不变量推断](../../experiments/invariant_inference.py)、[比较树](../../experiments/comparison_trees.py)和[旧版迁移链](../../archive/relocation.py)另保留四个原导入名。新实验直接引用维护入口。暂留在 `tests/p7/` 中的研究辅助代码按 `study_support` 标记，迁移前检查对应历史报告的源码绑定。

**R6 原地归档。** [归档索引](../../archive/registry.json)固定历史文件的路径及摘要。旧清单、回执和验收材料继续放在原路径，供旧测试和外部复核读取。文本摘要沿用冻结扫描的换行约定。只核对登记的内容与身份，不对其中的数学结论授予新版本通过记录。

更新清单时先独立核对差异，保存上版清单，登记到档案索引，再生成新清单。将旧标识、新标识及每个变动文件的前后摘要写入[差异表](../../tests/p7/engineering.json)。新增文件的原摘要为 `null`。每个后继应唯一。同步[开发对照标识](../../tests/p7/baseline.json)和现行指南。迁移测试按链逆序还原历史清单，拒绝跨版本替换。对外复核仍需独立保管的标识。

**R7 按主题查找。** 打开 `checks.layout` 输出的 `topics`。每项列出源文件相对路径，允许同一个案例参与多个主题。保持算法和数学库原路径，新材料按[主题清单](../../checks/topics.json)分类。

Table 3-2. 从示例定位相关数学材料

| 主题键 | 示例 | 相关材料 |
| --- | --- | --- |
| programs | [递归程序](../../examples/p7/audit/recursive.orp) | [执行对应](../../library/p7/ExecutionBridge.lean) |
| recovery | [带偏移的恢复](../../examples/p7/audit/offset.orp) | [恢复](../../library/p7/Recover.lean) |
| integer_certificates | [输入登记](../../examples/p7/miplib/inputs.json) | [二元行列](../../library/p7/BinaryRows.lean) |
| cover | [覆盖](../../examples/p7/cover/) | [费用分摊](../../library/p7/CoverCharges.lean) |
| location | [选址](../../examples/p7/location/) | [开设](../../library/p7/Opening.lean) |
| scheduling | [排程](../../examples/p7/schedule/) | [排程保证](../../library/p7/ScheduleRatio.lean) |
| state | [滚动状态](../../examples/p7/rolling/) | [状态恢复](../../library/p7/RollingRecover.lean) |
| research | [研究会话](../../examples/p7/session/) | [领域迁移](../../library/p7/DomainTransfer.lean) |

**R8 复核。** 使用独立记录的清单标识运行下列预检。它核对冻结、52 条需求、九层责任表、安全台账登记、文档路径、主题覆盖及历史摘要，不执行安全测试或正式签收。另用[同版重建步骤](agent.md#1723-按同版预算重建对照)在新目录先生成、再用兼容入口重放。两次运行之间保持源码和工具版本不变。

```sh
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m archive.catalog
python -B -m unittest tests.test_m1 tests.test_m2_ledger tests.test_p7_m3_review tests.test_p7_m4_review
```

若运行时与历史候选不同，严格重放仍应拒绝。另走[跨环境调度对照](reference/research.md#235-公开作业车间基准与跨问题方法迁移)时保留原失败和运行时差异。

### 3.1 重跑整理阶段的定向回归

需要本地 [MIPLIB 2017 登记样本](reference/integer.md#2501-复核-miplib-2017-开发样本)和 [p0033](reference/integer.md#250-核对有界整数-mps-输入)。在 Bash 中将 `ORPROOF_MIPLIB_2017` 和 `ORPROOF_P0033` 设为对应目录和文件。先核对当前清单。下列各组分别运行并记录，缺少输入造成的跳过不计通过。

```bash
python -B -m unittest tests.test_m1 tests.test_m2_ledger tests.test_p7_layout \
  tests.test_p7_relocation tests.test_traceability tests.test_preflight \
  tests.test_p7_jsp_archive tests.test_p7_jobs tests.test_p7_facility_pair \
  tests.test_p7_m3_review tests.test_p7_m4_review tests.test_backend_gate
python -B -m unittest tests.test_p7_miplib tests.test_p7_implied_box \
  tests.test_p7_sparse_fixed tests.test_p7_sparse_input tests.test_p7_u1012 \
  tests.test_p7_m415_package tests.test_p7_m415_bridge tests.test_p7_m415 \
  tests.test_p7_m414 tests.test_p7_m413_transfer tests.test_p7_m413 \
  tests.test_p7_m412 tests.test_p7_m411 tests.test_p7_m4_control
python -B -m unittest tests.test_p7_unified tests.test_p7_integer \
  tests.test_p7_quantified tests.test_program tests.test_vector_loop tests.test_p7_experiment
python -B -m unittest tests.test_run_correspondence
python -B -m unittest tests.test_p7_public_holdout tests.test_p7_facility_holdout \
  tests.test_p7_unweighted.Unweighted.test_score_edit_keeps_preservation_but_invalidates_saved_scope \
  tests.test_p7_unweighted.Unweighted.test_symbolic_edges_and_invalid_inputs
```

严格重放单独运行 `python -B -m unittest tests.test_p7_jsp_replay`。若出现运行时身份不符，保留错误并与整理前版本核对。跨平台对照只比较观测，不能补发原平台回执。
