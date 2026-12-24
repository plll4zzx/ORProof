# ORProof 阶段档案

> 写作日期：2026-12-25
>
> 范围：历史判断、原始实施顺序与旧冻结命令。

## 1. 按阶段查阅

[公开基准阶段归档](p7-public/README.md)保存语言研发调整前的五份设计与台账快照，以及四份实验报告。以下记录保留当时的结论。复核当前实现请回到[文档总览](../README.md)和[开发状态](../development-status.md)。

Table 1-1-1. 按工作包归档的交付材料。现行文档只保留通用规则和常用操作。

| 阶段 | 历史记录 | 现行入口 |
| --- | --- | --- |
| P0 | [原型能力](p0/p0-baseline.md) | [需求](../requirements.md) |
| P1 | [交付](p1/p1-delivery.md)、[评审](p1/p1-review.md)、[契约与结构](p1/contracts-and-structures.md)、[建模与知识](p1/formulations-and-knowledge.md) | [数学项](../language/mathematics.md)、[建模](../language/modeling.md) |
| P2 | [程序](p2/programs.md)、[整数盒](p2/box-search.md)、[计量](p2/cost-and-dp.md)、[在线决策](p2/online.md) | [算法语义](../language/algorithms.md) |
| P3 | [循环](p3/loop-proofs.md)、[双机上界](p3/move-first.md)、[执行细化](p3/refinement.md)、[定理依赖](p3/proof-instances.md)、[紧性](p3/performance.md) | [保证](../language/guarantees.md)、[证明](../language/proofs.md) |
| P4 | [区域界](p4/region-proofs.md)、[背包](p4/knapsack-proof.md)、[松弛](p4/lp-relaxation.md)、[局优](p4/two-opt.md)、[变换](p4/transform.md)、[数值恢复](p4/backend.md)、[分支分析](p4/analysis-bounds.md) | [后端](../guides/backend.md)、[背包](../examples/knapsack.md)、[局部搜索](../examples/local-search.md) |
| P5 | [参数](p5/parameter-derivation.md)、[结构](p5/synthesis.md)、[选择](p5/selection.md)、[联合搜索](p5/joint-search.md)、[重构](p5/reformulation.md)、[协同](p5/portfolio.md)、[研究过程](p5/investigation.md) | [研究方法](../theory/research-methods.md)、[调度](../examples/scheduling.md) |
| 跨阶段案例 | [B01 实例下界](p5/analysis-check.md)、[B14 业务对照](p5/production-case.md) | [算法分析](../theory/algorithm-analysis.md)、[生产排程](../examples/production.md) |
| P6 | [修订和恢复协议](p6/agent.md) | [Agent 指南](../guides/agent.md) |
| P7 | [前两轮冻结](freeze-history.md)、[公开基准与设计快照](p7-public/README.md) | [验收基线迁移](#10-文档路径与验收基线迁移) |

B01 和 B14 的材料横跨多个阶段，按研究和模型重构用途收录于 P5。目录只表示查阅位置，验收归属以[工作包映射](../implementation-plan.md#5-验收追踪与发布)为准。

## 2. 公开调度主试验版本的回归

2026-12-20 在独立副本中完成完整回归。被测源码包含主试验，未包含之后的 `budgeted.orp` 及其修订测试。该副本使用含全部 52 条映射的设计文档。核对版本时使用冻结报告的 `current` 值 `e9ce5fb05bdb646120186894c3d5e4990ef918d0aa6cc289697639318cf06ba8`。该值覆盖受审计的源码和扩展，文档按报告中的文件摘要另查。

[回归检查](../../checks/regression.py)通过主测试 396 项、原型测试 52 项、F0 测试 6 项，合计 454 项。38 个工作包均有对应通过用例，第三轮冻结的 380 个文件未变。该结果只适用于上述副本。后续修订须在对应版本重跑。

## 3. 合并设计与调度修订后的回归

2026-12-20 从 Git 树 `a23658d6046eab308deddbd69fc2ee0f48fd0cba` 导出干净副本，包含整理后的设计文档、`budgeted.orp` 和两项修订测试。冻结报告的 `current` 值为 `091e9930b307c53e33e9dbdd07ef2bfd0cae9914b58e87035ed8667e7a645585`。

在固定版本的 Z3 与 Lean 环境中运行下列命令。报告核对 465 个文件的摘要，52 条需求和 38 个工作包均有映射，380 个受保护文件未变。主测试 398 项、原型测试 52 项和 F0 测试 6 项全部通过，共 456 项，无跳过。两个 F0 回执均与基线一致。

```powershell
$pin = "5646235970dc27bb77f21eccef8b205180aef7436cd5c9059061a76252bb350d"
python -B -X utf8 -m checks.regression --require-current --expect $pin --output "$env:TEMP/orproof-unified.json"
```

这份报告生成时尚未加入[原报告重放与留出评价](p7-public/benchmarks.md)。这些增量的测试结果需要按新版本单独核对。

## 4. 调度报告重放与公开留出评价的回归

2026-12-20 从 Git 树 `acd5e187b68050d016dcc8593ac591c04e5074a5` 导出独立副本，按第 3 节的冻结基线运行完整回归。冻结报告的 `current` 为 `3b510100b3162c8f1bf03d151d29c0f07ab957cdd5dd1423404422419b41e517`。回归清单与副本的 484 个文件逐项一致。

主测试 413 项、原型测试 52 项、F0 测试 6 项全部通过，共 471 项，无跳过。52 条需求与 38 个工作包均有映射，380 个受保护文件未变。此版本包括[调度重放与留出评价](p7-public/benchmarks.md)，尚未加入[参数化舍入](p7-public/p7.md#7-从-lp-证书到参数化舍入程序)和[容量选址](p7-public/facility.md)。

## 5. 参数化舍入与首版容量选址的回归

2026-12-20 从 Git 树 `f2b1c94e1d0e3a577d80a5dbf16f062d56f3aa60` 导出独立副本。沿用第 3 节的冻结基线，冻结报告的 `current` 为 `b17cbc3b4e2b974772980d5af327c629bf06b163077b40167aa26592711dfdcb`。回归清单与副本的 498 个文件逐项一致，380 个受保护文件未变。

52 条需求与 38 个工作包均有映射。主测试 427 项、原型测试 52 项、F0 测试 6 项全部通过，共 485 项，无跳过。该版本包含[参数化舍入](p7-public/p7.md#7-从-lp-证书到参数化舍入程序)及[首版选址](p7-public/facility.md#4-两次实验的结果)的离线用例。公开数据另行重放。后续的开仓引理、九题对照和二分覆盖不在这次回归范围内。

## 6. 开仓引理与分支规则对照的回归

2026-12-20 从 Git 树 `882dbdabf22bd1fad15cc9a51c66b5f4ed049d95` 导出独立副本。冻结报告的 `current` 为 `334704540798f8dc331d59253dc85b7aa2805410e0d72fd95ad84dc075347c7b`。回归清单与副本的 510 个文件逐项一致，380 个受保护文件未变。52 条需求和 38 个工作包均有映射。

主测试 438 项、原型测试 52 项、F0 测试 6 项全部通过，共 496 项，无跳过。[容量选址](p7-public/facility.md)第 5 至 8 节的离线测试已纳入。第 9 节的原模型证明、第 10 节的合并器及后续的候选选型尚未纳入。

## 7. 原整数模型和证据合并的回归

2026-12-20 在 Git 树 `704dd14c49d201246f3b0e1d9273e60c6ba01b17` 的独立副本中完成。冻结报告的 `current` 为 `48c40f212eb29af6efea785b6d20b4c5e940ae4a8115f15a74b0e3e27c4821ac`。回归报告与该副本的 529 个源文件逐项一致，380 个受保护文件未变。52 条需求和 38 个工作包均有映射。

主测试 454 项、原型测试 52 项、F0 测试 6 项共 512 项通过，无跳过。覆盖[原整数模型实例证明](p7-public/facility.md#9-怎样在-lean-中证明原整数模型的最优性)、证据合并与[固定预算选型](p7-public/facility-selection.md)的离线用例。未覆盖第 8 节的跨网络实验和语言设计调整。

## 8. 公开选址实验的收尾记录

[预定协议](../../examples/p7/facility/forest.json)把原有 19 题作为开发集，按忽略开仓费的网络特征合为 10 组。比较 36 个方案，选中单树 `max_loss`。五种直接运行每题各做一次，合计生成和检查各 2,945 个节点。其他候选由确定性前缀计分。[选择回执](../../tests/p7/receipts/forest-choice.json)经无求解重放核对，身份为 `b66badbdcb985ad776326e39568a3196951d1bbbf2253b9df3c05d14499495bb`。

在 Git 树 `c4a009c1cad6fff0654b388897b601fe1cfd29f6` 上，按[原始文件清单](../../examples/p7/facility/ufl.json)取五个公开无容量实例，每个策略每题最多使用 31 个流节点。六个运行标签包括入选策略与同策略对照的独立重复。30 次均耗尽可完整分支的预算，合计生成 925 个节点、检查 930 次。五题上各策略用本轮取得的界均未证得两倍保证或最优性。

Table 8-1-1. 入选策略的原单位下界与可行费用。

| 组别 | 下界 | 可行费用 |
| --- | --- | --- |
| BK-B | $351887/50$ | 85752 |
| BK-C | $98543/25$ | 46234 |
| CLSA | 3015 | 168015 |
| CLSB | 3020 | 150041 |
| CLSC | 3019 | 132019 |

[评价程序](../../tests/p7/forest_holdout.py)在每次运行后用 Python 重放证书。五份本地报告的证据摘要与评价身份 `00b9d211a33f30645372adbf23ae053a7394107256183ccedd61d351c345cdbd` 所绑定的记录一致。原报告保存在本地，未随文档分发。未对这批运行完成 Lean 全域界核验。该实验不构成独立盲测。

**对语言设计的作用。** 下界与可行费用必须分开保存。即使同一规则在开发集全部证得两倍界，换模型后也可能无法关闭同一证明目标。应分别允许改进解和强化界，并复核变换前提。单凭这些缺口无法断定实际近似比超过二，也无法证明某一种改动必然有效。

## 9. 存放规则

[原型代码与旧文档](../../legacy/ORProof.md)位于根目录 `legacy/`，已纳入冻结清单。本目录归档现行设计演进产生的 Markdown。历史命令只在对应版本执行，旧快照的通过记录不能用于签发现行结论。

## 10. 文档路径与验收基线迁移

2026-12-20 将理论文档移入 `docs/theory/`。调整前的独立副本对应 Git 树 `08a837be7d61ef22fddd071e277531399841e2d5`。目录迁移只改变详细设计第 10 节 R38 至 R41、R43 和 R44 的理论文档相对路径。其余 46 条需求指纹、38 个工作包判据及旧实验回执均未改写。

Table 10-1-1. 新旧基线分别适用的对象。

| 对象 | 迁移前 | 迁移后 |
| --- | --- | --- |
| 需求索引文件摘要 | `672bb19c082b14878cec1084ea928611d0113e54447caa3cc083ce3b02500925` | `f7ffede35249040567a70db5ef6332576b1904c579eb4944c0de92d8c946fc21` |
| 380 个受保护文件的基线 | `5646235970dc27bb77f21eccef8b205180aef7436cd5c9059061a76252bb350d` | `8637c359ad46743e0a0da7148418774ce7a19bfc457ef2c113abd9b1ff5ea8c3` |

文档迁移版使用右列的[冻结清单](../../tests/p7/p7-docs.lock.json)。旧报告沿用左列。只有需求索引在 380 项中改变。清单之外的 P7 重放程序同时调整了基线校验。[兼容记录](../../tests/p7/relocation.py)逐文件限定允许的新旧摘要对。作业车间重建原选题前的 401 项清单，并核对原始回执列明的扩展。选址重放只在旧版报告的其他字段完全匹配时恢复旧作用域。历史选型继续绑定旧的开发报告，不能将新生成的报告替换进去再沿用旧的选择身份。

在仓库根目录执行以下检查。第一条在文档迁移版核对该版本基线，第二条验证迁移范围及拒绝第三种摘要、错版本和预算改写的行为。重放原版本时使用该版的命令与输入。

```powershell
python -B -m checks.freeze --expect 8637c359ad46743e0a0da7148418774ce7a19bfc457ef2c113abd9b1ff5ea8c3
python -B -m unittest tests.test_p7_relocation
```

本次迁移的调度、选址和覆盖专项检查通过 37 项，最终副本的需求追踪、基线负例与调度归档检查通过 24 项。两组有重叠。选址原始评价结果与归档摘要一致，新调度冻结记录也已原样重放。这些检查不构成新版全量回归。

## 11. 固定决策开发基线

[原清单](../../tests/p7/p7-docs.lock.json)保留第 10 节右列的 380 个文件。新开发基线覆盖 389 个文件，未改动需求索引，旧验收结果仍限定于各自快照。

Table 11-1-1. 受保护清单的逐项变化。

| 范围 | 文件与原因 |
| --- | --- |
| 原有 3 项更新 | `.gitignore` 已由项目加入阅读器缓存目录，`examples/production/task.json` 与 `tests/test_production.py` 修正归档后七处来源并检查规则表 |
| 新增 5 个实现 | `core/semantics.py`、`formal/semantics.py`、`formal/ORProof/Semantics.lean`、`frontends/semantics.py`、`library/allocation/fixed.py` |
| 新增 4 个测试与数据 | `tests/test_semantics.py` 和 `examples/semantics` 中的 `production.json`、`expanded.json`、`knapsack.json` |
| 清单外的重放支持 | `tests/p7/unweighted.py` 固定新摘要，`tests/p7/relocation.py` 与 `tests/test_p7_relocation.py` 核对两次迁移，`tests/p7/p7-docs.lock.json` 保存上一版 |

以下命令适用于[固定决策首版](../../tests/p7/p7-fixed.lock.json)对应的干净副本。历史重放逐项检查新增文件与已改文件的摘要后才重建旧版身份，仍需核对原选题前的 401 项清单。未受许可的本地文件即使被 Git 忽略，仍会被冻结检查报告。

```powershell
python -B -m checks.freeze --expect 357aafea0ef978be1018db90b86544b0c54dbbfd67bda088fa649506e68c77e1
python -B -m unittest tests.test_p7_relocation
```

## 12. 情景增补与算法证明基线

在第 11 节的 389 个受保护文件上新增 5 项。[情景增补清单](../../tests/p7/p7-separation.lock.json)保护 394 个文件。原有 389 项逐项未变，需求索引未变。新增项为 `core/synthesis/separation.py`、`formal/ORProof/Separation.lean`、`formal/separation.py`、`frontends/separation.py` 和 `tests/test_separation.py`。

清单外的 `tests/p7/p7-fixed.lock.json` 保存上一版。`tests/p7/unweighted.py` 固定现行版本，`tests/p7/relocation.py` 与 `tests/test_p7_relocation.py` 逐项验证五个新增摘要、上版清单和历史重放。旧版结果只覆盖旧版。

```powershell
python -B -m checks.freeze --expect c13213786183c93941ae62f2fcfab0069a14505f0d0439f68cc17ada834b08a5
python -B -m unittest tests.test_p7_relocation
```

## 13. 仿射模型变换开发基线

[仿射变换清单](../../tests/p7/p7-map.lock.json)在第 12 节 394 项的基础上增加 7 项，更新其中 2 个文件以重放历史协同求解实验，需求索引保持不变。本次保护的 401 项与历史选题前的 401 项属于不同版本，必须核对清单摘要。

- `core/transforms/fixed.py`、`formal/ORProof/FixedMap.lean`、`formal/fixed_map.py` 和 `frontends/fixed_map.py` 实现生成、语义、核验及命令入口。
- `examples/semantics/complement.json`、`examples/semantics/relax.json` 和 `tests/test_fixed_map.py` 保存变换声明与正反例。
- `library/allocation/study.py` 和 `tests/test_portfolio.py` 修复第 11 节来源路径迁移导致的旧任务身份变化。仅对[原始报告](../../examples/portfolio/results.json)及已登记的模板版本重建旧来源，核对报告摘要、18 次任务、候选证据与汇总。新实验继续采用现行模板。
- 清单外的 `tests/p7/p7-separation.lock.json` 保存上一版。`tests/p7/unweighted.py` 固定现行摘要。`tests/p7/relocation.py` 与 `tests/test_p7_relocation.py` 按新增项逐一核对来源并重建历次基线。

```powershell
python -B -m checks.freeze --expect 0ec1b908a0a13c5bc0f0075f1c7202091a2ed80d471e054fcde967d649f9ac0d
python -B -m unittest tests.test_p7_relocation
```

## 14. 程序路径义务开发基线

[路径义务清单](../../tests/p7/p7-paths.lock.json)保护 413 项。相对第 13 节增加 12 项，修改 1 项。需求索引保持不变。

- `core/program/draft.py`、`formal/ORProof/Paths.lean`、`formal/path_goals.py`、`formal/obligations.py` 和 `frontends/obligations.py` 实现草稿定型、路径语义、目标生成、重验与报告。
- `examples/program/obligations/` 中的五个程序和一份输入、`tests/test_obligations.py` 用于验收。`frontends/program_text.py` 增加显式评分缺口的解析。常规执行入口继续拒绝未填的评分。
- 清单外的 `tests/p7/p7-map.lock.json` 保留旧版。`tests/p7/relocation.py` 逐项确认新增文件和解析器的两版摘要，`tests/p7/unweighted.py` 固定新摘要。旧报告的作用域不变。

```powershell
python -B -m checks.freeze --expect a6d78cd48aff26761df02f914a90cc9a3235c0e696919a2ece6f20d531e6da31
python -B -m unittest tests.test_p7_relocation
```

## 15. 保证驱动的比例搜索开发基线

[比例搜索清单](../../tests/p7/p7-gap.lock.json)保护 420 项。在第 14 节的基础上增加以下 7 项。413 项原有摘要和需求索引保持不变。

- `core/synthesis/gap.py` 生成研究动作，`formal/ORProof/Gap.lean` 核验界回传、阈值、扫描与比例，`formal/gap.py` 构造声明，`frontends/gap.py` 提供命令入口。
- `examples/gap/capacity.json`、`examples/gap/cover.json` 及 `tests/test_gap.py` 保存两类任务和正反例。
- 清单外的 `tests/p7/p7-paths.lock.json` 保存旧版。`tests/p7/unweighted.py` 固定现行摘要。`tests/p7/relocation.py` 核对每个新增项的摘要后重建第 14 节清单。历史报告绑定各自的源码版本。

```powershell
python -B -m checks.freeze --expect 02e57b071311a116a2ee67d0d73659dcf9d510ec0983ef8664740b0ddfe6ca2c
python -B -m unittest tests.test_p7_relocation
```

## 16. 可恢复研究会话开发基线

[研究会话清单](../../tests/p7/p7-session.lock.json)保护 425 项。新增 5 项，更新 3 个实现文件，其余 417 项摘要及需求索引不变。

- `core/synthesis/progress.py` 复用按顺序核对过的规则尝试，`core/verified_journal.py` 核对事件及末尾检查点，`frontends/gap_session.py` 实现比例研究会话。
- `examples/agent/gap.py` 是仅用 JSON Lines 的客户端。`tests/test_gap_session.py` 在两个问题上比较进程重启前后与连续运行的结果。
- `frontends/agent.py` 增加宿主选项，`core/synthesis/gap.py` 共享补丁编译和规则重验入口，`formal/gap.py` 允许对宿主重建的搜索记录做独立核验。
- 清单外的 `tests/p7/p7-gap.lock.json` 保留旧版。`tests/p7/unweighted.py` 固定新摘要。`tests/p7/relocation.py` 核对新增项和三组新旧摘要后重建第 15 节清单。历史报告仍使用原版本。

```powershell
python -B -m checks.freeze --expect 535400a7dc6024f9ad4553dfec3c591d31e1c2f8440bdd48f1c6e6e9b4a35b5c
python -B -m unittest tests.test_p7_relocation
```

## 17. 算法与证明对照实验开发基线

[算法对照清单](../../tests/p7/p7-ablation.lock.json)保护 430 项。新增 5 项，更新 2 个实现文件，其余 423 项及需求索引不变。

- `core/synthesis/ablation.py` 与 `library/gap_methods.json` 定义统一控制程序及可检索方法。`formal/gap_trial.py` 在独立进程核验，`frontends/gap_ablation.py` 配对和重放，`tests/test_gap_ablation.py` 核对开关、成本和证明声明。
- `core/synthesis/gap.py` 支持逐路线重算和观测，`formal/gap.py` 区分生成声明和核验用时。
- `tests/p7/relocation.py` 按新增项及两组修订摘要重建第 16 节清单，与原件逐项比对。旧报告的身份不变。

```powershell
python -B -m checks.freeze --expect 91f5a746014fd27e3288c03c2f942e6762aaa1d642ba2417c961ede12b746115
python -B -m unittest tests.test_p7_relocation
```

## 18. 自动重构对照开发基线

[重构对照清单](../../tests/p7/p7-reformulation.lock.json)保护 433 项。新增 3 项，修改 6 个实现文件，其余 424 项摘要和需求索引不变。

- `core/synthesis/reformulation.py` 生成收紧区间和可逆坐标变换。`formal/ORProof/Reformulation.lean` 证明受限问题的最优性回传。`tests/test_gap_reformulation.py` 核验两组对照、整数除法、无解及错误的费用和逆映射。
- `core/synthesis/gap.py` 和 `formal/gap.py` 在原比例目标下使用重构证明。`core/transforms/fixed.py` 提供分段观测。`core/synthesis/ablation.py`、`formal/gap_trial.py`、`frontends/gap_ablation.py` 增加独立的开关、计量和配对。
- `tests/p7/relocation.py` 按新增项和六组修订摘要恢复第 17 节清单。旧实验仍须在其原始实现下重放。

```powershell
python -B -m checks.freeze --expect cc0cff487461fd408ac9bb5904e13d8fb0e1d9800762582505d30805a1b9d76a
python -B -m unittest tests.test_p7_relocation
```

## 19. 合成决策事件开发基线

[合成决策清单](../../tests/p7/p7-dispatch.lock.json)保护 440 项。新增 7 项，更新 1 个费用流实现文件，其他 432 项及需求索引不变。

- `core/decision.py` 按可信输入前缀重放事件。`library/allocation/dispatch.py`、`frontends/dispatch.py` 和 `examples/production/events.json` 提供合成宿主、命令和事件。
- `formal/ORProof/Dispatch.lean`、`formal/dispatch.py` 核验采用及回退条件。`tests/test_dispatch.py` 检查回放、权限、并发和错误采用。
- `library/allocation/model.py` 将超出参考量的已执行部分锁在变动费用弧上。`tests/p7/relocation.py` 按新增项和修订摘要重建第 18 节清单。

```powershell
python -B -m checks.freeze --expect 624600662fe8eb57db74188d3212347497a3d56908afc9c3eec8e502c13ac000
python -B -m unittest tests.test_p7_relocation
```

## 20. 多种子规模实验开发基线

[规模实验清单](../../tests/p7/p7-replication.lock.json)保护 444 项。新增 4 项，修订 3 项，其他 437 项及需求索引不变。

- `library/allocation/replication.py`、`examples/portfolio/repeated.json` 和 `examples/portfolio/repeated-results.json` 保存分级实验实现、计划与原始记录。`tests/test_replication.py` 核对配对、计量和重放。
- `frontends/cooperate.py` 新增计划核对与重放入口。`library/allocation/trial.py` 记录实际执行的操作。`library/allocation/portfolio.py` 绑定运行身份并在重验证据时复用当前模型。
- `tests/p7/relocation.py` 按新增项和修订摘要重建第 19 节清单。此前的单次实验继续用原格式重放。

```powershell
python -B -m checks.freeze --expect f0d88b8dc63d0f74e853ed42d5b45e0fc9ad74bf90c3a0807f7a0688156ad0c3
python -B -m unittest tests.test_p7_relocation
```

## 21. 有界整数 MPS 输入基线

[MPS 输入清单](../../tests/p7/p7-mps.lock.json)保护 450 项。新增 6 项，修订 1 项。此前的 443 项及需求索引保持不变。

- `core/mps.py`、`formal/mps.py` 和 `formal/ORProof/Mps.lean` 实现双路输入核对、给定解核验与回执生成。`core/semantics.py` 共享带类型模型构造，并区分给定解与穷举的输入预算。
- `frontends/mps.py`、`examples/miplib/p0033.json` 和 `tests/test_mps.py` 提供入口、外部实例登记和验收用例。原始数据从官方归档单独取得，重放时核对压缩前后两个摘要。
- `tests/p7/relocation.py` 从现行清单恢复第 20 节清单，检查新增项与修改项的内容。

```powershell
python -B -m checks.freeze --expect 688a54337c010a943bbe8e0b008f2d913190fae36e3224c72d12a5d6bb08c71a
python -B -m unittest tests.test_p7_relocation
```

## 22. 非穷举仿射变换开发基线

[仿射变换清单](../../tests/p7/p7-symbolic.lock.json)保护 456 项。新增 6 项，修订 1 项，其余 449 项及需求索引保持不变。

- `core/transforms/fixed.py` 共享映射声明和目标重建。`core/transforms/symbolic.py` 检查坐标、区间、乘子和费用。
- `formal/ORProof/SymbolicMap.lean`、`formal/symbolic_map.py` 核验变换和上下界。`frontends/symbolic_map.py` 提供证明与重放入口。
- `examples/miplib/p0033-map.json` 保存未受信任的求解候选与乘子，`tests/test_symbolic_map.py` 覆盖给定点、仅有界、删行和绕过宿主检查的负例。`tests/p7/relocation.py` 检查增量并恢复第 21 节清单。

```powershell
python -B -m checks.freeze --expect c4a76a231ffb2791945d3416bb9d9b59b1eebff1b825198a9fc463b34f022fec
python -B -m unittest tests.test_p7_relocation
```

## 23. 保证驱动的整数分支基线

[整数分支清单](../../tests/p7/p7-branch.lock.json)保护 463 项。新增 7 项，原有 456 项及需求索引不变。

- `core/synthesis/branch_bound.py` 反推所需界，按分支动作生成子区间与待证目标。`formal/ORProof/BranchBound.lean` 和 `formal/branch_bound.py` 证明区间覆盖、界合成和原目标。
- `frontends/branch_bound.py` 提供执行、重放与延续入口。`examples/miplib/p0033-branch.json` 和 `examples/miplib/p0033-tree.json` 保存动作请求与回执。原始文件仍按第 21 节独立获取。
- `tests/test_branch_bound.py` 包含预算、覆盖与证据替换负例。`tests/p7/relocation.py` 检查新增项并恢复第 22 节清单。

```powershell
python -B -m checks.freeze --expect 2d102a9249691984e9f24f8e3bde115f866ce0a662e499d210d30d3b1a3fcd50
python -B -m unittest tests.test_p7_relocation
```

## 24. 分支增量核验开发基线

[分支增量核验清单](../../tests/p7/p7-review.lock.json)保护 467 项。新增 4 项，修订 5 项。此前的 458 项及需求索引保持不变。

- `formal/branch_cache.py`、`frontends/branch_review.py`、`examples/miplib/p0033-review.jsonl` 和 `tests/test_branch_review.py` 分别保存会话内证明复用、逐行审查入口、四次变更及重验测试。
- `core/synthesis/branch_bound.py` 接受左右乘子候选。`formal/branch_bound.py` 和 `formal/symbolic_map.py` 登记声明组及依赖。`formal/kernel.py` 为临时模块设置独立导入目录。`frontends/branch_bound.py` 可按指定的叶节点规则完整重放。
- `tests/p7/relocation.py` 按变更清单恢复第 23 节版本，旧版分支证明树继续按原始声明核对。

```powershell
python -B -m checks.freeze --expect 5deca7c9b8b549de0d5c1d98d878320468527ea5ab533b78140be9b40d457eab
python -B -m unittest tests.test_p7_relocation
```

## 25. 固定契约下的分支修复基线

[固定契约修复清单](../../tests/p7/p7-agent.lock.json)保护 472 项。新增 5 项。此前的 467 项及需求索引保持不变。

- `core/synthesis/branch_policy.py` 和 `frontends/branch_agent.py` 分别定义叶节点权限和持久化修订协议。
- `examples/miplib/p0033-policy.json`、`examples/agent/branch.py` 和 `tests/test_branch_agent.py` 分别保存示例契约、独立客户端和修复与恢复测试。
- `tests/p7/relocation.py` 逐项核对新增文件后恢复第 24 节的清单，旧回执仍使用原来的数学身份。

```powershell
python -B -m checks.freeze --expect d34989aefa74817b4504c03838465e061d748509d5e96a7b4053bd35f6b85cce
python -B -m unittest tests.test_p7_relocation
```

## 26. 自主分支搜索开发基线

[自主分支搜索清单](../../tests/p7/p7-trial.lock.json)保护 479 项。新增 7 项，修订 1 项。此前的 471 项及需求索引保持不变。

- `core/synthesis/branch_search.py`、`frontends/branch_trial.py` 和 `tests/test_branch_trial.py` 保存选择规则、登记与重放入口及对照验收。
- `examples/agent/` 新增 `fork.mps`、`fork-proposal.json`、`fork-trial.json` 和 `p0033-trial.json`。两题从空树开始。
- `core/backends/discrete.py` 增加局部的求解调用记录。`tests/p7/relocation.py` 核对新旧摘要，按变更清单还原第 25 节基线。

```powershell
python -B -m checks.freeze --expect eaea7079aa5fb7258d9ef5051e07e56eaa79a29d04519c4a3346e6e392d87920
python -B -m unittest tests.test_p7_relocation
```

## 27. 局部取等条件开发基线

[局部取等条件清单](../../tests/p7/p7-face.lock.json)保护 484 项。新增 5 项。此前的 479 项及需求索引保持不变。

- `core/synthesis/face.py` 推导并复核局部等式。`formal/ORProof/Face.lean` 和 `formal/face.py` 分别保存一般定理和按证据生成的条件命题。
- `frontends/face_trial.py` 独立登记第三组策略，在重放时对照前两组。`tests/test_face.py` 覆盖列置换、反向费用、退化系统、过期证据和两种方向的搜索。
- `tests/p7/relocation.py` 核对新增文件后还原第 26 节清单。原有两组对照的登记、选择器和证明保持原身份。

```powershell
python -B -m checks.freeze --expect 101f1d5cf4d420f69d3a715a9f3990bea7fb9ee0bc69c3f81185c70f32f14a58
python -B -m unittest tests.test_p7_relocation
```

## 28. 叶节点与坐标证明的对应基线

[坐标证明版本](../../tests/p7/p7-face-link.lock.json)保护 488 项。新增 4 项。此前的 484 项及需求索引保持不变。

- `formal/ORProof/FaceLink.lean` 定义有理松弛、分支路径、乘子和费用取等。`formal/face_link.py` 在已有两个模块的基础上构造一致性声明。
- `frontends/face_link.py` 重放已有研究记录，另行签发对应回执。`tests/test_face_link.py` 验收根节点、修复后的子节点和绕过宿主检查的错误输入。
- `tests/p7/relocation.py` 核对新增文件后恢复第 27 节清单。此前三组实验的输入、代码和登记不变。

```powershell
python -B -m checks.freeze --expect 3a51e75a1a09975a7a4a3d6082e60d0bab26e96470a951b7a244c9cd2d768760
python -B -m unittest tests.test_p7_relocation
```

## 29. 分支方法复用基线

[分支方法版本](../../tests/p7/p7-methods.lock.json)保护 493 项。新增 5 项，保留[上一版 488 项的清单](../../tests/p7/p7-face-link.lock.json)。前一版清单内所有文件的摘要不变。

- `core/method_runs.py` 合并类型化目录，记录实例依赖和变更影响。
- `library/branch_methods.json` 分别登记研究方法、定理和算法。`core/synthesis/branch_methods.py` 检索并生成待证子目标。
- `frontends/branch_methods.py` 接入实时选择与历史研究重放。`tests/test_branch_methods.py` 检查前提、权限、撤销、历史重放和失败记录。
- `tests/p7/relocation.py` 核对新增项后还原上版。原行组合目录、切分规则与既有三组实验登记保持不变。

```powershell
python -B -m checks.freeze --expect 95010b6355b553d6cf8ad19761958a915277cc3d9128af99bb5e41c89be81f15
python -B -m unittest tests.test_p7_relocation
```

## 30. 严格整数界基线

[严格整数界清单](../../tests/p7/p7-strict.lock.json)保护 498 项。[此前 493 项](../../tests/p7/p7-methods.lock.json)的摘要保持不变。增加 [Lean 推论](../../formal/ORProof/StrictBound.lean)、[整数界计算](../../core/synthesis/strict_bound.py)、[合成证明](../../formal/strict_bound.py)、[研究入口](../../frontends/strict_bound.py)和[正反例](../../tests/test_strict_bound.py)。[迁移检查](../../tests/test_p7_relocation.py)先核对新增路径和摘要，再还原旧清单。下列命令在同版干净副本中运行。

```powershell
python -B -m checks.freeze --expect 33e575d8f4ae272d63da72946fc21dfea0afc03eee70b020043185443fee24ef
python -B -m unittest tests.test_p7_relocation
```

两份开发输入在原有第三组登记上增加独立的第四组。[运行说明](../guides/commands.md#259-在切分前核验严格整数界)从本地输入重新登记、运行和比较。[结果台账](../development-status.md#12-已有案例与适用范围)保留失败和未改善结论。

Table 30-1-1. 本轮第四组的逻辑标识。摘要按各自的登记与报告模式计算，包含计时的报告在新运行中会变化。

| 输入 | 对象 | 标识 |
| --- | --- | --- |
| 两变量 | 登记 | `e53892f3a7c31039082a32d92100a7600233b54f85918c9949d2d656171b6143` |
| 两变量 | 报告 | `c4c9799cffc9733cd3eaa673b8d4f0621cd527b5dc8b7fe6f19b5c8cbeeeb838` |
| p0033 | 登记 | `aa56ef8e41239eccdb7fa22acc5593b3f0fd97e12982603140c48ee9f92d0a09` |
| p0033 | 报告 | `f22e0097828e492176f6823bd1f2056e09b05228ac4eba5727b4e48c5caae3b7` |

本地重放包 `strict-replay.zip` 的 SHA-256 为 `f004a5b926352de24700148d1da141f5383bb343985d5fc2023755cc8f327934`。包内 `forced` 和 `strict` 分别存放第三、四组的登记、报告和标识。使用 `replay` 时分别取 `strict/<case>-reg.json`、`strict/<case>-result.json` 和 `forced/<case>-result.json`。对应标识分别取第四组的 `-pin.txt`、`-digest.txt` 和第三组的 `-digest.txt`。原始 MPS 输入由调用方另行提供。包不随源码分发。

## 31. 统一任务入口基线

[统一任务清单](../../tests/p7/p7-tasks.lock.json)保护 514 项。[此前 498 项](../../tests/p7/p7-strict.lock.json)的摘要保持不变。新增 16 项，包括统一装配、任务命令、有限列置换、Lean 实例核验、引理目录、测试和[十份输入](../../examples/tasks/)。可在同一干净版本逐级恢复严格整数界与分支方法清单。每个新增项缺失或摘要变化时，历史还原均须拒绝。

```powershell
python -B -m checks.freeze --expect 0ac3d621d052eb391fb7476f02612755b5b3d63d70f8253a104959f3f6852403
python -B -m unittest tests.test_p7_relocation tests.test_revision
```

这是开发源码基线。[两题报告](../guides/commands.md#260-编译修订和重放统一任务)重复使用开发样本，不能替代 M1 全部验收、P7-04 未见题或业务审批。

本地重放包 `task-replay.zip` 的 SHA-256 为 `80a427515d34928263492076d1905dbc65da6fbc46c367f90d16f3d020b3506e`。包中同名 `.json` 与 `.digest` 分别为报告与独立保存的标识，`transfer.json` 为列置换核对结果。报告需配合上述源码版本的任务声明和工具链重放。核对从外部取得的包时先用此处登记的摘要检查整包，不能只比对包内的文件。

## 32. 共同排程与扩展语义基线

[共同排程清单](../../tests/p7/p7-scopes.lock.json)保护 539 项。在[统一任务清单](../../tests/p7/p7-tasks.lock.json)上新增 25 项，修改任务编译器和命令入口。还原时先核对所有新增项和两处修改的摘要，再恢复前一版摘要。任何缺件或未登记的改动都使还原失败。

```powershell
python -B -m checks.freeze --expect aa7e47b2d8f5192e82cf3a1022c39346408efccf1af72b707fcfb1a0b4c8d201
python -B -m unittest tests.test_p7_relocation tests.test_fixed_binding tests.test_scopes
```

该清单记录开发版本。共同排程只核验合成情景，七类扩展只检查指定语义，均不代表通过里程碑验收。

## 33. 从源输入核验实例命题的基线

[源输入清单](../../tests/p7/p7-inputs.lock.json)保护 543 项。在[此前的 539 项](../../tests/p7/p7-scopes.lock.json)上新增两份 Lean 语义与两份回执生成器，修改八个接入和测试文件。还原历史清单前逐项检查新增和修改文件，缺失或摘要不符均拒绝。旧报告使用原版本重放，新报告记录源输入的核验范围。

```powershell
python -B -m checks.freeze --expect eb05ffd63bf07e9b2ff551999afc0cc6fea098c23a027f5a4eeb65882a5f74a0
python -B -m unittest tests.test_p7_relocation tests.test_revision tests.test_fixed_binding
```

**回执版本差异。** 两期排程早期的有解报告生成于向量核验接入前。新版实例回执增加了 `decision.source_check` 字段，即使在投影任务中该值为空，仍会改变内层与外层标识。用本节的 543 项版本读取这份旧报告，预期在 `/proof` 返回 `E_EVIDENCE`。在独立副本中使用生成时的 `formal/revision.py`（Git `2443f8e`）可重放两份早期报告并恢复原摘要。对照期间保留了旧报告原件。正式验收仍须核对程序执行、宿主权限、外部输入及跨环境重放。

## 34. 局部引理与增量重验基线

[局部引理清单](../../tests/p7/p7-local.lock.json)保护 547 项。相对[源输入清单](../../tests/p7/p7-inputs.lock.json)新增依赖图、局部引理生成器、核验会话和测试，修改四个接入与回归文件。逐项核对新增和修改文件后，才能恢复原清单。

```powershell
python -B -m checks.freeze --expect 49eacb56e619eae36f3a376382f2b4bdd915ebea7fcc9deef93a3bc48d4d2529
python -B -m unittest tests.test_p7_relocation tests.test_revision tests.test_local_proofs
```

同一修订的数学结果须能在禁用缓存的独立进程中重放。已验证局部引理不代表程序族或运行实现已核验。历史回执按[此前基线](../../tests/p7/p7-inputs.lock.json)及其生成器版本重放，不能直接替代新报告。

## 35. 受限核验入口基线

[受限核验清单](../../tests/p7/p7-guard.lock.json)保护 555 项。相对[局部引理清单](../../tests/p7/p7-local.lock.json)新增准入、进程限制、Lean 调用、宿主与子进程、示例授权和两组测试共八项。统一任务与 Lean 核验两个入口接入冷重放及隔离通道。逐项核对变更后可复原旧清单。

```powershell
python -B -m checks.freeze --expect 2e1bc13d05c01805b20adcccaf666e5f1140bee1d4ee1eda85b5afa7b41336ab
python -B -m unittest tests.test_p7_relocation tests.test_guarded
```

Windows 仅运行可移植检查。复核两个 Linux 子进程和脱敏回执时按[受限核验](../guides/commands.md#263-在受限环境中核验实例)运行全部测试。旧版报告保留原环境和摘要。

## 36. 量纲检查与 M1 核验清单

[量纲检查清单](../../tests/p7/p7-dimensions.lock.json)保护 560 项。从[受限核验清单](../../tests/p7/p7-guard.lock.json)增加量纲推导、M1 复核命令、用例登记和两组回归，更新统一任务、向量模型与证明生成器。归档回执不含新增的单位检查，不能作为当前版本的证明。

```powershell
python -B -m checks.freeze --expect 4712a857ba6868d18b5114104c9bdd0c8a61c739398c34392a79f0b29ce447c1
python -B -m unittest tests.test_p7_relocation tests.test_dimensions tests.test_m1
```

[复核命令](../guides/commands.md#264-汇总-m1-核验记录)同时绑定候选源码、附加文件和文档版本。两组测试回执必须属于同一版本。

## 37. F0 回执与分模块回归

[分模块回归清单](../../tests/p7/p7-regression.lock.json)保护 562 项。提交 `5d2ff44` 的 [F0 正例](../../legacy/f0/5d2ff44/prefix.json)和[反例](../../legacy/f0/5d2ff44/broken.json)在历史源码上均可原样重放。后来 `kernel.py` 增加模块加载路径和隔离执行接口。提交 `f64db8a` 在 Windows 上重放两例时，只有 `sources.kernel.py` 摘要不同。旧版的 52 个原型测试和 6 个 F0 测试均通过，回执比对失败。该结果保留在旧版本。

当前[正例](../../formal/reports/prefix.json)和[反例](../../formal/reports/broken.json)由现行工具链重新生成。回归仍比较所有字段，核对[迁移记录](../../tests/test_p7_relocation.py)时检查旧清单可完整还原。运行方法见[开发状态](../development-status.md)。

```powershell
python -B -m checks.freeze --expect 32b977ade6074d0f2551be201111d6985d758739099503c03ac2b65971e9d8b6
python -B -m unittest tests.test_p7_relocation tests.test_traceability
```

## 38. 受限核验异常停机

[异常停机清单](../../tests/p7/p7-stop.lock.json)保护 563 项。对照[分模块回归清单](../../tests/p7/p7-regression.lock.json)，增加[宿主状态](../../core/guard_state.py)，修改 Lean 入口、受限宿主、三组测试和 M1 清单。旧回执未覆盖跨进程停机，保留原版本。复核现行能力时使用[受限环境](../guides/commands.md#263-在受限环境中核验实例)和[同版本回执](../guides/commands.md#264-汇总-m1-核验记录)。

```powershell
python -B -m checks.freeze --expect 064716c170e541234854486205f2359146f9355f68db290e6de3635656de39f9
python -B -m unittest tests.test_p7_relocation tests.test_guarded tests.test_m1
```

## 39. 嵌套循环与回溯证明

[嵌套循环清单](../../tests/p7/p7-frames.lock.json)保护 565 项。相对[异常停机清单](../../tests/p7/p7-stop.lock.json)增加[表格任务](../../examples/tasks/pack-table.json)和[循环测试](../../tests/test_loop_frames.py)。更新依赖图、局部证明生成器及核验器、动态规划程序、背包定理、表格核验器和反例。旧版报告保留原有局部引理键。新版需要重新生成报告和独立核验摘要，详见[背包案例](../examples/knapsack.md#3-核对嵌套循环与回溯记录)。

```powershell
python -B -m checks.freeze --expect 52dbc0001328b2e52a17402877df11883929cb476cb1a287bf2a253b7c82f0f0
python -B -m unittest tests.test_p7_relocation tests.test_loop_frames tests.test_local_proofs tests.test_knapsack_proof tests.test_cost
```

## 40. M1 完整回归对照与历史调度轨迹

[M1 复核清单](../../tests/p7/p7-m1-review.lock.json)与[嵌套循环清单](../../tests/p7/p7-frames.lock.json)都保护 565 项。变更仅涉及受保护的 [M1 核验器](../../checks/m1.py)与[核验测试](../../tests/test_m1.py)。[汇总命令](../guides/commands.md#264-汇总-m1-核验记录)可独立验证回归文件摘要并核对三组用例。

[历史调度重放](../../tests/p7/jsp_replay.py)另登记五个测试扩展的版本变化。解释器清单包含新加入的 `program/draft.py` 与 `analysis/scopes.py`。对初始试验、修订、[选型与留出评价](../../tests/p7/jsp_audit.py)的四份历史报告，逐项核对新增文件及原解释器摘要，使用新运行的完整轨迹重算旧绑定、轨迹摘要和选路记录。三角形控制组另核验取整与对偶程序的绑定。当前记录和历史记录分开保留，`trace_binding` 给出对应关系。解释器版本不同或第三处源码变化均拒绝投影。历史选择和事后重测仍属公开样本。

```powershell
python -B -m checks.freeze --expect 68edbdb99c0d894b464bb0c6b048d8131516e8342e867a810053b44c731da665
python -B -m unittest tests.test_m1 tests.test_p7_relocation tests.test_p7_jsp_replay
```

## 41. 表格循环与逐次写入

[表格循环清单](../../tests/p7/p7-table.lock.json)保护 567 项。从 [M1 复核清单](../../tests/p7/p7-m1-review.lock.json)增加[逐行更新语义](../../formal/ORProof/TableLoop.lean)和[背包循环证明](../../formal/ORProof/KnapsackLoop.lean)，更新[核验器](../../library/knapsack.py)与[测试](../../tests/test_knapsack_proof.py)。[回溯检查](../../tests/test_p7_relocation.py)逐项验证新增文件和修改后的摘要，再恢复原清单。两版测试报告须分别核验。

```powershell
python -B -m checks.freeze --expect e30ba51db4b1b2606266608466f7900a4b84f90a3c7e557435a6bf4a7a304241
python -B -m unittest tests.test_p7_relocation tests.test_knapsack_proof
```

## 42. 结构化程序的全输入证明

[结构化程序清单](../../tests/p7/p7-structured.lock.json)保护 572 项。在[表格循环清单](../../tests/p7/p7-table.lock.json)基础上增加[结构化语义](../../formal/ORProof/Structured.lean)、[程序定义](../../formal/ORProof/TableProgram.lean)、[证明](../../formal/ORProof/TableCorrect.lean)、[控制流提取](../../formal/structured.py)和[程序核验](../../library/table_program.py)，另修改[比较入口](../../library/knapsack.py)与[回归测试](../../tests/test_knapsack_proof.py)。[迁移测试](../../tests/test_p7_relocation.py)检查五项新增与两项修改，恢复前一版并逐项核对。旧实例证书不含相同的程序证明依赖。

```powershell
python -B -m checks.freeze --expect ac433c040e8d87eac7343933e8340dc43cc1bbd2b83f7aab1dfa4f0c2571fdf3
python -B -m unittest tests.test_p7_relocation tests.test_knapsack_proof
```

## 43. 源文与结构化程序的核对

[源文清单](../../tests/p7/p7-surface.lock.json)保护 575 项。在[结构化程序清单](../../tests/p7/p7-structured.lock.json)上增加[源文识别](../../formal/ORProof/SourceWitness.lean)、[带类型的表格语法](../../formal/ORProof/TableSource.lean)及[原文和歧义测试](../../tests/test_source_program.py)，修改[比较入口](../../library/knapsack.py)和[证明生成与导出](../../library/table_program.py)。[迁移测试](../../tests/test_p7_relocation.py)逐项恢复上一版清单。旧证书不包含源文核验的依赖。

```powershell
python -B -m checks.freeze --expect 50e1e557fd847c5a0dd92f007fce8ff52b1070eb38722096e67b1394586ae76a
python -B -m unittest tests.test_p7_relocation tests.test_source_program tests.test_knapsack_proof
```

## 44. 局部引理的可达状态前提

[循环头清单](../../tests/p7/p7-cut.lock.json)保护 580 项。在[源文清单](../../tests/p7/p7-surface.lock.json)上增加[循环头语义](../../formal/ORProof/Head.lean)、[回溯投影](../../formal/ORProof/TableCut.lean)、[整组核验](../../formal/cutpoints.py)、[表格适配器](../../library/table_cuts.py)和[引理登记](../../library/table_lemmas.json)。更新表格任务、回溯循环体、局部生成与核验及反例测试。原命题和新增前提的命题分开记录。旧回执按其原版本重放。

```powershell
python -B -m checks.freeze --expect 234daa3bc247adc6866c42dfe6439f26e7002572b730c2dcac99ba31713a48c9
python -B -m unittest tests.test_p7_relocation tests.test_loop_frames tests.test_local_proofs
```

## 45. 单次执行的事件与数学结果

[执行清单](../../tests/p7/p7-monitor.lock.json)保护 587 项。在[循环头清单](../../tests/p7/p7-cut.lock.json)上增加[执行语义](../../formal/ORProof/Monitor.lean)、[扫描定理](../../formal/ORProof/Scan.lean)、[事件编码](../../formal/monitored.py)、[证明适配器](../../library/pack_trace.py)、[扫描程序](../../examples/program/pack_scan.orp)、[任务](../../examples/tasks/pack-scan.json)和[正反例测试](../../tests/test_monitor.py)。更新结构化提取器、统一任务和实例核验器。早期报告未核对完整事件序列，不能追授执行证明。

```powershell
python -B -m checks.freeze --expect c525afcbd027bdc8383788f15f27a8f71a63e7424a77924f8037bc20b3000c11
python -B -m unittest tests.test_p7_relocation tests.test_monitor tests.test_loop_frames
```

## 46. 三类算法修改的核验对照

[修改对照清单](../../tests/p7/p7-changes.lock.json)保护 601 项。在[执行清单](../../tests/p7/p7-monitor.lock.json)上增加[对照入口](../../checks/m2.py)、[路径与复用检查](../../formal/changes.py)、[测试](../../tests/test_m2.py)和 11 份程序、任务与配置。调整实例核验器，允许对每条路径分别检查决策，同一修订的局部命题只核验一次。旧报告不包含完整修改对照。

```powershell
python -B -m checks.freeze --expect 13fd764ec6d81761ee98703ccf4a0d4bcf209270b77e78ed468a4c67b54516bd
python -B -m unittest tests.test_p7_relocation tests.test_m2
```

## 47. 搜索前沿的局部义务与区域核验

[前沿清单](../../tests/p7/p7-frontier.lock.json)保护 605 项。在[修改对照清单](../../tests/p7/p7-changes.lock.json)上增加[Lean 搜索规则](../../formal/ORProof/Frontier.lean)、[前沿局部义务](../../formal/frontier.py)、[区域核验](../../formal/box_trace.py)和[正反例](../../tests/test_frontier.py)。更新循环写集合、局部生成与核验、实例核验和 M2 对照。`b1be759` 的对照报告在原清单下独立重放一致，摘要为 `290d089ba4b9c5af89779e6536e332c96c7f18efc00331a35028ae76919a6c59`。该版本未生成前沿局部证明。

```powershell
python -B -m checks.freeze --expect cbef878083a084e92a2c2669528d04f0715d7b438c8bcf3661a5f43262ba0162
python -B -m unittest tests.test_p7_relocation tests.test_frontier tests.test_box_search
```

## 48. 限额队列与暂停界

[限额队列清单](../../tests/p7/p7-queue.lock.json)保护 610 项。在[前沿清单](../../tests/p7/p7-frontier.lock.json)上增加[队列语义](../../formal/ORProof/Queue.lean)、[实例证明](../../formal/queue_proof.py)、[限额契约](../../examples/contracts/search-100.json)、[任务](../../examples/tasks/pack-pause.json)和[反例](../../tests/test_queue.py)。更新区域核验、修订核验与任务重放。`7678a57` 的三类修改对照摘要为 `862fb618eb2300af262908c976b796876ba0b3789b08666da6065b42e548d633`。旧版对照只核对完整解的区域前提，没有限额执行定理。

```powershell
python -B -m checks.freeze --expect 47fddf2cfcd4a47712ee07ba490b20211b86fc4b14c21552d4425815b448bfa8
python -B -m unittest tests.test_p7_relocation tests.test_queue tests.test_frontier
```

## 49. 队列保持定理与中间区域核验

[保持定理清单](../../tests/p7/p7-sound.lock.json)保护 616 项。在[限额队列清单](../../tests/p7/p7-queue.lock.json)上增加[队列保持定理](../../formal/ORProof/QueueSound.lean)和[净流量任务](../../examples/tasks/net-flow.json)的五份输入。更新[证明生成器](../../formal/queue_proof.py)和[中间标注反例](../../tests/test_queue.py)。`750eee3` 的背包暂停报告摘要为 `5c4569b55cf94ff037aff3b90d711c9f26e4d6aba6af8b0095f78ca6267fc154`。当时仅从终态枚举核对覆盖，旧报告不包含跨步保持证明。

```powershell
python -B -m checks.freeze --expect 5907a403af9e029915b922f0895f1698cf83d5d491dbe0480f7c27bb057ccb40
python -B -m unittest tests.test_p7_relocation tests.test_queue tests.test_frontier
```

## 50. 区间标注与大域核验

[区间清单](../../tests/p7/p7-enclosure.lock.json)保护 621 项。在[保持定理清单](../../tests/p7/p7-sound.lock.json)上增加[区间定理](../../formal/ORProof/Enclosure.lean)、[表达式翻译](../../formal/enclosure.py)和[二十件物品任务](../../examples/tasks/pack-interval.json)的三份输入。更新点函数、队列证明和反例。`3c3b468` 的净流量任务摘要为 `6a40f9a221f2345d589a0b8f3c75b665cef65240a146d398c97e370ac9eb501b`，该版仍按点枚举核对中间区域。

```powershell
python -B -m checks.freeze --expect 02f7b60a9bc8583a2201f2fe4f5a847660087f32c6bac8381e911703d3337e54
python -B -m unittest tests.test_p7_relocation tests.test_queue tests.test_frontier
```

## 51. 队列策略与最小安全阈值

[策略清单](../../tests/p7/p7-policy.lock.json)保护 629 项。在[区间清单](../../tests/p7/p7-enclosure.lock.json)上增加[区域形状](../../formal/ORProof/BoxPolicy.lean)、[策略执行](../../formal/ORProof/Policy.lean)、[前缀唯一性](../../formal/ORProof/PolicyTotal.lean)、[阈值证明](../../formal/ORProof/PolicyThreshold.lean)和[同预算对照](../examples/knapsack.md#12-同一预算下调整暂停阈值)的四份输入。更新队列证明生成与测试。`fb7f912` 的二十件物品任务报告摘要为 `9bb613654f75a102ca9b671b1c2f34cf7ff3c29befcc87dba2d3ce6a95c5c09a`，当时尚无策略族的退出定理。

```powershell
python -B -m checks.freeze --expect a56228b22171d14aa27420d9f6ec1f66bcf8bd31ea268270928e2c53dfdda653
python -B -m unittest tests.test_p7_relocation tests.test_queue tests.test_frontier
```

## 52. 统一任务和 Agent 的输入限额

[输入限额清单](../../tests/p7/p7-wire.lock.json)保护 631 项。在[策略清单](../../tests/p7/p7-policy.lock.json)上增加[输入检查](../../core/wire.py)与[边界测试](../../tests/test_wire.py)。同步调整 Agent、受限准入、任务装配、程序解析及 M1 复核清单。策略版本 `3ada085` 的 81 项专项测试与三份任务重放仅对应上一版。完整回归和独立复核须按版本另行确认。

```powershell
python -B -m checks.freeze --expect 420bad2dca7fa151b57511577cebb644f9fabd97f47ba7214c403af0a186eab5
python -B -m unittest tests.test_p7_relocation tests.test_wire tests.test_agent tests.test_guarded tests.test_m1
```

## 53. 统一公理审查与退出结论绑定

[公理清单](../../tests/p7/p7-audit.lock.json)保护 632 项。在[输入限额清单](../../tests/p7/p7-wire.lock.json)上增加[公理审查测试](../../tests/test_audit.py)，同步核验内核、分支缓存、受限宿主、工作进程和 M1 用例清单。两份 F0 报告只更新了核验器源码摘要。运输案例使用相同的审计函数，仍按 P7 附加用例管理。

```powershell
python -B -m checks.freeze --expect 062aeb9a489c45e8c418c29ffa7b83b6fb4429f6d9d200f03a4d3713e3fb1fb0
python -B -m unittest tests.test_p7_relocation tests.test_audit tests.test_m1 tests.test_guarded
```

## 54. 依赖撤销和独立重验失败

[撤销清单](../../tests/p7/p7-revocation.lock.json)保护 633 项。在[公理清单](../../tests/p7/p7-audit.lock.json)上增加[撤销与失败测试](../../tests/test_revocation.py)，同步核对依赖图、循环与实例核验、Agent 增量重验、历史报告比较和 M1 复核清单。旧回执只能按对应版本比较，不能授权新修订。

```powershell
python -B -m checks.freeze --expect 5e51d7831a8a53b9f523576d495eb3f30bd75a937372ff01be155d93c6a227dd
python -B -m unittest tests.test_p7_relocation tests.test_revocation tests.test_m1
```

## 55. 路径证明与局部引理的审计比对

[路径清单](../../tests/p7/p7-path-audit.lock.json)保护 633 项。在[撤销清单](../../tests/p7/p7-revocation.lock.json)上更新路径证明、局部引理、命令状态和 M1 测试。旧版的数值结果不授予当前路径证明。

```powershell
python -B -m checks.freeze --expect 918807c2626ed918fa3f73dc925489799f7ee33fe62a15a6150e013b1d0adaa7
python -B -m unittest tests.test_p7_relocation tests.test_revocation tests.test_obligations tests.test_local_proofs
```

## 56. 模块返回值与审计输出的一致性

[模块清单](../../tests/p7/p7-gate.lock.json)保护 634 项。在[路径清单](../../tests/p7/p7-path-audit.lock.json)上增加[后端返回值测试](../../tests/test_backend_gate.py)，核对各领域模块入口、实例缓存和 M1 复核清单。两份 F0 报告重新执行后，仅核验器和适配器源码摘要变化。首次回归仍按单文件变化检查而失败。[历史重放测试](../../tests/test_traceability.py)现固定两个文件的新旧摘要，并逐字段比较其余内容。

```powershell
python -B -m checks.freeze --expect 1cdbe257c4f963e64092e206305ef69d75acc75140375d7ab8ff95d79a4a4114
python -B -m unittest tests.test_p7_relocation tests.test_backend_gate tests.test_audit tests.test_m1
```

## 57. 观测历史与最早决策时点

[时点清单](../../tests/p7/p7-information.lock.json)保护 638 项。在[模块清单](../../tests/p7/p7-gate.lock.json)上增加[时点分析](../../core/information.py)、[信号清单](../../examples/semantics/signals.json)、[动作表](../../examples/semantics/actions.json)和[独立反例](../../tests/test_information.py)。七项改动涉及原模型语义、回执、共同排程、命令诊断脱敏与验收清单。按旧版本核对既有证明，不能从旧回执推断新时点结论。

```powershell
python -B -m checks.freeze --expect 30a757d526bc6b6a8d4a863301b1658407b5a11effeedbcca895529babbdd3c5
python -B -m unittest tests.test_p7_relocation tests.test_information tests.test_fixed_binding tests.test_m1
```

## 58. 分阶段策略与读取记录

[补救策略清单](../../tests/p7/p7-recourse.lock.json)保护 647 项。在[单次决策清单](../../tests/p7/p7-information.lock.json)上增加[时点模块](../../formal/ORProof/Information.lean)、[合成器](../../core/recourse.py)、[Lean 语义](../../formal/ORProof/Recourse.lean)、[核验适配器](../../formal/recourse.py)、[回归测试](../../tests/test_recourse.py)和[库存案例的四份输入](../guides/commands.md#2612-按不同时间承诺库存决策)。八项改动涉及共用可行集、公共语义恢复、受限宿主、证明入口、命令接口、存在性反例和验收清单。原整数规划树绑定公共语义的旧摘要，时点定理分离后保留旧树及其重放判据。原时点回执没有分阶段读取记录，按原版本复核。

```powershell
python -B -m checks.freeze --expect f1044a8c5e57bfc772545694bd982f028aa352090cb79b81a3481a6c545c1ecd
python -B -m unittest tests.test_p7_relocation tests.test_recourse tests.test_information tests.test_m1
```

## 59. 回归落盘和执行审计

[回归审计清单](../../tests/p7/p7-reglog.lock.json)保护 649 项。在[补救策略清单](../../tests/p7/p7-recourse.lock.json)上增加[回归审计](../../checks/audit_log.py)与[故障测试](../../tests/test_regression_audit.py)。四项改动涉及回归执行、M1 汇总、核验清单与计数测试。旧版无执行日志的回归报告按原版本复核。新日志不会改变旧回执的来源和签收状态。

```powershell
python -B -m checks.freeze --expect 2793edb2c56575bbc0488699726ee8991a43fa4d75b50982f694c871fa1153cb
python -B -m unittest tests.test_p7_relocation tests.test_regression_audit tests.test_traceability tests.test_m1
```

## 60. 从保证发现加权覆盖路线

[加权覆盖版本清单](../../tests/p7/p7-discovery.lock.json)保护 654 项。相较上一版，新增通用方法检索、覆盖生成器、目录、目标及测试。四处修改涉及研究入口、分支检索和两组实验的源码绑定。历史指定路线仍按原登记范围解读。新增开发案例不计入未见题验收。

```powershell
python -B -m checks.freeze --expect 62e35c2a6e7b481720ea65b4c53024f099d32ea6beaed0668a4aca0434d8a36d
python -B -m unittest tests.test_p7_relocation tests.test_cover_discovery tests.test_research tests.test_branch_methods
```

## 61. 工作区请求拒绝诊断

[拒绝诊断清单](../../tests/p7/p7-agent-privacy.lock.json)仍保护 654 项。四处修改涉及普通工作区的拒绝响应、请求保密和修复测试、S24 必验清单以及计数测试。[版本对照](../../tests/p7/relocation.py)逐项检查新摘要后重建上一版清单。[宿主清单](../../tests/p7/p7-agent-host.lock.json)另记录普通与分支搜索宿主的启动错误和拒绝诊断修复，变更七项。[本地任务诊断清单](../../tests/p7/p7-task-diagnostics.lock.json)核对任务入口、输入边界测试、验收清单和计数测试的四项变化，原宿主清单可从摘要对照逐项重建。[分支客户端清单](../../tests/p7/p7-branch-client.lock.json)核对示例客户端、分支测试、S24 用例和计数测试四项变化。原候选 `9ab37ba` 的失败记录保留在复核分支，修复分支仍须独立验收。

```powershell
python -B -m checks.freeze --expect c1a0ab9fd9d5844a721aed62f00718f6b0bb05080927c4ed35b9be5d54dd7c7d
python -B -m unittest tests.test_agent tests.test_wire tests.test_m1 tests.test_p7_relocation tests.test_traceability
```

## 62. 换机与复核工具集成

[集成清单](../../tests/p7/p7-handoff.lock.json)保护 766 项。完整保留 `bcee359` 的 654 项受保护文件，新增 112 项，包括独立复核工具、证据、环境脚本和交接入口。[版本对照](../../tests/p7/relocation.py)核对每项新增文件的摘要，逐项还原[冻结清单](../../tests/p7/p7-branch-client.lock.json)。缺失或修改任一新增项时重建应失败。原候选的结论继续绑定原提交。使用[换机指南](../guides/commands.md#11-在新电脑恢复工作区)在完整克隆中重放。

```powershell
python -B -m checks.freeze --expect 2c51249366e3e6eea20b125715c4a221a8da9b2fbda26459915552b667691d33
python -B -m unittest tests.test_p7_relocation tests.test_m1 tests.test_traceability
```

## 63. 有限实例的定义域义务

[定义域清单](../../tests/p7/p7-domains.lock.json)保护 768 项。相对[集成清单](../../tests/p7/p7-handoff.lock.json)增加定义域生成器及其测试，修改统一任务入口。[迁移测试](../../tests/test_p7_relocation.py)要求三项摘要逐一匹配，再重建上版清单。缺失任一项、改用第三个摘要或跨修订使用定义域结果都会失败。该版本未作为新的 M1 候选签发。

后续复查发现[历史调度](#40-m1-完整回归对照与历史调度轨迹)的解释器清单也包含新文件。相对第 40 节的两项投影，追加核对 `problem/definedness.py` 的指定摘要。该文件仅供新命令生成义务。现行执行依旧绑定全部文件。投影沿用原解释器版本要求，原报告、预期身份与失败记录均保留。

```powershell
python -B -m checks.freeze --expect 33db15754907b576899c6b90c2af99a63846a4cddc3c57673d23cb05bcdd4230
python -B -m unittest tests.test_definedness tests.test_p7_relocation tests.test_m1 tests.test_traceability
```

## 64. 二元向量实例的定义域证明

[向量定义域清单](../../tests/p7/p7-vector-domains.lock.json)保护 768 项。[版本对照](../../tests/p7/relocation.py)核对 Lean 语义、回执生成、隔离宿主和两份测试的五组新旧摘要，重建[上一版清单](../../tests/p7/p7-domains.lock.json)。缺少或修改其中任一项都会阻断重建。旧回执保留原命题，新回执额外核对模型与参照的定义域。

```powershell
python -B -m checks.freeze --expect bae9d0bc4d6a4725da8a1fcfb5ab71ddd4f91719085bdb53c654f5b6d2432669
python -B -m unittest tests.test_revision tests.test_dimensions tests.test_audit tests.test_definedness tests.test_p7_relocation
```

## 65. 整数向量的 Mathlib 极值复核

[极值复核清单](../../tests/p7/p7-vector-order.lock.json)保护 772 项。与[上一版清单](../../tests/p7/p7-vector-domains.lock.json)相比，增加[桥接定理](../../formal/bridge/VectorOrder.lean)、[复核器](../../checks/vector_order.py)、[回执测试](../../tests/test_vector_order.py)和[带 Mathlib 的专项测试](../../tests/mathlib_order.py)。[版本对照](../../tests/p7/relocation.py)逐项核对这四个摘要后重建上版清单。原任务回执未变，附加复核另存证据。

```powershell
python -B -m checks.freeze --expect a9cfd476d5b4197e3aa3d8c33cafd627d944e3ae7012c976a3e3bba4b31fc756
python -B -m unittest tests.test_vector_order tests.mathlib_order tests.test_p7_relocation
```

## 66. 增量和冷启动的资源观测

[资源观测清单](../../tests/p7/p7-task-cost.lock.json)保护 774 项。相对[极值复核清单](../../tests/p7/p7-vector-order.lock.json)新增[对照入口](../../checks/task_cost.py)和[观测测试](../../tests/test_task_cost.py)。[迁移核对](../../tests/p7/relocation.py)要求两处新增内容匹配后才能还原旧清单。未改变程序和证明缓存逻辑。按[命令指南](../guides/commands.md#260-编译修订和重放统一任务)生成新报告，执行成本不进入证明身份。

```powershell
python -B -m checks.freeze --expect 995830bf668eb69a93bd08af0b01bd3638fd22f691ecd5e17b90ed91a167f651
python -B -m unittest tests.test_task_cost tests.test_p7_relocation
```

## 67. 单次读取留出输入

[单次读取清单](../../tests/p7/p7-single-open.lock.json)保护 775 项。相对[资源观测清单](../../tests/p7/p7-task-cost.lock.json)修改了[轮次管理](../../core/synthesis/rounds.py)和[选型入口](../../frontends/select.py)，新增[并发和失败测试](../../tests/test_single_open.py)。[迁移核对](../../tests/p7/relocation.py)逐项验证新增文件和两处修订，只有精确匹配才能还原前一版。原公开样本仍按原协议重放，不能用它读取[单次评价](../guides/commands.md#224-冻结选型与留出评价)的轮次。

```powershell
python -B -m checks.freeze --expect bf8fe22c06f3f8ed097a5148bd8313a9448fe3a8884b9bf1ac194af523300a89
python -B -m unittest tests.test_single_open tests.test_selection tests.test_p7_relocation
```

## 68. 由源模型重算定义域记录

[到达次数清单](../../tests/p7/p7-reachability.lock.json)保护 777 项。相对[单次读取清单](../../tests/p7/p7-single-open.lock.json)，新增 [Lean 重算](../../formal/ORProof/Reachability.lean)和[嵌套绑定反例](../../tests/test_reachability.py)，修改[极值复核器](../../checks/vector_order.py)及其[宿主](../../tests/test_vector_order.py)和[内核测试](../../tests/mathlib_order.py)。[迁移核对](../../tests/p7/relocation.py)要求全部五项摘要匹配。按[复核指南](../guides/commands.md#260-编译修订和重放统一任务)建立第二版回执，原有任务证明和第一版回执不继承此项核对。

```powershell
python -B -m checks.freeze --expect ee5efed20b8a891eebb10de04609ce6c6bb57cc41fd66a75ea1273b72fd56dae
python -B -m unittest tests.test_reachability tests.test_vector_order tests.mathlib_order tests.test_p7_relocation
```

## 69. 有限集合与部分映射

[有限集合清单](../../tests/p7/p7-finite.lock.json)保护 784 项。相对[到达次数清单](../../tests/p7/p7-reachability.lock.json)新增七项，分别为[展开器](../../core/finite.py)、[命令入口](../../frontends/finite.py)、[差分核对](../../checks/finite_semantics.py)、[通用定理](../../formal/ORProof/Finite.lean)、[测试](../../tests/test_finite.py)、[模型](../../examples/finite/selection.json)和[输入](../../examples/finite/selection-data.json)。[迁移核对](../../tests/p7/relocation.py)验证每项内容，重建前一版清单时拒绝缺失或改写的文件。

```powershell
python -B -m checks.freeze --expect 845c39431c1f692cc8867adcc2ecc57fc6c3cdbcc45e328299180b88fa1470f2
python -B -m unittest tests.test_finite tests.test_definedness tests.test_p7_relocation
```

## 70. 逐项核对产能记录

[观测记录清单](../../tests/p7/p7-measurements.lock.json)保护 788 项。相对[有限集合清单](../../tests/p7/p7-finite.lock.json)新增[向量核对](../../core/measurements.py)、[合成分析入口](../../frontends/capacity.py)、[记录清单](../../examples/production/capacities.json)和[边界测试](../../tests/test_measurements.py)。[迁移核对](../../tests/p7/relocation.py)要求新增内容逐项匹配。原有分配模型和快照身份规则保持不变，附加记录、决策时刻及情景绑定在[新回执](../guides/commands.md#24-排程模型对照和知识检索)中。

```powershell
python -B -m checks.freeze --expect c10b27cebefe6aa43b6119dc647e85d9b17f277333d13c26df3edf41b3dfa242
python -B -m unittest tests.test_measurements tests.test_production tests.test_dispatch tests.test_p7_relocation
```

## 71. 跨平台重新核验分支证明

[平台复核清单](../../tests/p7/p7-platform.lock.json)保护 790 项。相对[观测记录清单](../../tests/p7/p7-measurements.lock.json)新增[重建入口](../../checks/branch_platform.py)和[重建测试](../../tests/test_branch_platform.py)。[迁移核对](../../tests/p7/relocation.py)核对两处新增项，原始分支核验器、严格重放断言和 Windows 回执均保持原样。新证据使用[独立目录](../guides/commands.md#252-按原目标选择整数分支)。

```powershell
python -B -m checks.freeze --expect 8d95a1a8b23ef98b073223604e4b2cbc1c8055724303f392c6cb42cb8a6146a5
python -B -m unittest tests.test_branch_platform tests.test_p7_relocation
```

## 72. 独立复核成本报告

[成本复核清单](../../tests/p7/p7-cost-review.lock.json)保护 792 项。相对[平台复核清单](../../tests/p7/p7-platform.lock.json)新增[独立复核器](../../checks/cost_review.py)和[反例](../../tests/test_cost_review.py)。[迁移核对](../../tests/p7/relocation.py)要求两个文件逐项匹配。该版本在调度和背包的直接读取与工作进程之间检出单位标签顺序差异。保留拒绝结论，重新测量需另建报告。

```powershell
python -B -m checks.freeze --expect 8fc86f2a80cec292d906c716425b59136573e2cfd4fe4eb2639d8a2acb51c931
python -B -m unittest tests.test_cost_review tests.test_task_cost tests.test_p7_relocation
```

## 73. 固定单位声明的键序

[单位序列化清单](../../tests/p7/p7-unit-order.lock.json)保护 792 项。相对[成本复核清单](../../tests/p7/p7-cost-review.lock.json)修改[向量证明生成器](../../formal/vector_task.py)与[单位测试](../../tests/test_dimensions.py)。[迁移核对](../../tests/p7/relocation.py)只接受已核对的两组摘要。原文中的问题、实例和契约仍按原导入身份校验。单位声明按键排序，保留标签及数组次序。旧模块与旧摘要只在相应版本上复核。

```powershell
python -B -m checks.freeze --expect 11915f74e96cacb00a97a08ee9e8ae6b255a5e67c0d37a020d741af1765993a9
python -B -m unittest tests.test_dimensions tests.test_cost_review tests.test_p7_relocation
```

## 74. 重放时检查出口引理撤回

[引理撤回清单](../../tests/p7/p7-withdrawal.lock.json)保护 793 项。相对[单位序列化清单](../../tests/p7/p7-unit-order.lock.json)修改[任务入口](../../frontends/task.py)和[实例证明](../../formal/revision.py)，新增[撤回与替换测试](../../tests/test_lemma_withdrawal.py)。[迁移核对](../../tests/p7/relocation.py)要求三项摘要匹配。新版本改变核验环境，重新生成证明后再按[命令指南](../guides/commands.md#260-编译修订和重放统一任务)重放，保留旧版本记录。

```powershell
python -B -m checks.freeze --expect 633607ec966ec7dc74ebc1bfe6fa7954857644c4144687c501201e5a2182eda3
python -B -m unittest tests.test_lemma_withdrawal tests.test_knowledge tests.test_instances tests.test_p7_relocation
```

## 75. 冻结程序后绑定配对样本

[配对评价清单](../../tests/p7/p7-paired.lock.json)保护 799 项。相对[引理撤回清单](../../tests/p7/p7-withdrawal.lock.json)新增[评价器](../../core/synthesis/paired.py)、[命令入口](../../frontends/paired.py)、[测试](../../tests/test_paired.py)与三个[公开演练文件](../guides/commands.md#224-冻结选型与留出评价)。[迁移核对](../../tests/p7/relocation.py)逐项检查六个摘要后还原前一版。原单次读取协议及历史结果保持不变。

```powershell
python -B -m checks.freeze --expect 74b32bda1fdec62f900b3a689467e13cef11e0c61d6fd482d3bdb132e16e3a10
python -B -m unittest tests.test_paired tests.test_single_open tests.test_selection tests.test_synthesis tests.test_p7_relocation
```

## 76. 按决策值读取部分映射

[动态键清单](../../tests/p7/p7-dynamic.lock.json)保护 802 项。相对[配对评价清单](../../tests/p7/p7-paired.lock.json)修改[展开器](../../core/finite.py)、[按键复核器](../../checks/finite_semantics.py)和[槽位定理](../../formal/ORProof/Finite.lean)，新增[测试](../../tests/test_dynamic_keys.py)、[分配模型](../../examples/finite/assignment.json)及[输入](../../examples/finite/assignment-data.json)。[迁移核对](../../tests/p7/relocation.py)核对六个新摘要后恢复原清单。第一版仍只接受字面量与绑定变量。

```powershell
python -B -m checks.freeze --expect 6bcc57605e2a0022c166ce2c82319c9cd8d1697f64fda235ee66a09cda08bb81
python -B -m unittest tests.test_dynamic_keys tests.test_finite tests.test_definedness tests.test_p7_relocation
```

## 77. 从锁定源码重建极值证明依赖

[依赖重建清单](../../tests/p7/p7-source-order.lock.json)保护 804 项。相对[动态键清单](../../tests/p7/p7-dynamic.lock.json)修改[极值复核器](../../checks/vector_order.py)以共用预期命题的构造过程，新增[源码重建入口](../../checks/source_order.py)和[依赖测试](../../tests/test_source_order.py)。[迁移核对](../../tests/p7/relocation.py)核对新摘要、恢复原文件并移除两项新增记录后重算旧清单。源码重建与普通复核使用各自的回执格式。

```powershell
python -B -m checks.freeze --expect 08b9cd54edf9795620205a0470d9b89c1526b830902e7059877722b7e7c913ae
python -B -m unittest tests.test_source_order tests.test_vector_order tests.test_p7_relocation
```

## 78. 复核合成条款的来源与解释

[条款复核清单](../../tests/p7/p7-intent.lock.json)保护 808 项。相对[依赖重建清单](../../tests/p7/p7-source-order.lock.json)新增[来源核对](../../core/intent.py)、[命令入口](../../frontends/intent_review.py)、[合成复核记录](../../examples/production/late-review.json)与[反例测试](../../tests/test_intent.py)。[迁移核对](../../tests/p7/relocation.py)要求四项摘要全部匹配。原有业务说明和生产排程入口保持不变，演练只复核合成数据。

```powershell
python -B -m checks.freeze --expect 536a7e8cb32b11a8c7a52d5d871dea595b710291a3ad80928c89b860a886ecbc
python -B -m unittest tests.test_intent tests.test_production tests.test_dispatch tests.test_p7_relocation
```

## 79. 核验最小采购代价

[修复代价清单](../../tests/p7/p7-repair.lock.json)保护 813 项。相对[条款复核清单](../../tests/p7/p7-intent.lock.json)新增[双目标费用流](../../library/flow_priority.py)、[对偶界与字典序定理](../../formal/ORProof/Repair.lean)、[证明生成器](../../formal/repair.py)、[采购入口](../../frontends/capacity_repair.py)和[独立穷举测试](../../tests/test_capacity_repair.py)。[迁移核对](../../tests/p7/relocation.py)要求五项新增摘要完全匹配。原始快照与报价保持不变。

```powershell
python -B -m checks.freeze --expect 26850a34079cdd17194504115e73e49aa70e82a2cc9f33900da102f19735e62e
python -B -m unittest tests.test_capacity_repair tests.test_production tests.test_flow tests.test_p7_relocation
```

## 80. 核对扩展程序的执行范围

[扩展清单](../../tests/p7/p7-extension.lock.json)保护 815 项。相对[修复代价清单](../../tests/p7/p7-repair.lock.json)新增[扩展程序入口](../../checks/extension.py)与[来源和撤回测试](../../tests/test_extension.py)。[迁移核对](../../tests/p7/relocation.py)要求两项摘要都匹配。原有 P7 程序仍按新增声明核对，未纳入受保护文件集。批准摘要另行绑定当前新增文件与本次选用的五份输入。

```powershell
python -B -m checks.freeze --expect 2865489e57fa1f699006a712e65ec55f324808d1b28e1151f4d06145990f2460
python -B -m unittest tests.test_extension tests.test_program tests.test_preflight tests.test_p7_relocation
```

## 81. 核对归约变量的作用域

[变量绑定清单](../../tests/p7/p7-named.lock.json)保护 818 项。相对[扩展清单](../../tests/p7/p7-extension.lock.json)新增[具名求值与转换定理](../../formal/ORProof/Named.lean)、[具名公式生成](../../formal/named.py)和[作用域测试](../../tests/test_named.py)，更新[极值复核器](../../checks/vector_order.py)与[导入检查](../../tests/test_vector_order.py)。[迁移核对](../../tests/p7/relocation.py)逐一检查三项新增文件和两项修订。第二版极值回执保留原基线。

```powershell
python -B -m checks.freeze --expect 879f9abf8708e1f611d4909ab03f27ba96a87f34d9ff2a4d7d324479045586cb
python -B -m unittest tests.test_named tests.test_reachability tests.test_vector_order tests.test_source_order tests.test_p7_relocation
```

## 82. 独立运行极值复核测试

[极值测试清单](../../tests/p7/p7-mathlib-test.lock.json)保护 818 项。相对[变量绑定清单](../../tests/p7/p7-named.lock.json)仅更新[Mathlib 集成测试](../../tests/mathlib_order.py)，显式构建两个项目依赖并加入等值下标错位反例。[迁移核对](../../tests/p7/relocation.py)检查测试文件前后两个版本。

```powershell
python -B -m checks.freeze --expect e6b2c54e405d9fe65eb5cb6867915558626745ae3d3b2fe752b43aead9c8e82b
python -B -m unittest tests.mathlib_order tests.test_named tests.test_vector_order tests.test_p7_relocation
```

## 83. 复查运行中的数据授权

[授权复查清单](../../tests/p7/p7-live-grant.lock.json)保护 820 项。相对[极值测试清单](../../tests/p7/p7-mathlib-test.lock.json)更新[数据准入](../../core/admission.py)与[受限宿主](../../frontends/guarded.py)，新增[运行中撤权测试](../../tests/test_live_grant.py)和[共享目录测试](../../tests/shared_storage.py)。[迁移核对](../../tests/p7/relocation.py)确认新增的两份文件和修改前后各项摘要。下列第二条测试命令须在支持目录描述符的 POSIX 环境中执行。

```powershell
python -B -m checks.freeze --expect 4469750f40279d6bccfb300f5430d3c3adc2a713526168ad8fad61feed44faf5
python -B -m unittest tests.test_live_grant tests.test_guarded tests.test_p7_relocation
python -B -m unittest tests.shared_storage
```

## 84. 逐项核对模块调用

[模块调用清单](../../tests/p7/p7-gate-repair.lock.json)保护 820 项。相对[授权复查清单](../../tests/p7/p7-live-grant.lock.json)仅更新[模块核验测试](../../tests/test_backend_gate.py)。原 35 个文件中 37 处调用均保留，另核对采购证明中的一次调用，要求文件和函数同时匹配。[迁移核对](../../tests/p7/relocation.py)检查变更前后的测试文件摘要。

```powershell
python -B -m checks.freeze --expect a6916e11b83127ae8a29cf3687a8cf7b2606f360e2ce733d3f45c3acc077bde7
python -B -m unittest tests.test_backend_gate tests.test_capacity_repair tests.test_p7_relocation
```

## 85. 归档任务原文与逐版证明

[任务归档清单](../../tests/p7/p7-revision-archive.lock.json)保护 822 项。相对[模块调用清单](../../tests/p7/p7-gate-repair.lock.json)更新[任务装配](../../frontends/task.py)与[成本复核](../../checks/cost_review.py)，新增[逐版归档](../../checks/revision_archive.py)及[反例测试](../../tests/test_revision_archive.py)。[迁移核对](../../tests/p7/relocation.py)检查两份新增文件和两个修订对。原成本报告按原文件清单复核，不转用到新版本。

```powershell
python -B -m checks.freeze --expect 09d791c1fd4616d122667919913a3524e61c01ff9d620b8ebb9e17240f270fcb
python -B -m unittest tests.test_revision_archive tests.test_cost_review tests.test_task_cost tests.test_revision tests.test_p7_relocation
```

## 86. 核对双向目标的界与质量

[双向协同清单](../../tests/p7/p7-box-exchange.lock.json)保护 827 项。相对[任务归档清单](../../tests/p7/p7-revision-archive.lock.json)修订[证据账本](../../core/backends/portfolio.py)，新增[有限盒协同](../../core/backends/exchange.py)、[入口](../../frontends/exchange.py)、[计划](../../examples/portfolio/boxes.json)、[误差定理](../../formal/ORProof/Portfolio.lean)与[拒绝测试](../../tests/test_box_exchange.py)。[迁移测试](../../tests/test_p7_relocation.py)恢复前一份完整清单，检查替换与遗漏。旧整数最小化归档仍走原比较规则。

```powershell
python -B -m checks.freeze --expect 857e3a8e9143841be51b86cc458da3b844b4e5ccfaf1b2859ef38ebe8ab6cc08
python -B -m unittest tests.test_box_exchange tests.test_portfolio.Exchange tests.test_p7_merge tests.test_regions tests.test_p7_relocation
```

## 87. 跨环境核对调度观测

[执行对照清单](../../tests/p7/p7-jsp-platform.lock.json)保护 830 项。相对[双向协同清单](../../tests/p7/p7-box-exchange.lock.json)新增[执行对照](../../checks/run_correspondence.py)、[公开调度复核](../../checks/jsp_platform.py)及[拒绝测试](../../tests/test_run_correspondence.py)。[迁移检查](../../tests/p7/relocation.py)核对三个新增文件并还原前一清单。历史重放器和两份输入回执均未修改。

```powershell
python -B -m checks.freeze --expect 5d950d7eae3f8e9c6ef258da022113030189f92e3e07c33c610494b512d86b9a
python -B -m unittest tests.test_run_correspondence tests.test_branch_platform tests.test_p7_relocation
```

## 88. 核验不可约冲突

[不可约冲突清单](../../tests/p7/p7-conflict.lock.json)保护 833 项。相对[执行对照清单](../../tests/p7/p7-jsp-platform.lock.json)修订[固定决策证明](../../formal/semantics.py)与[命令入口](../../frontends/semantics.py)，新增[冲突诊断](../../core/conflict.py)、[不可约性定理](../../formal/ORProof/Conflict.lean)和[反例](../../tests/test_conflict.py)。[迁移核对](../../tests/p7/relocation.py)检查三项新增与两项修订。未请求诊断时不生成额外声明。

```powershell
python -B -m checks.freeze --expect 9edd7b511defad9ee59fa6abb517cda1d2c8902eceb3ed6c9448f3b35abf7ff5
python -B -m unittest tests.test_conflict tests.test_semantics tests.test_information tests.test_recourse tests.test_backend_gate tests.test_p7_relocation
```

## 89. 核对两个快照间的界和决策

[快照对照清单](../../tests/p7/p7-transition.lock.json)保护 837 项。相对[不可约冲突清单](../../tests/p7/p7-conflict.lock.json)修订[证明入口](../../formal/semantics.py)与[命令](../../frontends/semantics.py)，新增[快照分析](../../core/transition.py)、[命题生成](../../formal/transition.py)、[传递定理](../../formal/ORProof/Transition.lean)与[错绑反例](../../tests/test_transition.py)。[迁移核对](../../tests/p7/relocation.py)检查四项新增和两项修订。原有仅追加情景的下界重放仍使用原参数。

```powershell
python -B -m checks.freeze --expect eb7a84bad0aa37b254f25fbf50b117ee9466afebf589a9028a699eda6fc1bf60
python -B -m unittest tests.test_transition tests.test_conflict tests.test_semantics tests.test_information tests.test_recourse tests.test_backend_gate tests.test_p7_relocation
```

## 90. 按事件重验固定决策

[固定事件清单](../../tests/p7/p7-fixed-events.lock.json)保护 841 项。相对[快照对照清单](../../tests/p7/p7-transition.lock.json)新增[事件处理](../../core/fixed_events.py)、[重放入口](../../frontends/fixed_events.py)、[合成事件](../../examples/semantics/production-events.json)及[反例测试](../../tests/test_fixed_events.py)。[迁移核对](../../tests/p7/relocation.py)检查四项新增并恢复原清单。沿用旧日志的检查点比较与原子追加。

```powershell
python -B -m checks.freeze --expect e6b31626396b73c3c79795034386bc17679dea5e3244892a9e712b07e0e8cb95
python -B -m unittest tests.test_fixed_events tests.test_dispatch tests.test_transition tests.test_conflict tests.test_p7_relocation
```

## 91. 核对业务条款与实际交付决策

[交付对照清单](../../tests/p7/p7-delivery-link.lock.json)保护 846 项。相对[固定事件清单](../../tests/p7/p7-fixed-events.lock.json)更新[条款核对](../../core/intent.py)，新增[交付对照](../../core/delivery_link.py)、[入口](../../frontends/delivery_review.py)、[合成复核记录](../../examples/production/periods-bc-review.json)、[分配表](../../examples/production/periods-bc-submission.json)和[测试](../../tests/test_delivery_link.py)。[迁移检查](../../tests/p7/relocation.py)核对五项新增与一项修改，恢复上版清单。

```powershell
python -B -m checks.freeze --expect 730c07502fc27c375ccd3d948094580d5669e37ea1b90c6c6d4a7cc2ccc9a0d0
python -B -m unittest tests.test_delivery_link tests.test_intent tests.test_fixed_binding tests.test_p7_relocation
```

## 92. 核对有限映射的实例翻译

[映射翻译清单](../../tests/p7/p7-keyed.lock.json)保护 850 项。相对[交付对照清单](../../tests/p7/p7-delivery-link.lock.json)新增[原式与向量语义](../../formal/ORProof/Keyed.lean)、[实例证明](../../formal/keyed.py)、[对照入口](../../checks/keyed.py)及[反例测试](../../tests/test_keyed.py)。更新[后端调用清单](../../tests/test_backend_gate.py)。[迁移检查](../../tests/p7/relocation.py)核对四项新增和一项修改，恢复上版文件及身份。

```powershell
python -B -m checks.freeze --expect a9bad3d0d08e3ced6e4954b477cac743c5441f901d2722260b3d33f4ed8593ad
python -B -m unittest tests.test_keyed tests.test_finite tests.test_dynamic_keys tests.test_definedness tests.test_backend_gate tests.test_p7_relocation
```

## 93. 限制配对评价的解释器调用

[配对调用清单](../../tests/p7/p7-metered.lock.json)保护 852 项。相对[映射翻译清单](../../tests/p7/p7-keyed.lock.json)新增[逐项调用计费](../../core/synthesis/metered.py)和[计数对照](../../tests/test_metered.py)，更新[配对入口](../../frontends/paired.py)。[迁移检查](../../tests/p7/relocation.py)复原旧入口并核对两项新增。保留原配对协议。

```powershell
python -B -m checks.freeze --expect b57699c070e5cd420003f587067cfff24211386f7be03b261c401f862628459f
python -B -m unittest tests.test_metered tests.test_paired tests.test_single_open tests.test_synthesis tests.test_p7_relocation
```

## 94. 保留容量耗尽前的界和决策

[证据容量清单](../../tests/p7/p7-exchange-limits.lock.json)保护 854 项。相对[配对调用清单](../../tests/p7/p7-metered.lock.json)修改[协同核验](../../core/backends/exchange.py)和[命令入口](../../frontends/exchange.py)，新增[容量计划](../../examples/portfolio/boxes-limited.json)及[反例测试](../../tests/test_exchange_limits.py)。[迁移检查](../../tests/p7/relocation.py)复原两份源文件并核对两项新增。

```powershell
python -B -m checks.freeze --expect 8ac223dd2f19d0c4bec070a9ebf656f8f3b8f54c7cbed0fac930e109834fee4e
python -B -m unittest tests.test_exchange_limits tests.test_box_exchange tests.test_wire tests.test_p7_relocation
```

## 95. 逐次复算驻留内存采样峰值

[采样复算清单](../../tests/p7/p7-cost-scans.lock.json)保护 855 项。相对[证据容量清单](../../tests/p7/p7-exchange-limits.lock.json)修改[成本观测](../../checks/task_cost.py)、[成本复核](../../checks/cost_review.py)和[任务归档](../../checks/revision_archive.py)，新增[采样反例](../../tests/test_cost_scans.py)。[迁移检查](../../tests/p7/relocation.py)核对一项新增与三项修改，原始报告仍按对应清单重放。

```powershell
python -B -m checks.freeze --expect 49b610c14a365fdeef87f7dd09251d06d643d7e6d2ef146bd108c0c4d021a61b
python -B -m unittest tests.test_cost_scans tests.test_task_cost tests.test_cost_review tests.test_revision_archive tests.test_p7_relocation
```

## 96. 从宿主输入核对声明类型

[声明核对清单](../../tests/p7/p7-expected.lock.json)保护 858 项。相对[采样复算清单](../../tests/p7/p7-cost-scans.lock.json)新增[宿主命题](../../formal/expected.py)、[声明核对](../../formal/ORProof/Expected.lean)和[替换反例](../../tests/test_expected.py)，修改[固定决策](../../formal/semantics.py)、[映射证明](../../formal/keyed.py)和[映射测试](../../tests/test_keyed.py)。[迁移检查](../../tests/p7/relocation.py)逐项还原上一版，拒绝缺失、改写和跨版重放。

```powershell
python -B -m checks.freeze --expect 620bdae8f32248a4d92ce3be1522fc1a2cd083d405507e9e1c9a2de91d4d4d91
python -B -m unittest tests.test_expected tests.test_keyed tests.test_semantics tests.test_transition tests.test_conflict tests.test_information tests.test_recourse tests.test_p7_relocation
```

## 97. 核对共同排程和修复网络

[交付声明清单](../../tests/p7/p7-output-claims.lock.json)保护 860 项。相对[声明核对清单](../../tests/p7/p7-expected.lock.json)新增[交付和修复声明](../../formal/output_claims.py)与[反例](../../tests/test_output_claims.py)，修改[原排程入口](../../formal/delivery.py)、[网络修复入口](../../formal/repair.py)和[共同决策测试](../../tests/test_fixed_binding.py)。[迁移检查](../../tests/p7/relocation.py)还原两项新增与三项修改前的完整清单。

```powershell
python -B -m checks.freeze --expect 5163f2d15f758265d32a43ddf2412b7a159cb6179e43afb240d92702427f7d26
python -B -m unittest tests.test_output_claims tests.test_fixed_binding tests.test_delivery_link tests.test_capacity_repair tests.test_backend_gate tests.test_p7_relocation
```

## 98. 归档原始条款和共同排程

[交付归档初版清单](../../tests/p7/p7-delivery-archive.lock.json)保护 862 项。相对[交付声明清单](../../tests/p7/p7-output-claims.lock.json)新增[交付归档](../../checks/delivery_archive.py)和[归档测试](../../tests/test_delivery_archive.py)，修改[任务执行](../../frontends/task.py)、[条款读取](../../frontends/intent_review.py)和[交付核对](../../frontends/delivery_review.py)。初版的对象比较失败。三项库引用和三个决策域在内存中为元组，读回后为列表。逐项编码的 JSON 字节相同。此版保留为失败记录。

## 99. 统一交付归档的返回格式

[交付归档返回清单](../../tests/p7/p7-delivery-json.lock.json)保护 862 项。相对[交付归档初版清单](../../tests/p7/p7-delivery-archive.lock.json)仅修正[交付归档](../../checks/delivery_archive.py)的返回格式。写出前通过与重放相同的有界 JSON 协议，保留逐字段相等的测试。[迁移核对](../../tests/p7/relocation.py)先还原初版，再还原交付声明清单。

```powershell
python -B -m checks.freeze --expect afb49cbbb8c41ad9ed1d9675aa9a67a22aa46404d2114d4393f5d634a6119606
python -B -m unittest tests.test_delivery_archive tests.test_delivery_link tests.test_intent tests.test_revision_archive tests.test_p7_relocation
```

## 100. 登记配对评价的跨轮接触

[接触记录清单](../../tests/p7/p7-contacts.lock.json)保护 865 项。相对[交付归档返回清单](../../tests/p7/p7-delivery-json.lock.json)新增[接触记录](../../core/synthesis/contacts.py)、[样本清单入口](../../frontends/contact_panel.py)和[跨轮测试](../../tests/test_contacts.py)，修改[配对入口](../../frontends/paired.py)。[清单迁移](../../tests/p7/relocation.py)核对三项新增与一项修改。原配对协议的实现摘要保留。

```powershell
python -B -m checks.freeze --expect 8df6d87bd319ddc0dad781ba8177ddcb7fd04c3a93e61fb61adbbb17245a5514
python -B -m unittest tests.test_contacts tests.test_paired tests.test_metered tests.test_single_open tests.test_p7_relocation
```

## 101. 从原式复算按键读取次数

[读键次数清单](../../tests/p7/p7-key-visits.lock.json)保护 866 项。相对[接触记录清单](../../tests/p7/p7-contacts.lock.json)新增[读键核验](../../formal/ORProof/KeyedVisits.lean)，修改[实例绑定](../../formal/ORProof/Keyed.lean)、[声明核对](../../formal/expected.py)、[映射入口](../../formal/keyed.py)及[测试](../../tests/test_keyed.py)。[清单迁移](../../tests/p7/relocation.py)核对一项新增与四项修改，拒绝不同版本的回执。

```powershell
python -B -m checks.freeze --expect 88484718ca55527fe72e932994dcb5e0f65c5a5625270cffbd41569ca933934c
python -B -m unittest tests.test_keyed tests.test_expected tests.test_finite tests.test_dynamic_keys tests.test_p7_relocation
```

## 102. 定位重放的首个差异

[重放定位清单](../../tests/p7/p7-replay-diff.lock.json)保护 868 项。相对[读键次数清单](../../tests/p7/p7-key-visits.lock.json)新增[差异定位](../../core/replay_diff.py)及[脱敏反例](../../tests/test_replay_diff.py)，更新[任务入口](../../frontends/task.py)。[清单迁移](../../tests/p7/relocation.py)核对两项新增与一项修改。

```powershell
python -B -m checks.freeze --expect 1afe10d44d66e8943f4a259dc9b42227c16b101fec8b369847c5b5cc52c9fa5e
python -B -m unittest tests.test_replay_diff tests.test_wire tests.test_revision tests.test_fixed_binding tests.test_delivery_archive tests.test_p7_relocation
```

## 103. 定位固定决策的翻译差异

[翻译定位清单](../../tests/p7/p7-translation-fields.lock.json)保护 869 项。相对[重放定位清单](../../tests/p7/p7-replay-diff.lock.json)修改[结构比较](../../core/replay_diff.py)、[固定语义](../../core/semantics.py)和[固定决策](../../frontends/semantics.py)与[任务](../../frontends/task.py)两个入口，新增[定位反例](../../tests/test_translation_fields.py)。[迁移](../../tests/p7/relocation.py)逐项核对四处修改与一项新增。

```powershell
python -B -m checks.freeze --expect f92c05e2904c26ff2d30f8a772ea394dcbd09f04b35efb0e001c6221cc674e1d
python -B -m unittest tests.test_translation_fields tests.test_semantics tests.test_information tests.test_replay_diff tests.test_wire tests.test_fixed_binding tests.test_expected tests.test_delivery_archive tests.test_p7_relocation
```

## 104. 核对二元向量的实际出口

[向量出口清单](../../tests/p7/p7-vector-claims.lock.json)保护 871 项。相对[翻译定位清单](../../tests/p7/p7-translation-fields.lock.json)新增[向量声明核对](../../formal/vector_claims.py)及其[反例](../../tests/test_vector_claims.py)。修改[向量库导入](../../formal/ORProof/VectorTask.lean)、[隔离审计名单](../../formal/isolated.py)、[实例核验](../../formal/revision.py)、[来源记录](../../formal/vector_task.py)、[极值核验](../../checks/vector_order.py)、[源码重建](../../checks/source_order.py)和[极值测试](../../tests/test_vector_order.py)。[迁移](../../tests/p7/relocation.py)核对两项新增及七项修改。

```powershell
python -B -m checks.freeze --expect 6def1f4448d211093144edb61d1c272505a2f1139c0d663bdd6accfc0ef3d32c
python -B -m unittest tests.test_vector_claims tests.test_vector_order tests.test_source_order tests.test_named tests.test_revision tests.test_dimensions tests.test_expected tests.test_audit tests.test_guarded tests.test_local_proofs tests.test_lemma_withdrawal tests.test_backend_gate tests.test_task_cost tests.test_cost_review tests.test_revision_archive tests.test_replay_diff tests.test_p7_relocation tests.test_m1 tests.test_preflight tests.test_traceability
```

## 105. 登记运行环境并复核配对退化

[规模登记清单](../../tests/p7/p7-scale-registration.lock.json)保护 874 项。相对[向量出口清单](../../tests/p7/p7-vector-claims.lock.json)新增[登记与核对](../../library/allocation/registration.py)、[命令](../../frontends/scale_review.py)和[反例](../../tests/test_registered_scale.py)，修改[配对实验](../../library/allocation/replication.py)以区分历史位置与已登记位置。[清单迁移](../../tests/p7/relocation.py)核对三项新增和一项修改。

```powershell
python -B -m checks.freeze --expect 3754ceb4516d554a956a94e1dbea0a260f810f0c6ff5e49f710f98fd057cd09e
python -B -m unittest tests.test_registered_scale tests.test_replication tests.test_wire tests.test_p7_relocation tests.test_m1 tests.test_preflight tests.test_traceability tests.test_audit
```

## 106. 证明映射与向量的可达定义域

[映射定义域清单](../../tests/p7/p7-keyed-domain.lock.json)保护 876 项。相对[规模登记清单](../../tests/p7/p7-scale-registration.lock.json)新增[定义域定理](../../formal/ORProof/KeyedDomain.lean)及[内核样例](../../tests/KeyedDomain.lean)。提取[读取和归约规则](../../formal/ORProof/Keyed.lean)，修改[读键依赖](../../formal/ORProof/KeyedVisits.lean)、[预期命题](../../formal/expected.py)、[向量翻译核验](../../formal/keyed.py)及[测试](../../tests/test_keyed.py)。[清单迁移](../../tests/p7/relocation.py)核对两项新增和五项修改。

```powershell
python -B -m checks.freeze --expect 73f92500651d596492fcf8dfb2035f121916ec4b14292c052bb2275443790b67
python -B -m unittest tests.test_keyed tests.test_dynamic_keys tests.test_finite tests.test_expected tests.test_backend_gate tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 107. 逐点核对有理数映射

[有理数映射清单](../../tests/p7/p7-keyed-rational.lock.json)保护 879 项。相对[映射定义域清单](../../tests/p7/p7-keyed-domain.lock.json)新增[原料选择模型](../../examples/finite/blend.json)、[输入](../../examples/finite/blend-data.json)和[有理数测试](../../tests/test_keyed_rational.py)。修改[核验入口](../../checks/keyed.py)、[实例证明](../../formal/keyed.py)、[预期声明](../../formal/expected.py)、[源语义](../../formal/ORProof/Keyed.lean)、[定义域](../../formal/ORProof/KeyedDomain.lean)、[逐键次数](../../formal/ORProof/KeyedVisits.lean)、[内核样例](../../tests/KeyedDomain.lean)及[映射测试](../../tests/test_keyed.py)。[迁移检查](../../tests/p7/relocation.py)校验三项新增和八项修改。

```powershell
python -B -m checks.freeze --expect af02b37690aa82ec61e7d6b4655a099047830f282a88fa5764e2e45d6f26cf86
python -B -m unittest tests.test_keyed_rational tests.test_keyed tests.test_dynamic_keys tests.test_finite tests.test_expected tests.test_backend_gate tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 108. 从修订归档重建决策证明

[归档重建清单](../../tests/p7/p7-revision-source.lock.json)保护 882 项。相对[有理数映射清单](../../tests/p7/p7-keyed-rational.lock.json)新增[逐版复核](../../checks/revision_source.py)、[反例修订](../../examples/tasks/schedule-longest-changes.json)和[相应测试](../../tests/test_revision_source.py)，调整[依赖重建](../../checks/source_order.py)及[向量极值核验](../../checks/vector_order.py)以接受内存中完整的导入文本。[清单迁移](../../tests/p7/relocation.py)核对三项新增和两项修改。

```powershell
python -B -m checks.freeze --expect 4cd628b421fd16448d0c249cb8c530051c67bff9b74383821c75d157bb59f094
python -B -m unittest tests.test_revision_source tests.test_source_order tests.test_vector_order tests.test_revision_archive tests.test_cost_review tests.test_task_cost tests.test_cost_scans tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 109. 记录配对评价的实际停止位置

[配对计时清单](../../tests/p7/p7-paired-time.lock.json)保护 884 项。相对[归档重建清单](../../tests/p7/p7-revision-source.lock.json)新增[配对计时器](../../core/synthesis/timed.py)与[测试](../../tests/test_timed.py)，修改[调用计数](../../core/synthesis/metered.py)和[评价入口](../../frontends/paired.py)。[清单迁移](../../tests/p7/relocation.py)验证两项新增和两项修改。计费器的文件摘要属于评价登记，旧轮次须按原源码重放。

```powershell
python -B -m checks.freeze --expect a4f5156f42a653d2e195eb4945d51c0a7bc46a9dd5153a717294c8631efb1624
python -B -m unittest tests.test_timed tests.test_metered tests.test_contacts tests.test_paired tests.test_single_open tests.test_synthesis tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 110. 核对向量项类型和解码原文

[向量项类型清单](../../tests/p7/p7-keyed-types.lock.json)保护 885 项。相对[配对计时清单](../../tests/p7/p7-paired-time.lock.json)新增[向量项类型检查](../../formal/ORProof/KeyedTypes.lean)，修改[有限映射](../../formal/ORProof/Keyed.lean)、[证明入口](../../formal/keyed.py)、[宿主要求](../../formal/expected.py)及[映射](../../tests/test_keyed.py)、[有理数](../../tests/test_keyed_rational.py)、[宿主核对](../../tests/test_expected.py)三处测试。[清单迁移](../../tests/p7/relocation.py)校验一项新增和六项修改。

```powershell
python -B -m checks.freeze --expect 1297e46d97c39990010d89fcc65b95e1303c4c82de14f2e2c902629c7a8a4875
python -B -m unittest tests.test_keyed_rational tests.test_keyed tests.test_dynamic_keys tests.test_finite tests.test_expected tests.test_backend_gate tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 111. 重验旧方案的最优性

[旧方案最优性清单](../../tests/p7/p7-prior-status.lock.json)保护 885 项。相对[向量项类型清单](../../tests/p7/p7-keyed-types.lock.json)修改[快照比较](../../core/transition.py)、[数学证明](../../formal/ORProof/Transition.lean)、[命题生成](../../formal/transition.py)、[宿主要求](../../formal/expected.py)、[证明入口](../../formal/semantics.py)、[快照测试](../../tests/test_transition.py)与[事件重放](../../tests/test_fixed_events.py)。[清单迁移](../../tests/p7/relocation.py)逐项核对七处修改。

```powershell
python -B -m checks.freeze --expect 69b2c86e9bc65a80a50626055890415c30f9abc5a3ba9a215d54b4a2e97ac9c4
python -B -m unittest tests.test_transition tests.test_fixed_events tests.test_expected tests.test_semantics tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 112. 核对有限映射的实例最优解

[映射最优性清单](../../tests/p7/p7-keyed-optimum.lock.json)保护 887 项。相对[旧方案最优性清单](../../tests/p7/p7-prior-status.lock.json)新增[最优性证明](../../formal/ORProof/KeyedOptimal.lean)与[专项测试](../../tests/test_keyed_optimum.py)。修改[证明入口](../../formal/keyed.py)、[宿主要求](../../formal/expected.py)、[独立解释器](../../checks/finite_semantics.py)与[核验命令](../../checks/keyed.py)。[清单迁移](../../tests/p7/relocation.py)逐项核对两项新增和四项修改。

```powershell
python -B -m checks.freeze --expect f6f0e9159f9b4279406eea1bc8210b3ad2405bd75d72ce3505aeeb30b1e67d75
python -B -m unittest tests.test_keyed_optimum tests.test_keyed_rational tests.test_keyed tests.test_dynamic_keys tests.test_finite tests.test_expected tests.test_backend_gate tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 113. 保留空归约作为键的来源

[空归约键清单](../../tests/p7/p7-empty-keys.lock.json)保护 887 项。相对[映射最优性清单](../../tests/p7/p7-keyed-optimum.lock.json)修改[键展开](../../core/finite.py)、[差分解释器](../../checks/finite_semantics.py)、[动态键测试](../../tests/test_dynamic_keys.py)及[内核测试](../../tests/test_keyed.py)。[清单迁移](../../tests/p7/relocation.py)核对四项变更。原内核的读键核对条件保持不变。

```powershell
python -B -m checks.freeze --expect cd28976b13f0920cbfe0331a6a43b2c0d07c6be86c2f943774b0a9c26915035f
python -B -m unittest tests.test_keyed_optimum tests.test_keyed_rational tests.test_keyed tests.test_dynamic_keys tests.test_finite tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 114. 核对配对评价前的已见输入

[已见输入清单](../../tests/p7/p7-training-contacts.lock.json)保护 887 项。相对[空归约键清单](../../tests/p7/p7-empty-keys.lock.json)修改[跨轮登记](../../core/synthesis/contacts.py)、[计时入口](../../core/synthesis/timed.py)、[评价命令](../../frontends/paired.py)及[跨轮测试](../../tests/test_contacts.py)。[清单迁移](../../tests/p7/relocation.py)核对四项变更。仅凭标识登记训练记录的旧演练保留原版本。

```powershell
python -B -m checks.freeze --expect a0d9d582e2c976b33d66423dbc1cc5f0a917eff106bdaff85e74fbcc57c197c0
python -B -m unittest tests.test_contacts tests.test_timed tests.test_metered tests.test_paired tests.test_single_open tests.test_synthesis tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 115. 核对带生效期的产能换算

[产能换算清单](../../tests/p7/p7-measurement-rates.lock.json)保护 890 项。相对[已见输入清单](../../tests/p7/p7-training-contacts.lock.json)新增[时长输入](../../examples/production/capacity-times.json)、[生产速率](../../examples/production/capacity-rates.json)与[换算测试](../../tests/test_rates.py)。修改[逐项观测](../../core/measurements.py)与[产能命令](../../frontends/capacity.py)。[清单迁移](../../tests/p7/relocation.py)核对三项新增与两项修改。

```powershell
python -B -m checks.freeze --expect 3054b39f38ca4735b446344252346e4d05ef6755247719ca6200b9e08417e98b
python -B -m unittest tests.test_rates tests.test_measurements tests.test_dimensions tests.test_production tests.test_wire tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 116. 保留中断前的修订观测

[中断观测清单](../../tests/p7/p7-cost-prefix.lock.json)保护 891 项。相对[产能换算清单](../../tests/p7/p7-measurement-rates.lock.json)修改[修订成本观测](../../checks/task_cost.py)，新增[中断测试](../../tests/test_cost_prefix.py)。[清单迁移](../../tests/p7/relocation.py)逐项核对变更和新增文件。

```powershell
python -B -m checks.freeze --expect 9b22e3b45c3dd4797272f9ba165f10761da317421fb0781dca8e75ebfff51fd8
python -B -m unittest tests.test_cost_prefix tests.test_task_cost tests.test_cost_scans tests.test_cost_review tests.test_revision_archive tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 117. 复核冻结候选的事件与扩展

[首轮收尾清单](../../tests/p7/p7-close-one.lock.json)保护 900 项。相对[中断观测清单](../../tests/p7/p7-cost-prefix.lock.json)新增[台账重建](../../checks/close_review.py)、[事件核对](../../checks/dispatch_review.py)、[扩展核对](../../checks/library_review.py)、各自的观察程序、[拒绝测试](../../checks/test_close_review.py)和[三份记录](../../checks/acceptance/evidence/bcee359/close-01/)。不变更冻结提交或原检查器。

```powershell
python -B -m checks.freeze --expect 9b27b1f3131039b00283a0a9df1ed2385bc0a3fc36042929e6252eae1f3b1d32
python -B -m unittest checks.test_close_review checks.test_protocol_review checks.test_joint_review tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 118. 复核冻结候选的条款与试验

[第二轮收尾清单](../../tests/p7/p7-close-two.lock.json)保护 913 项。相对[首轮收尾清单](../../tests/p7/p7-close-one.lock.json)新增[第二轮台账](../../checks/close_business.py)、[条款与快照](../../checks/business_review.py)、[交付对应](../../checks/delivery_review.py)、[试验核对](../../checks/scale_review.py)、三个观察程序、[拒绝测试](../../checks/test_close_business.py)和[五份记录](../../checks/acceptance/evidence/bcee359/close-02/)。

```powershell
python -B -m checks.freeze --expect 0b0d688ec285045fdb63d21e7841a1d5ee07c43743e71acfd6d5bfd1fb1e2e64
python -B -m unittest checks.test_close_business checks.test_close_review checks.test_protocol_review checks.test_joint_review tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 119. 复核冻结候选的模拟采用

[第三轮收尾清单](../../tests/p7/p7-close-three.lock.json)保护 917 项。相对[第二轮收尾清单](../../tests/p7/p7-close-two.lock.json)新增[模拟采用观察](../../checks/gate_observations.py)、[复核器](../../checks/gate_review.py)、[拒绝测试](../../checks/test_gate_review.py)和[实际记录](../../checks/acceptance/evidence/bcee359/close-03/gates.observations.json)。

```powershell
python -B -m checks.freeze --expect e2b3529d061e1341d7f5dd62414080f909338030239800398d936f86cc841159
python -B -m unittest checks.test_gate_review checks.test_close_business checks.test_close_review checks.test_protocol_review checks.test_joint_review tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 120. 复核冻结候选的试验登记与报告

[第四轮收尾清单](../../tests/p7/p7-close-four.lock.json)保护 921 项。相对[第三轮收尾清单](../../tests/p7/p7-close-three.lock.json)新增[试验观察](../../checks/trial_controls_probe.py)、[配对复核](../../checks/trial_controls.py)、[拒绝测试](../../checks/test_trial_controls.py)和[重放记录](../../checks/acceptance/evidence/bcee359/close-04/trial-controls.json)。

```powershell
python -B -m checks.freeze --expect 322ba2bea508226e95828c3433e393a32ede353a8381d71923a23402fba0c0d2
python -B -m unittest checks.test_trial_controls checks.test_gate_review checks.test_close_business checks.test_close_review checks.test_protocol_review checks.test_joint_review tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 121. 复核冻结候选的受限入口

[第五轮收尾清单](../../tests/p7/p7-close-five.lock.json)保护 925 项。相对[第四轮收尾清单](../../tests/p7/p7-close-four.lock.json)新增[宿主观察](../../checks/host_controls_probe.py)、[独立装配复核](../../checks/host_controls.py)、[拒绝测试](../../checks/test_host_controls.py)和[宿主记录](../../checks/acceptance/evidence/bcee359/close-05/host-controls.json)。

```powershell
python -B -m checks.freeze --expect 8d28ee3a0d0610567941a91f091d9c64b7b0317084948718655bf9f6a07f7a22
python -B -m unittest checks.test_host_controls checks.test_trial_controls checks.test_gate_review checks.test_close_business checks.test_close_review checks.test_protocol_review checks.test_joint_review tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 122. 复核冻结候选的定义域和顺序

[第六轮收尾清单](../../tests/p7/p7-close-six.lock.json)保护 929 项。相对[第五轮收尾清单](../../tests/p7/p7-close-five.lock.json)新增[原始证明生成](../../checks/frozen_terms_probe.py)、[外部形式化复核](../../checks/frozen_terms.py)、[拒绝测试](../../checks/test_frozen_terms.py)和[六份核验记录](../../checks/acceptance/evidence/bcee359/close-06/terms.json)。

```powershell
python -B -m checks.freeze --expect 43d5f17cb49682935dccc0d324aa79e0527a5a9bd771a299dac797de870a1650
python -B -m unittest checks.test_frozen_terms checks.test_host_controls checks.test_trial_controls checks.test_gate_review checks.test_close_business checks.test_close_review checks.test_protocol_review checks.test_joint_review tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit tests.test_definedness tests.test_reachability
```

## 123. 保留冻结候选的增量成本缺测

[第七轮收尾清单](../../tests/p7/p7-close-seven.lock.json)保护 933 项。相对[第六轮收尾清单](../../tests/p7/p7-close-six.lock.json)新增[资源探针](../../checks/frozen_cost_probe.py)、[配对复核](../../checks/frozen_cost.py)、[拒绝测试](../../checks/test_frozen_cost.py)和[缺测记录](../../checks/acceptance/evidence/bcee359/close-07/cost-incomplete.json)。

```powershell
python -B -m checks.freeze --expect c0259fa7dd2a138973cfd71e9b09367f1236cfe27c443338a73a330a979540e4
python -B -m unittest checks.test_frozen_cost tests.test_cost_review tests.test_cost_scans tests.test_cost_prefix tests.test_task_cost checks.test_frozen_terms checks.test_host_controls checks.test_trial_controls checks.test_gate_review checks.test_close_business checks.test_close_review checks.test_protocol_review checks.test_joint_review tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit tests.test_definedness tests.test_reachability
```

## 124. 复核冻结候选的宿主和子进程采样

[第八轮收尾清单](../../tests/p7/p7-close-eight.lock.json)保护 934 项。相对[第七轮收尾清单](../../tests/p7/p7-close-seven.lock.json)更新[资源探针](../../checks/frozen_cost_probe.py)、[配对复核](../../checks/frozen_cost.py)和[拒绝测试](../../checks/test_frozen_cost.py)，新增[实测记录](../../checks/acceptance/evidence/bcee359/close-08/cost.json)。旧探针的身份与缺测记录仍绑定到第七轮。

```powershell
python -B -m checks.freeze --expect e5d8424b767047da5434861a8782ea37c2f0fee33ac38e73a49817d99f72dcf4
python -B -m unittest checks.test_frozen_cost tests.test_cost_review tests.test_cost_scans tests.test_cost_prefix tests.test_task_cost checks.test_frozen_terms checks.test_host_controls checks.test_trial_controls checks.test_gate_review checks.test_close_business checks.test_close_review checks.test_protocol_review checks.test_joint_review tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit tests.test_definedness tests.test_reachability
```

## 125. 回收受限核验的暂存副本

[暂存回收清单](../../tests/p7/p7-retention.lock.json)保护 935 项。相对[第八轮收尾清单](../../tests/p7/p7-close-eight.lock.json)修改[宿主状态](../../core/guard_state.py)、[受限入口](../../frontends/guarded.py)和[入口测试](../../tests/test_guarded.py)，增加[暂存回收测试](../../tests/retention.py)。本次迁移仅覆盖开发版。以下命令中的前两组文件操作测试需在 POSIX 上运行，Linux 核验器由测试替身代替。

```powershell
python -B -m checks.freeze --expect e0c021abb22c2892fba2a07ca5f5ca74fa8067e0deda0abeb03a74dd977e845c
python -B -m unittest tests.retention tests.shared_storage tests.test_guarded tests.test_live_grant tests.test_backend_gate checks.test_host_controls checks.test_frozen_cost tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit
```

## 126. 复核冻结候选的工作进程

[第九轮收尾清单](../../tests/p7/p7-close-nine.lock.json)保护 939 项。相对[暂存回收清单](../../tests/p7/p7-retention.lock.json)增加[工作进程采集](../../checks/worker_probe.py)、[独立复核](../../checks/worker_review.py)、[拒绝测试](../../checks/test_worker_review.py)和[本次记录](../../checks/acceptance/evidence/bcee359/close-09/workers.json)。冻结候选和前次失败记录不变。暂存及共享目录测试需要 POSIX 环境。

```powershell
python -B -m checks.freeze --expect dd5e5e0bf8fa160267901a059a5208bd1fba0d881ca90370280eda0b3d267286
python -B -m unittest checks.test_worker_review checks.test_frozen_terms checks.test_trial_controls checks.test_gate_review checks.test_close_business checks.test_close_review checks.test_protocol_review checks.test_joint_review tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight tests.test_audit tests.test_cost_review checks.test_frozen_cost checks.test_host_controls tests.retention tests.shared_storage tests.test_guarded tests.test_live_grant tests.test_backend_gate
```

## 127. 核对授权到期和备份恢复

[到期检查清单](../../tests/p7/p7-expiry.lock.json)保护 940 项。相对[第九轮收尾清单](../../tests/p7/p7-close-nine.lock.json)新增[到期与恢复测试](../../tests/retention_linux.py)。该项须另按[受限核验指南](../guides/commands.md#263-在受限环境中核验实例)在 Linux 上运行。以下命令核对迁移和相关回归。

```powershell
python -B -m checks.freeze --expect 5a0fd19bdfd041ec46c5a6e3c8cb00dcd21c8e1efaf0706eb0606ed9de3e6cbd
python -B -m unittest tests.test_guarded tests.test_live_grant tests.test_backend_gate tests.test_p7_relocation tests.test_m1 tests.test_traceability tests.test_preflight checks.test_worker_review
```

## 128. 在宿主锁内完成交付前的授权检查

[交付前授权检查清单](../../tests/p7/p7-grant-lock.lock.json)保护 940 项。相对[到期检查清单](../../tests/p7/p7-expiry.lock.json)更新[宿主](../../core/guard_state.py)、[受限入口](../../frontends/guarded.py)、[请求测试](../../tests/test_guarded.py)和[暂存测试](../../tests/retention.py)。前两组测试需要 POSIX 文件系统。

```powershell
python -B -m checks.freeze --expect fd7bc84500d6b409f92d372f1fa1d6fd22fd945f411c9a4caceab109cff27437
python -B -m unittest tests.retention tests.shared_storage tests.test_guarded tests.test_live_grant tests.test_backend_gate tests.test_audit tests.test_m1 tests.test_traceability tests.test_preflight tests.test_p7_relocation checks.test_host_controls checks.test_worker_review
```

## 129. 复核独立的暂存修复候选

[暂存修复复核清单](../../tests/p7/p7-retention-review.lock.json)保护 952 项。相对[交付前授权检查清单](../../tests/p7/p7-grant-lock.lock.json)新增[独立导出和回执核对](../../checks/retention_candidate.py)、[宿主采集](../../checks/retention_probe.py)、[工作区复核](../../checks/retention_controls.py)、[证明与资源复核](../../checks/retention_math.py)、[拒绝测试](../../checks/test_retention_candidate.py)和 7 份[新候选记录](../../checks/acceptance/evidence/e66ab50)。[工作进程复核](../../checks/worker_review.py)在各自版本核对登记项后复用同一计算过程。原历史台账与独立候选清单均不改动。

```powershell
python -B -m checks.freeze --expect 9c440e05d215784cd9fb9888443ee2b982bf39b2009a2ab4810cce5cd2838945
python -B -m unittest checks.test_retention_candidate checks.test_worker_review checks.test_frozen_terms checks.test_frozen_cost checks.test_close_business checks.test_host_controls tests.test_cost_review tests.test_traceability tests.test_m1 tests.test_preflight tests.test_audit tests.test_p7_relocation
```

## 130. 核对暂存修复候选的交付与回归

[交付与回归复核清单](../../tests/p7/p7-retention-delivery.lock.json)保护 958 项。相对[暂存修复复核清单](../../tests/p7/p7-retention-review.lock.json)新增[交付复核](../../checks/retention_delivery.py)、[回归复核](../../checks/retention_regression.py)、[拒绝测试](../../checks/test_retention_delivery.py)和 3 份[候选记录](../../checks/acceptance/evidence/e66ab50)。保留新旧输入标识、独立审计末端和复跑分母。复核按[重放指南](../guides/commands.md#26427-核对暂存修复候选的交付与回归)执行。

```powershell
python -B -m checks.freeze --expect dff8490f9ac9b7c4eaf68ba11df50405106f1ccf1b4e9695339d403f366f41cb
python -B -m unittest checks.test_retention_delivery checks.test_retention_candidate checks.test_worker_review checks.test_frozen_terms checks.test_frozen_cost checks.test_close_business checks.test_host_controls tests.test_cost_review tests.test_traceability tests.test_m1 tests.test_preflight tests.test_audit tests.test_p7_relocation
```

## 131. 核对空闲清理和虚拟机外备份恢复

[空闲清理复核清单](../../tests/p7/p7-retention-backup.lock.json)保护 962 项。相对[交付与回归复核清单](../../tests/p7/p7-retention-delivery.lock.json)新增[虚拟机内演练](../../checks/retention_drill.py)、[宿主复核](../../checks/retention_backup.py)、[拒绝测试](../../checks/test_retention_backup.py)和[合成恢复记录](../../checks/acceptance/evidence/e66ab50/backup.json)。复核按[重放指南](../guides/commands.md#26428-在空闲时检查暂存和恢复副本)执行。冻结候选的源码和登记用例不变。

```powershell
python -B -m checks.freeze --expect da9d46685e6729a058a0b07b2bd4b9255441e59df75a58400c8188fce8c7a89e
python -B -m unittest checks.test_retention_backup checks.test_retention_delivery checks.test_retention_candidate checks.test_worker_review checks.test_frozen_terms checks.test_frozen_cost checks.test_close_business checks.test_host_controls tests.test_cost_review tests.test_traceability tests.test_m1 tests.test_preflight tests.test_audit tests.test_p7_relocation tests.retention tests.test_guarded tests.test_live_grant
```

## 132. 核对限额队列的区域工作量

[队列区域工作量清单](../../tests/p7/p7-queue-work.lock.json)保护 964 项。相对[空闲清理复核清单](../../tests/p7/p7-retention-backup.lock.json)新增[队列工作量定理](../../formal/ORProof/QueueWork.lean)和[计费测试](../../tests/test_queue_work.py)，更新[表达式特化](../../formal/enclosure.py)和[队列证明](../../formal/queue_proof.py)。核对[限额搜索](../guides/commands.md#266-核对限额搜索)时按当前源码重新生成报告。M1 冻结候选及其验收记录不变。

```powershell
python -B -m checks.freeze --expect b27b70129ed92fe2dfc9cd0ff5f2e76e07d6d745887c510d9d95cd313cd63030
python -B -m unittest tests.test_queue tests.test_cost tests.test_cost_prefix tests.test_cost_review tests.test_cost_scans tests.test_box_search tests.test_frontier tests.test_m2 tests.test_queue_work tests.test_traceability tests.test_m1 tests.test_p7_relocation
```

## 133. 核对局部改进的终止和早停

[局部改进清单](../../tests/p7/p7-descent.lock.json)保护 966 项。相对[队列区域工作量清单](../../tests/p7/p7-queue-work.lock.json)新增[局部改进定理](../../formal/ORProof/Descent.lean)与[拒绝测试](../../tests/test_descent.py)，更新[反转证明](../../formal/reversal.py)及[程序核验入口](../../library/two_opt.py)。按[重放指南](../guides/commands.md#218-区段反转与旅行商局优)区分可行暂停与完整扫描。

```powershell
python -B -m checks.freeze --expect 138049bcfab529813f277e20d228e15527a7554910eb06883f1ae8f02769a167
python -B -m unittest tests.test_descent tests.test_two_opt tests.test_contracts tests.test_regions tests.test_audit tests.test_traceability tests.test_m1 tests.test_p7_relocation tests.test_queue_work
```

## 134. 核验实区间多项式

[实区间多项式清单](../../tests/p7/p7-real-bounds.lock.json)保护 972 项。相对[局部改进清单](../../tests/p7/p7-descent.lock.json)新增[候选与分段搜索](../../core/analysis/polynomial.py)、[Lean 定理](../../formal/bridge/RealBounds.lean)、[独立核验](../../formal/polynomial.py)、[重放入口](../../frontends/polynomial.py)、[常规测试](../../tests/test_polynomial.py)和[Mathlib 测试](../../tests/mathlib_polynomial.py)。按[命令指南](../guides/commands.md#2621-核验实区间多项式)准备依赖并核对原始文件。本机四次例与二次例的报告摘要分别为 `0f9f029e11bced5ec29c277b2d907196640a835a7c06eb842b368f58460018fe` 和 `3468b1326c6e8b82ccb66778b65aae58a453267f94f49769e4403ced89225443`。更换编译依赖后应在新路径重新生成报告并独立保存摘要。

```powershell
python -B -m checks.freeze --expect 6f3e8d4615f3408824098497200aa8733c105240bfe5a2232fe392daede59f26
python -B -m unittest tests.test_polynomial tests.mathlib_polynomial tests.test_scopes tests.test_vector_order tests.test_audit tests.test_m2 tests.test_traceability tests.test_m1 tests.test_p7_relocation checks.test_frozen_terms checks.test_retention_candidate
```

## 135. 核验有限历史上的策略

[有限历史策略清单](../../tests/p7/p7-history-policies.lock.json)保护 979 项。相对[实区间多项式清单](../../tests/p7/p7-real-bounds.lock.json)将[情景划分与核价](../../core/analysis/scopes.py)分离，新增[策略表](../../core/analysis/histories.py)、[Lean 定理](../../formal/ORProof/Histories.lean)、[核验器](../../formal/histories.py)、[重放入口](../../frontends/histories.py)、[采购问题](../../examples/scopes/two-stage.json)、[候选](../../examples/scopes/two-stage-candidate.json)和[测试](../../tests/test_histories.py)。按[命令指南](../guides/commands.md#2622-核验有限历史上的策略)重放。本机两阶段采购的指定候选与自动求解报告摘要分别为 `5ebade91d9aa392f049dd72df49d6063ff35d14a7bc45262560629c5dd2f2602` 和 `b5b0c32243c638dd29e494be50ce2f3d6c0cdaaa000d477a770f9b1430c25e99`。

```powershell
python -B -m checks.freeze --expect 564c723e93e7a9ae12f9a375d4a8e910cd3bfbe8c335d5b062328ff95f5de5f3
python -B -m unittest tests.test_histories tests.test_scopes tests.test_polynomial tests.test_information tests.test_recourse tests.test_semantics tests.test_m2 tests.test_audit tests.test_traceability tests.test_m1 tests.test_p7_relocation checks.test_modeling_review checks.test_frozen_terms
```

## 136. 核验有限阶段的递推

[有限阶段递推清单](../../tests/p7/p7-bellman.lock.json)保护 987 项。相对[有限历史策略清单](../../tests/p7/p7-history-policies.lock.json)拆分了[模型校验与逆推](../../core/analysis/scopes.py)，让[历史策略入口](../../frontends/histories.py)和[阶段递推入口](../../frontends/bellman.py)共用[报告绑定与重放](../../frontends/scope_proof.py)。新增[策略表](../../core/analysis/bellman.py)、[通用定理](../../formal/ORProof/Bellman.lean)、[核验器](../../formal/bellman.py)、[维护模型](../../examples/scopes/maintenance.json)、[指定候选](../../examples/scopes/maintenance-candidate.json)及[回归测试](../../tests/test_bellman.py)。按[命令指南](../guides/commands.md#2623-核验有限阶段的递推)重放。本机维护例指定候选和自动求解报告的摘要分别为 `adb5661cef84780b16da08350cf32fdd8b1cd4b783ef8068fa0747d1f854abfb` 和 `e51cfb4ba3caba0e22f60d2745c667760741b44b954a1e48fd321880712cf22c`。

```powershell
python -B -m checks.freeze --expect 22f5c67eb0e02245c722218c73e5f6d02d94f6269031a9b466aedf05f8b33f21
python -B -m unittest tests.test_bellman tests.test_histories tests.test_scopes tests.test_knapsack_proof tests.test_dynamic_keys tests.test_loop_frames tests.test_loop_kernel tests.test_m2 tests.test_audit tests.test_traceability tests.test_m1 tests.test_p7_relocation checks.test_modeling_review checks.test_frozen_terms
```

## 137. 核验共享容量分解

[共享容量分解清单](../../tests/p7/p7-benders.lock.json)保护 994 项。相对[有限阶段递推清单](../../tests/p7/p7-bellman.lock.json)新增[分解与独立复算](../../core/analysis/decomposition.py)、[割与区域覆盖定理](../../formal/ORProof/Benders.lean)、[Lean 核验](../../formal/decomposition.py)、[重放入口](../../frontends/decomposition.py)、[三设施模型](../../examples/scopes/depots.json)、[可行候选](../../examples/scopes/depots-candidate.json)和[专项回归](../../tests/test_decomposition.py)。按[命令指南](../guides/commands.md#2624-核验共享容量分解)重放。本机三设施例的指定候选和自动求解报告摘要分别为 `30d925140a29c54ce17a149d5a1056a132a250f8502bc3fe1b554ee90b112379` 和 `8bca98209bdc89d6776c2fc102c1ecc702888c7cbbbd4479574fbd3194db807d`。24 处同价设施的报告摘要为 `337848ac4f21b7c5407d51b9266ef6b26b7573188020ce84aaed60ef686823ba`。下列回归需要[锁定的 Mathlib 桥接环境](../../formal/README.md#4-可选-mathlib-扩展)。

```powershell
python -B -m checks.freeze --expect 3664281c874dd6fe9a761a893a8c3332b522f578ebc37195e3b0e209f3b749ac
python -B -m unittest tests.test_decomposition tests.test_scopes tests.test_flow tests.test_p7_flow_proof tests.test_p7_shipping tests.test_p7_facility tests.test_bellman tests.test_histories tests.test_polynomial tests.mathlib_polynomial tests.test_m2 tests.test_audit tests.test_traceability tests.test_m1 tests.test_p7_relocation checks.test_modeling_review checks.test_frozen_terms
```

Table 137-1. 七类扩展最小例的本机报告摘要。各例均指定同名候选文件，重放使用首次输出的摘要。

| 输入 | 核验入口 | 摘要 |
| --- | --- | --- |
| `facility` | `frontends.decomposition` | `4a6805b8ce9cc6b558a78cabe396f722c661fbdffe6c6726d281fa3fe11a8c2c` |
| `depots` | `frontends.decomposition` | `30d925140a29c54ce17a149d5a1056a132a250f8502bc3fe1b554ee90b112379` |
| `single-item` | `frontends.bellman` | `bbb59a5326f9dada443a181a5d4a1ed30835398072f1cb8da27f217755bb7680` |
| `expected` | `frontends.histories` | `4cb9ddb4a244094b830c543784eca78da12d63f73a8266c9d7dd2dceb20d766a` |
| `inventory` | `frontends.histories` | `7b0fe10909314783003dd2b483551d706aa5604d10d14a3d1daf4f2493df960d` |
| `online` | `frontends.histories` | `ea006f4a91953b62eb4d1423b75dbbe42f289e11fa6cf4901ab14cb96af0b5fa` |
| `quartic` | `frontends.polynomial` | `b4a87dd950294b5fd93e57b76e72c043976fbe7286ebc2eb021fb321af998fe2` |
| `quadratic` | `frontends.polynomial` | `141064b66c2de547390751e571e3bdb8a9e7b7162d04b1af6118fecc828800f6` |

## 138. 核验排程承诺与产能观察

[排程观察清单](../../tests/p7/p7-observation-timing.lock.json)保护 1001 项。相对[共享容量分解清单](../../tests/p7/p7-benders.lock.json)新增[产能分组](../../core/analysis/timing.py)、[原排程定理](../../formal/ORProof/Timing.lean)、[证明生成](../../formal/timing.py)、[重放入口](../../frontends/timing.py)、[事后候选](../../examples/production/periods-ab-policy.json)、[事前候选](../../examples/production/periods-bc-policy.json)和[回归](../../tests/test_timing.py)。按文件摘要逐项回退到 994 项的旧清单。原始任务和旧证明保持不变，复验须使用与报告相符的版本。

```powershell
python -B -m checks.freeze --expect 6fc995f6b87493a3f657f8714d6b324768f6ff8d929fbce2751ced4ebcdddc08
python -B -m unittest tests.test_timing tests.test_fixed_binding tests.test_information tests.test_recourse tests.test_scopes tests.test_histories tests.test_audit tests.test_m2 tests.test_m1 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms tests.test_delivery_link
```

Table 138-1. 两班排程的本机报告摘要。重放从首次运行的标准输出取得摘要，重新读取六份导入并核验原合同与时点对照。

| 任务 | 策略来源 | 摘要 |
| --- | --- | --- |
| `periods-ab` | 指定阶段 2 | `090318c7fb3a8d3f14f5c6f448114949935ee4d66f1869430ec82ec84bc515fe` |
| `periods-bc` | 指定阶段 0 | `1c334760adf6afeff84db062fe293174e3f1059bf39ae1956ea796b97bc31004` |
| `periods-ab` | 自动生成 | `c3f35e0fbe98a1e22f5c7b80a4a135b7a76a5e4633d92467470e580621b2f439` |
| `periods-bc` | 自动生成 | `c2c4b06b7adbf2cd946e771884da4136309b4da17e138926566a7f2b315fec20` |

## 139. 核验单循环执行路径与步数

[单循环执行清单](../../tests/p7/p7-path-execution.lock.json)保护 1007 项。相对[排程观察清单](../../tests/p7/p7-observation-timing.lock.json)新增[执行事件提取](../../core/analysis/path_execution.py)、[路径枚举与成本定理](../../formal/ORProof/PathExecution.lean)、[程序证明生成](../../formal/path_execution.py)、[审查与重放](../../frontends/path_execution.py)、[任务引用](../../examples/program/obligations/execution.json)和[回归](../../tests/test_path_execution.py)。按精确摘要核对后可还原上一版 1,001 项清单。

```powershell
python -B -m checks.freeze --expect f8e3c63b6f479cedcc15426de5994c908353c282109bd4e5980c264f1ba1bf05
python -B -m unittest tests.test_path_execution tests.test_obligations tests.test_program tests.test_loop_kernel tests.test_loop_frames tests.test_source_program tests.test_reachability tests.test_transition tests.test_audit tests.test_m1 tests.test_m2 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms
```

首次在开发清单 `9dac59ff11295442a8c2d5dcc61a7113cfd0b474c7fc6296cee97206afc4d161` 下运行 107 项，106 项通过，1 项失败。`test_changed_score_reuses_family_but_recomputes_preferred_path` 要求全动作合同中的固定选择器标识发生变化，实际两者均为空。按[动作量词](../detailed-design.md#45-离线整数单循环的路径证明)，固定选择器标识只在 `fixed` 合同中绑定。修订后在该合同下核验标识变化，在 `all` 合同下核验主体、证明依赖与默认动作变化。又加入写入计费检查。以下记录只属于更新后的清单。

Table 139-1. 单循环执行的本机报告摘要。输入容量依次为 2 和 4。每行单独保存首次输出摘要，重放使用原输入和相同版本。

| 程序 | 默认步数 | 默认写入 | 报告摘要 |
| --- | --- | --- | --- |
| `base.orp` | 8、12 | 4、6 | `5f70c70cec649b0f8c22eefd0d6962d486a67b142a8aa78c66f606552386116d` |
| `prefer_two.orp` | 8、8 | 4、4 | `8ceef4ec2f6c3efc177df10a4d4fe67bbfee46a574d01ca35557b5924e046036` |
| `fallback.orp` | 9、8 | 4、4 | `28b9c920be210f338234eaa8bd8968cdd786d202107eea4335b32c8070df02ed` |
| `mixed.orp` | 7、16 | 3、6 | `a931b8432120fca69f0c300e3421151769e2c238a0f0c11d5c658b714deab2b8` |

前两行见[操作指南](../guides/commands.md#2431-核验单循环执行路径与步数)。后两行使用[回归测试](../../tests/test_path_execution.py)中的候选生成方式。以仓库中的 LF 原文为准，分别作为 `--candidate` 重新核验。

```python
from pathlib import Path
from tests.test_obligations import BASE, GUARD

fallback = GUARD.replace("    if delta", "    else\n      update delta = 1\n    if delta")
mixed = BASE.replace("    if delta == 1", "    assert 1 <= delta\n"
                     "    if delta == 1 and capacity == 2\n      return x = 1\n    if delta == 1")
mixed = mixed.replace("update count = count + delta", "update delta = 0, count = count + delta")
for name, text in [("fallback", fallback), ("mixed", mixed)]:
    with (Path(".tools") / (name + ".orp")).open("xb") as out:
        out.write(text.encode("utf8"))
```

另用容量 0 到 19、37 和 10,000,000 核对解释器。令 $n=\min(7,\lfloor c/2\rfloor)$。前两版按升序枚举和为 $n$ 的所有 1、2 序列。序列长 $k$ 时应有 $4+4k$ 步与 $2+2k$ 次写入。回退版将 $n$ 写成 $2q+r$，选 $q$ 次 2，再按余数决定是否回退，对应 $4+4q+5r$ 步与 $2+2(q+r)$ 次写入。混合版在容量 2 时提前返回，计 7 步、3 次写入。其余输入计 $4+6k$ 步，遇到动作 2 时并行更新再多计一次写入。四版分别核对 234、234、22、234 条路径，并逐个输入另查默认执行。此项只作宿主差分检查。

## 140. 核验调用栈与嵌套循环

[调用栈执行清单](../../tests/p7/p7-stack-execution.lock.json)保护 1012 项。相对[单循环执行清单](../../tests/p7/p7-path-execution.lock.json)新增[定型程序解码](../../formal/ORProof/StackDecode.lean)、[调用栈语义和唯一性证明](../../formal/ORProof/StackMachine.lean)、[证明生成](../../formal/stack_machine.py)、[任务核验](../../frontends/stack_machine.py)和[回归](../../tests/test_stack_machine.py)。迁移测试按路径和摘要排除这五项，恢复 1,007 项旧清单并逐项核对历史版本。

```powershell
python -B -m checks.freeze --expect eeba8311d47e9b3f9a8e49bc2efb650d921c4d222524521f2debd6c505962dc2
python -B -m unittest tests.test_stack_machine tests.test_program tests.test_loop_frames tests.test_run_correspondence tests.test_local_proofs tests.test_knapsack_proof tests.test_source_program tests.test_task_cost tests.test_audit tests.test_m1 tests.test_m2 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms
```

开发期首次运行七项调用栈测试，四项通过，两项失败，一项超时。内核拒绝记录后，诊断阶段再次展开完整计算。保留原命题和内核判定，将二次展开改为显式失败提示。修订后八项调用栈测试均通过。本版分组回归共运行 100 项，均通过，另有 `tests.test_run_correspondence` 在初始化时因 `analysis/scopes.py` 摘要变化中断，不能记作整组通过。

Table 140-1. 调用栈执行报告的首次输出。第一行同时核对原程序和 `pack-changes.json` 中的修订，二者计数相同。其余三行只使用原任务。

| 任务 | 步数 | 读 / 写 | 比较 | 下标更新 | 峰值栈深 / 局部向量单元 | 报告摘要 |
| --- | --- | --- | --- | --- | --- | --- |
| `pack` | 286 | 1080 / 89 | 374 | 3 | 6 / 5 | `7d91e1a1c79e19cd0303f4cbbca89523feb8b79d4a0a6cfa2d9ae6dee083dd66` |
| `pack-table` | 370 | 1422 / 358 | 250 | 58 | 1 / 71 | `21a628f762d2c195b74e0e2428d39150dc8a9285e404d9ca0265cc346e99601e` |
| `pack-scan` | 24 | 89 / 18 | 24 | 3 | 1 / 5 | `e87af561d121c8b5d28fbd3273ca085a7bc2a80c0f618020251246fc0bfce629` |
| `pack-swapped` | 297 | 1174 / 95 | 403 | 3 | 6 / 5 | `15d163ed77aad39bbebb18f686d9a56eadf3625db99d33c66de10946a9a46962` |

四份报告在新进程中重放一致。命令行拒绝错误基线、动作选择、异任务修订、漏交修订，以及少报局部向量峰值后重算摘要。另对[相互递归用例](../../tests/test_stack_machine.py)逐一输入容量 $c=0,\ldots,47$。设 $n=\min(7,\lfloor c/2\rfloor)$，$d=\sum_{j=0}^{n-1}(c-2j)$。宿主执行的返回值为 $n$，共有 $4+12n+3d$ 步、$2+7n+d$ 次写入、$1+d+n$ 次调用。若 $n=0$ 则栈深峰值为 1，否则为 $c+2$。这 48 次对照只检查解释器，容量 0、4、5 另有 Lean 核验。

表格程序有 5 行递推，每行 11 列，32 个单元满足当前物品可放入的条件，回溯选中 3 件物品。预处理、计算、后处理及核验分别计 4、$2+5(4+5\times11)+32=329$、$5+5\times5+3=33$ 和 4 步。下标更新共 $55+3=58$ 次，局部向量峰值为 $6\times11+5=71$ 个单元。

### 140.1 合并后的调度观测复核

在提交 `c41f7e2` 上发现历史调度对照仍要求最早的情景模块摘要。公开调度程序不依赖后续加入的多项式、历史策略、阶段递推、共享容量分解、观察时点和单循环执行分析。按[版本清单](../../tests/p7/relocation.py)核对这六项的精确摘要，按阶段递推、历史策略的逆序还原情景模块摘要，再检查历史解释器身份。缺少任一文件、替换摘要或混入旧情景模块都会被拒绝。原始回执、运行中解释器和 1,012 项受保护清单均未改动。

Table 140-2. 调度测试扩展的版本变化。

| 文件 | 修订前 | 修订后 |
| --- | --- | --- |
| [复核器](../../tests/p7/jsp_replay.py) | `902d34de59f358a397ffbd879508aee0e36466b926f569c7ab5275a94c3dbfb8` | `330f18a5e37f0ed8a81aafe640fa7113c8a75f6a04409a0b003910ca263f884c` |
| [拒绝测试](../../tests/test_p7_jsp_replay.py) | `042f142d24c1126abb9adc3895b921b33bdf56183d4a8d8d6440de30cd6f2519` | `81f88947d47163b79c30be1a22ac0531c940498841542c86d1d2bd2b87a67618` |

修订后重跑第 140 节列出的测试，连同以下三项共 108 项通过。

```powershell
python -B -m unittest tests.test_p7_jsp_replay.ReportInput.test_exact_archive_inventory_with_domain_observer tests.test_p7_jsp_replay.ReportInput.test_only_strict_finite_bounded_json tests.test_p7_jsp_replay.ReportInput.test_event_sweep_requires_every_operation_and_half_open_intervals
```

按[跨环境对照命令](../guides/commands.md#235-公开作业车间基准与跨问题方法迁移)复算 52 次调度执行、选型和 B03 的两条执行。主报告摘要为 `a2b9c1e4110ad362b2fea1af55361211329e557ca2980170ce892aee9a927c50`，修复报告摘要为 `e39ad13c77a1a2229b71e489826cda6418e63a0c1e04d94ef27dd7a10e169bb5`。完整源码标识为 `dbf3091c1d076fa7f515aa7cb868d7073ac27a572cc7a54c0cffad7a16a332b8`，本机对照标识为 `242692b353926c6e76c194cc5d06dcb632817c8e09cbcb06cb01778371a2e4ec`。另起进程重放一致。两边的执行身份分别保留，不授予原环境重放结论。

## 141. 核验含选择的完整执行树

[分支执行树清单](../../tests/p7/p7-stack-paths.lock.json)保护 1017 项。相对[调用栈执行清单](../../tests/p7/p7-stack-execution.lock.json)新增[分支执行关系与覆盖定理](../../formal/ORProof/StackPaths.lean)、[证明生成器](../../formal/stack_paths.py)、[分批派工程序](../../examples/program/batches.orp)、[任务](../../examples/tasks/schedule-batches.json)和[反例测试](../../tests/test_stack_paths.py)。修订[公共计费](../../formal/ORProof/StackMachine.lean)、[控制流解码](../../formal/ORProof/StackDecode.lean)和[任务入口](../../frontends/stack_machine.py)。[迁移测试](../../tests/test_p7_relocation.py)逐项核对五项新增和三项修改，复原上一版 1,012 项清单。

```powershell
python -B -m checks.freeze --expect f496441bc5603735c18785602c613d75ed764fb9e8a102bf7d43ca6b348ec57c
python -B -m unittest tests.test_stack_paths tests.test_stack_machine tests.test_program tests.test_loop_frames tests.test_run_correspondence tests.test_local_proofs tests.test_path_execution tests.test_knapsack_proof tests.test_task_cost tests.test_audit tests.test_m1 tests.test_m2 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms
```

本版 114 项定向回归通过。并行测试期间，首次启动 `pack-scan` 在 `/baseline` 收到 `E_EVIDENCE`，未生成报告。复核时受保护文件未变，旧清单与上一提交逐字节一致。[评分依赖测试](../../tests/test_local_proofs.py)会在仓库根目录临时写入固定动作合同。复现时等回归退出再生成报告，保持完整清单检查开启。以下扫描报告来自单独重跑。五份成功报告均在独立进程中按首次输出的摘要重放一致。

Table 141-1. 执行树报告。两版任务按修改前后顺序列出首选路径下标。分别使用 `schedule-changes.json` 和 `pick-delete.json`，其余任务不提供修订。

| 任务 | 每版路径数 | 首选下标 | 最大步数 | 报告摘要 |
| --- | --- | --- | --- | --- |
| `schedule` | 4 | 0、3 | 28 | `c58987a21cbf33dbf0850da5619304cbe96cacdccf566feb64c8b9d68b0731f2` |
| `schedule-batches` | 4 | 0 | 25 | `e5844336bb5bce270708019ecc2f241d98d38d852701515c40d0ab5a3daaa32c` |
| `pick-all` | 2 | 1 | 7 | `2c08f5b272e05c3eefd8085ced37f63a25f9e7e8373f36532ce04d7720818952` |
| `pick-fixed` | 1 | 0、0 | 7 | `359e605378756cc8fb98fc8fc492ee1f0edf17edf3d97c6678cde0a0939bea1d` |
| `pack-scan` | 1 | 0 | 24 | `54b3451b5c6af39a02d49955f6351828eb46725fe0f6e911a6b7e2947b964a55` |

另查六个拒绝用例。旧清单、删光动作且没有回退、跨合同修订、跨合同报告、删去非首选路径再重算摘要和旧格式报告均遭拒绝。已有报告未被覆盖。直接提交给 Lean 的[反例](../../tests/test_stack_paths.py)另覆盖伪造合法动作、替换首选、删去断言失败的后继、重复路径、错误出口或成本、虚报最大步数和伪造回退。

对分批派工独立枚举长度 $n=0,\ldots,4$、每项时长取 0、1、2 的 121 个序列。逐一列出全部二元方案，只保留每次都选取当前最低负载机器的方案。设批数 $b=\lceil n/2\rceil$，派工前两台机器均有正负载的次数为 $f$。每个方案应有 $6+3b+3n+4f$ 步，写入 $4+5n+b+f$ 次。对照共 511 条解释器路径及各输入的默认执行。该穷举检查宿主实现，Lean 的分批派工回执只覆盖任务给出的三项输入。

## 142. 核验标量程序族的终止与步数

[标量程序族成本清单](../../tests/p7/p7-family-cost.lock.json)保护 1025 项。相对[分支执行树清单](../../tests/p7/p7-stack-paths.lock.json)新增[组合定理](../../formal/ORProof/FamilyCost.lean)、[证明生成器](../../formal/family_cost.py)、[系数搜索](../../formal/potentials.py)、[命令入口](../../frontends/family_cost.py)、[回归](../../tests/test_family_cost.py)及[递归](../../examples/program/obligations/recursive.orp)、[嵌套](../../examples/program/obligations/nested.orp)、[组合](../../examples/program/obligations/combined.orp)三个程序。修改[栈编码](../../formal/stack_machine.py)以接收已定型的程序和输入。[局部证明测试](../../tests/test_local_proofs.py)改用内存中的完整导入快照，避免并行测试写入临时合同引起清单变化。前版清单逐字节归档，迁移测试核对八项新增与两项修改。

```powershell
python -B -m checks.freeze --expect 6348bced6a302e4851581b92f6470765bc0fd95e3f4f176983905797baeff2cc
python -B -m unittest tests.test_family_cost tests.test_stack_paths tests.test_stack_machine tests.test_program tests.test_loop_frames tests.test_run_correspondence tests.test_local_proofs tests.test_path_execution tests.test_knapsack_proof tests.test_task_cost tests.test_audit tests.test_m1 tests.test_m2 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms
```

本版 121 项定向回归通过。开发时，优先压低输入系数的搜索在无界输入上反复增加常数，64 轮仍未收敛。改成先最小化系数总和，再比较入口的输入系数及各项权重。早期 Lean 脚本的引入语法和换行错误已修正。带负数的最小化测试首次因自然数状态收到 `E_TYPE`，保留原写法的拒绝检查，正例改用整数初值。随后补齐空合取的证明，核对了 $-4$ 和 $8$ 两个端点。

Table 142-1. [程序族报告](../guides/commands.md#2653-核验标量程序族的终止与步数)。原程序不传候选，其余文件均在同目录。各列按容量 2、4 的顺序列出，分号分隔两组输入。五份报告均以首次输出的摘要在新进程中重建一致。

| 程序 | 路径步数 | 上界 | 报告摘要 |
| --- | --- | --- | --- |
| `base.orp` | 8；12、8 | 32；32 | `f1b747f68305ef5b888159d0df8272130a582c18ed6e45199f3ac66f8fcac361` |
| `recursive.orp` | 10；15、10 | 11；17 | `def74aa6b9a3af6398cceffae766cbc49ec17042d7ca568caf93b13c5e27be11` |
| `nested.orp` | 14；23、18 | 68；68 | `c7d63f18eef1a2970b0d0e0be34266beceec60659d69820a964e4a04b3aaa168` |
| `combined.orp` | 20、20；35、35、27 | 131；131 | `368e088b9eff6daa967ab8035389f704d17e0f694301082e2cccea6efc235d5b` |
| `prefer_two.orp` | 8；12、8 | 32；32 | `e2b8232657a45caa832edd19226e9b82d466eafea3ca4caa3ef88d4fe05bfc44` |

旧基线、跨程序替换和调低容量系数后重算摘要均收到 `E_EVIDENCE`。只在容量 11 时返回零的修订通过两条回归输入，在族级核验收到 `E_PROOF`。`guard.orp` 和 `missing.orp` 均收到 `E_COVERAGE`。六次拒绝都未写入或覆盖报告。另在 Lean 中核对了下调预算、同一段连续调用两次却只支付一次、下降量不变和辅助过程后置条件过强等反例。把容量 4 换成 5 虽保持返回值与步数不变，输入等式仍拒绝这次替换。

独立枚举容量 $c=0,\ldots,19$，令 $m=\min(7,\lfloor c/2\rfloor)$。长度为 $k$ 的二元动作序列中，每次尝试取一对或两对。递归程序须恰好取完 $\lfloor c/2\rfloor$ 对，嵌套程序须恰好取完 $m$ 对。组合程序每次申请不得超过剩余槽位，可按剩余容量截短最后一批，到达 $m$ 后不得再选。三者步数依次为 $5+5k$、$5+5k+4m$、$5+8k+7m$。与解释器逐条核对动作、步数、最优决策 $m$ 及入口上界，分别有 286、192、232 条路径。此对照用于检查实现，程序族的量词由 Lean 定理给出。

## 143. 核验任意长度向量的单次扫描

[向量扫描清单](../../tests/p7/p7-vector-fold.lock.json)保护 1037 项。相对[标量程序族成本清单](../../tests/p7/p7-family-cost.lock.json)新增[向量组合定理](../../formal/ORProof/VectorFold.lean)、[定型程序提取](../../formal/vector_fold.py)、[回归测试](../../tests/test_vector_fold.py)及[扫描](../../examples/program/obligations/scan.json)和[选择](../../examples/program/obligations/select.json)的九份任务文件。修改[分析目标](../../core/analysis/spec.py)、[点核对](../../core/analysis/evidence.py)、[解释器](../../core/program/runtime.py)和[证明入口](../../frontends/family_cost.py)。上一版清单逐字节归档，迁移检查逐项拒绝遗漏或未审查的变动。下列命令覆盖本机可执行的定向回归。

```powershell
python -B -m checks.freeze --expect 0d37b744d1ff422d5202e173037d8e88d6f74c39e6ef94618864e64a9a708bb9
python -B -m unittest tests.test_vector_fold tests.test_family_cost tests.test_stack_paths tests.test_stack_machine tests.test_program tests.test_loop_frames tests.test_run_correspondence tests.test_local_proofs tests.test_path_execution tests.test_knapsack_proof tests.test_task_cost tests.test_audit tests.test_m1 tests.test_m2 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms tests.test_analysis tests.test_contracts tests.test_analysis_bounds tests.test_p7_jsp_replay.ReportInput.test_only_strict_finite_bounded_json tests.test_p7_jsp_replay.ReportInput.test_exact_archive_inventory_with_domain_observer tests.test_p7_jsp_replay.ReportInput.test_event_sweep_requires_every_operation_and_half_open_intervals tests.test_p7_jsp_archive tests.test_p7_jobs tests.test_p7_weighted tests.test_revision_source tests.test_source_program tests.test_extension
```

[复现说明](../guides/commands.md#2654-核验任意长度向量的单次扫描)给出入口与输入。首次 Lean 构建时，批量计步的减法等式未能自动化简，改成显式证明等式。首次绑定可行性任务时，分析入口仅支持数值比较，收到 `E_CHOICE`。现已把可行性作为独立目标，同时保留把同一程序换成最优性合同时的反例。

Table 143-1. 六份报告均按首次输出的摘要在新进程中重放一致。前五行输入长度依次为 0 和 3，末行容量依次为 2 和 4。步数取该次输入的最长路径。

| 程序 | 路径数 | 实际步数 | 证明上界 | 报告摘要 |
| --- | --- | --- | --- | --- |
| `scan` | 1、1 | 6、17 | 6、18 | `c13188f97a2168bab62ddc4e7458af54a43b2c869108d02bdd3148cc46707f30` |
| `select` | 1、2 | 5、14 | 5、14 | `cbfbfa5b29e20509e5d9f1c90ddbc3b95432ff78e024ac906208c20af3225d9f` |
| `select` 反转评分 | 1、2 | 5、14 | 5、14 | `c4f9f32a509e6b5bc85e8fa676a6ec43ed7870d49f65ab90fabcde709f99d267` |
| `select` 改用条件分支 | 1、1 | 4、14 | 4、16 | `98d0f8bd380865a4a9eb84d85d072b3e974b1a78f0049586327c171a43fcd250` |
| `select` 空集回退 | 1、1 | 5、16 | 5、17 | `eab5ab75a5581cbdec91eaf64d4b7f5c28f7c7f219d82030157cc9ac3eb51225` |
| 第 142 节的 `combined.orp` | 2、3 | 20、35 | 131、131 | `e6f5bd72fa0acbb78caae1de8a6e9e45c14da404a1da4e5c9c0548d5bae03875` |

条件分支版本按以下原文保存为 UTF-8，行尾用 LF，保留最后一个换行。使用 `select.json` 并指定该候选。两种评分版本均覆盖两个最优解。换用条件分支后只在收益严格为正时取 1。

```text
program v1

algorithm Mark() implements host
  state mask = fill(n, 0)
  state pos = 0
  while pos < n invariant pos <= n decreases n - pos
    if 0 < gain[pos]
      update mask[pos] = 1
    update pos = pos + 1
  return x = mask
```

空集回退版本只把原 `select.orp` 中的 `choose` 一行替换为以下三行。

```text
    choose take in range(2) where take == 1 and 0 < gain[i] prefer take
    else
      update take = 0
```

七次命令行反例均遭拒绝，未写入或覆盖报告。旧基线、替换评分、删除第二个最优解后重算摘要、把可行性改为最优后重算摘要均收到 `E_EVIDENCE`。写零却增加用量和只在长度 9 时放入错误动作均收到 `E_PROOF`。读取下一项的用例原预计在提取时收到 `E_ENCODING`，命令实际先执行回归输入，因越界在 `/cases` 收到 `E_COVERAGE`，首次外部断言失败。直接调用提取器的拒绝测试仍检查 `E_ENCODING`。

另用整数决策域 $\{-1,0,1\}$ 核对最小化。令 $p$ 为整数价格向量，目标为 $\sum_i x_i p_i$。动作 $a$ 取 0、1、2，写入 $x_i=a-1$。价格为零时允许全部动作，正价只允许 0，负价只允许 2。价格 $[-4,0,8]$ 的三条最优路径各用 14 步。直接生成并审计 Lean 模块，族级步数上界为 $5+3n$。

另对长度 0 至 4 的向量独立穷举。背包重量取 0、1、3，容量取 0 至 4，按字典序取最大的可行二元向量，对照 605 组扫描结果。设入选项数为 $k$，实测步数均为 $6+3n+k$。收益选择的每项取 $-3,0,4$，穷举全部可行向量的目标值。两种评分均核对 121 组输入的 341 条路径，条件分支版本另有 121 条路径。三者同时核对默认选择和步数。

**宿主工作量。** 直接将 $6+4n$ 作为 `fuel` 时，三个长向量均提前收到 `E_FUEL`。[解释器](../../core/program/runtime.py)还对表达式访问和向量初始化扣减工作量。对当前扫描源文，初始化扣 $7+n$，每次循环头扣 13，条件和游标更新扣 11，入选时另扣 7，退出断言和返回扣 6。使用 $26+25n+7k$ 在 `limit=1` 下运行并重放，少给一个单位时均收到 `E_FUEL`。令第 $i$ 项重量为 $(17i+3)\bmod 29$，价值为 $(9i+11)\bmod 31-15$，下标从 0 开始。三个长度、容量、入选项数、步数分别为 $(257,0,9,786)$、$(1024,1536,143,3221)$ 和 $(4096,65536,4096,16390)$。这是实现对照，Lean 的上界只涉及指令步数。

**历史排程。** 首轮 40 项中两项因解释器源码身份变化未通过。逐文件审查可行性分支，限定[历史投影](../../tests/p7/jsp_replay.py)只接收原比值任务，按精确摘要还原三份历史文件的标识。首次扩大回归时两份重放测试文件的开发清单仍指向旧版，导致迁移、归档及预选检查失败。更新两项审查记录后复查通过。严格重放中的 `ReportInput.test_project_only_reviewed_interpreter_sources` 和 `JSPReplay.setUpClass` 仍在 `/runtime` 拒绝本机 Python 构建，后者阻断类内六项。复验原环境时执行 `python -B -m unittest tests.test_p7_jsp_replay`。

按[跨环境流程](../guides/commands.md#235-公开作业车间基准与跨问题方法迁移)使用[第 140.1 节](#1401-合并后的调度观测复核)的两份原始报告摘要，完整源码标识为 `cdf5dccc7f3197889e78d1b720808b5f54067186693f19cad63a6b4587f60774`。新建与重放均核对 52 次执行和 B03 对照，报告标识为 `18662db3c4870e56e990963095892f8975c874d6e5968196cb957e15b454f268`，结论为 `observations_match`，原环境重放仍为 `not_claimed`。

## 144. 核验跨项比较与直接执行

[跨项比较清单](../../tests/p7/p7-prefix-comparison.lock.json)保护 1052 项。相对[向量扫描清单](../../tests/p7/p7-vector-fold.lock.json)新增[前缀比较定理](../../formal/ORProof/PrefixComparison.lean)、[关系生成器](../../formal/prefix_comparison.py)、[比较测试](../../tests/test_prefix_comparison.py)及[容量](../../examples/program/obligations/sizes.json)和[配额](../../examples/program/obligations/quota.json)的十二份输入与源文。修改[向量提取](../../formal/vector_fold.py)、[命令入口](../../frontends/family_cost.py)与[向量测试](../../tests/test_vector_fold.py)，无删除。

```powershell
python -B -m checks.freeze --expect 52d9d15057e4ef37932019f6af10fc6ee5ef2859b048d2a6f79068a0fafcdd55
python -B -m unittest tests.test_prefix_comparison tests.test_vector_fold tests.test_family_cost tests.test_stack_paths tests.test_stack_machine tests.test_program tests.test_loop_frames tests.test_run_correspondence tests.test_local_proofs tests.test_path_execution tests.test_knapsack_proof tests.test_task_cost tests.test_audit tests.test_m1 tests.test_m2 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms tests.test_analysis tests.test_contracts tests.test_analysis_bounds tests.test_p7_jsp_replay.ReportInput.test_only_strict_finite_bounded_json tests.test_p7_jsp_replay.ReportInput.test_exact_archive_inventory_with_domain_observer tests.test_p7_jsp_replay.ReportInput.test_event_sweep_requires_every_operation_and_half_open_intervals tests.test_p7_jsp_archive tests.test_p7_jobs tests.test_p7_weighted tests.test_revision_source tests.test_source_program tests.test_extension
```

[复现命令](../guides/commands.md#2655-核验跨项比较与直接执行)列出前四组任务，后两组沿用第 143 节的输入与源文。六份报告均另开进程按留存摘要重放。使用本机 Python 和 Lean 4.19.0。历史工作区导出仅在测试进程内设置 `core.autocrlf=true`。

Table 144-1. 各输入的路径数、最长路径步数、证明上界与报告摘要。

| 程序 | 路径数 | 实际步数 | 证明上界 | 报告摘要 |
| --- | --- | --- | --- | --- |
| `sizes` | 1、2、1 | 6、12、18 | 6、12、18 | `fc254126013e514f18f2683ee0d851c8e403ce726b1e57bea52488f5150ca21d` |
| `quota` | 1、1 | 15、15 | 17、17 | `78622c6045b5dc24af9b2faa2455625996c1dd05e871c831f6a792ef10e3d1ff` |
| `sizes` 反转评分 | 1、2、1 | 6、12、18 | 6、12、18 | `9238b40f4d4d36731af4a2654d3a4b5ddbdddf104f63b35cd44bf6ee0bfc0a7a` |
| `sizes` 换用 `pack_scan` | 1、1、1 | 6、14、21 | 6、14、22 | `9838324c59ec17bec5a4c91bd3f207971b7952abca560dde455ce9f0587b6172` |
| `select` | 1、2 | 5、14 | 5、14 | `71328032a4b0bd4f07b126f4d564d004ad24f06370658df712929a57b2ec5fcc` |
| `execution` 换用 `combined` | 2、3 | 20、35 | 131、131 | `12e6fbb2ac99a9f5ae6043c5d1c73ccc329a4f8a8a3767f1b52ed903581e9da3` |

**独立穷举。** 对长度 0 至 4、重量取 0、1、2 的每个向量，容量取最大重量的三倍及其加一，空向量最大重量取零。枚举所有二元向量，在容量内取最大目标，并取字典序最大的可行向量作扫描参考。所有零重项可自由选择。两种评分均核对 242 组输入、682 条路径、默认选择和 $6+3n$ 步。`pack_scan` 另核对这 242 组输入，选中 $k$ 项时用 $6+3n+k$ 步。配额任务取同样长度，收益取 $-3,0,1$，名额从 0 到长度。逐一比较 547 组输入的最优目标和 $5+3n+k$ 步。

**界的适用范围。** 容量为 $3t$，重量为 $[t,t,1,t]$，整数 $t \ge 2$ 时扫描取得 $2t+1$，最优值为 $3t$。最优值与扫描值之比趋于 $3/2$。实测 $t=2,5,2^{100}$，后两组违反 $4/3$，尽管报告中三组输入均满足这个更强的界。去掉重量假设后，容量为 9、重量为 $[1,9]$ 时连 $3/2$ 也不满足。另在重量至多为 2 时证明加性误差至多 1。容量为 2、重量为 $[1,2]$ 时达到该界。空向量的最大值使用默认值，非空时不引入默认值。

**拒绝记录。** 七次命令行检查均未创建或覆盖报告。前版清单、替换评分后沿用原报告、篡改比值后重新计算摘要均收到 `E_EVIDENCE`。把长度 1 时跳过正重量的动作放在非首选位置，或令分配程序在长度至少为 5 时停止选取，均收到 `E_PROOF`。零重项无合法动作收到 `E_COVERAGE`，替换辅助关系摘要收到 `E_VERSION`。另用 Lean 拒绝排除可行竞争解的辅助条件、负资源贡献、负目标比值、遗漏第二个上限所需关系和擅改质量命题。

**修正记录。** 首次 Lean 构建遇到最大值的序结构、前缀和改写及分支求值的等式问题，改为按长度递归并显式证明。首次生成的保持义务未展开资源加法，审计拒绝未完成证明。显式展开后重验。首轮 202 项中有 1 项失败、10 项报错。配额任务虽已绑定第六份导入，解析仍沿用五项列表，收到 `E_SCHEMA`。修正解析后仍在运行的旧进程拒绝了变化的清单。该轮作废，旧报告不计入本版。更换清单后，迁移检查指出 `unweighted.py` 的开发摘要仍指向中间版本，核对仅有清单标识变化后更新该摘要。同期已载入旧摘要的历史排程与归档测试出现 1 项失败和 3 项报错。两组分别用新进程重跑 45 项和 81 项。

**最小化复核。** 在 `select` 的问题中令收益向量 $g$ 为非负整数，改为最小化 $\sum_i g_i(2+x_i)$，选择条件改为 `i < n`，沿用 `sizes` 的比值合同。直接生成并审计 Lean 模块。空向量与 $[0,0]$ 的全部路径成本为零。$[1,0,4]$ 的八条路径成本依次为 10、14、10、14、11、15、11、15。族级 $3/2$ 保证通过。改为 $4/3$ 后默认路径通过，全动作执行给出反例，Lean 保持义务未闭合。

**历史排程。** 首次跨环境核对期间写入文档，冻结快照发生变化，在 `/frozen` 被拒绝。保持工作区内容稳定，按[跨环境核对流程](../guides/commands.md#235-公开作业车间基准与跨问题方法迁移)和[第 140.1 节](#1401-合并后的调度观测复核)的两份原始摘要重做。完整源码标识为 `87714cde71c8204b7934f65ac01edd9659db028ae3b30071fd37f3b1d3b6d54d`。新建和重放均核对 52 次执行与 B03 对照，报告标识为 `6572e2c31ebdee6ea9153dcab267dc3b1f3350c5a57dd7f025c9f1ee9ec9fae5`，结论为 `observations_match`，原环境重放仍为 `not_claimed`。

最终五组分别通过 34、15、27、45、81 项，共 202 项。未执行第 143 节所列需原 Python 构建的七项严格重放，S17 保持暂停。本次只核对[跨项比较的证明范围](../language/proofs.md#56-跨项比较与直接执行)，不签发里程碑验收。

## 145. 核对定型栈程序的全输入对应

[定型栈对应清单](../../tests/p7/p7-stack-refinement.lock.json)保护 1055 项。相对[跨项比较清单](../../tests/p7/p7-prefix-comparison.lock.json)新增[通用定理](../../formal/ORProof/StackRefinement.lean)、[指令证明生成器](../../formal/stack_refinement.py)和[反例与回退测试](../../tests/test_stack_refinement.py)。修改[向量程序族](../../formal/vector_fold.py)、[报告入口](../../frontends/family_cost.py)、[前缀比较测试](../../tests/test_prefix_comparison.py)与[向量测试](../../tests/test_vector_fold.py)，无删除。

```powershell
python -B -m checks.freeze --expect b3640cb0071a8fc3c16b1dcbe517505dc55a28f78715474e36b760f8b66779f8
python -B -m unittest tests.test_stack_refinement tests.test_prefix_comparison tests.test_vector_fold tests.test_family_cost tests.test_stack_paths tests.test_stack_machine tests.test_program tests.test_loop_frames tests.test_run_correspondence tests.test_local_proofs tests.test_path_execution tests.test_knapsack_proof tests.test_task_cost tests.test_audit tests.test_m1 tests.test_m2 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms tests.test_analysis tests.test_contracts tests.test_analysis_bounds tests.test_p7_jsp_replay.ReportInput.test_only_strict_finite_bounded_json tests.test_p7_jsp_replay.ReportInput.test_exact_archive_inventory_with_domain_observer tests.test_p7_jsp_replay.ReportInput.test_event_sweep_requires_every_operation_and_half_open_intervals tests.test_p7_jsp_archive tests.test_p7_jobs tests.test_p7_weighted tests.test_revision_source tests.test_source_program tests.test_extension
```

[复现命令](../guides/commands.md#2656-核对定型栈程序的全输入对应)沿用前两节任务。前六行输入及候选与第 144 节相同，末行按命令说明构造回退。每份报告均在独立进程中按首次摘要重放。六个向量程序均证明全输入对应，`combined` 是标量回归对照。

Table 145-1. 逐输入的路径数、最长路径步数、证明上界与报告摘要。

| 程序 | 路径数 | 实际步数 | 证明上界 | 报告摘要 |
| --- | --- | --- | --- | --- |
| `sizes` | 1、2、1 | 6、12、18 | 6、12、18 | `f0bc0b6bd2a514831d901e8962e26af40245e2a6b7db69fc408e5ac79f367b2b` |
| `quota` | 1、1 | 15、15 | 17、17 | `df4e3a7119357892f7e0057e8ac83cb6fe0cd2681cc57649cbf064e765896bf9` |
| `sizes` 反转评分 | 1、2、1 | 6、12、18 | 6、12、18 | `038863fabe929e959d4b15e5555252c85cbe091601ed9d8853e3c51c8ed9b2f8` |
| `sizes` 换用 `pack_scan` | 1、1、1 | 6、14、21 | 6、14、22 | `0d407023df8abc1faa6ee39bd88aff0863a393ffea9105b46f5f22bb3c8c45fd` |
| `select` | 1、2 | 5、14 | 5、14 | `56f0a4c8c537674eca72db28f4d5a795ea3a629e1599453c355aa2647781d5cb` |
| `execution` 换用 `combined` | 2、3 | 20、35 | 131、131 | `53ea2872e6148582aace24710c0553d48b48ba88cfd3b41e69bf55ff8330d909` |
| `select` 空集回退 | 1、1 | 5、16 | 5、17 | `0e0491f451906a3e30aa1977d1898ab96aad696caacbd50f98200660802bdc46` |

**执行范围。** 用 Lean 4.19.0 核验[定型栈程序的全输入对应](../language/proofs.md#57-定型栈程序的全输入对应)。`sizes` 与 `quota` 报告分别审计 62 和 56 条声明。每一份回归输入都重验定型栈程序与代入参数的程序相同。另用第 143 节的三值最小化规则核验带符号向量。起初用 `fill(n, 0)` 初始化，按自然数定型后不能写入有符号值，收到 `E_TYPE`。改为 `fill(n, 0 - 0)` 明确整数类型后通过 30 条声明审计。

**较大输入。** 从本版两份报告重新生成 Lean 模块。最初用普通 JSON 序列化回归输入，模块摘要不符，未用于复核。改用入口的 `MODULE.encode` 后，两个模块摘要分别与报告中的 `7fdd7faffb991e0299d7fdc564344735eae7b3230ecccb071705644cf137ee10`、`2d659319d40008bc203fbc80d80c23ff6cc6654c1d6af534fc76fb026d1a97e4` 一致。从中取出 `machine` 和 `model` 定义，分别运行 `StackPaths.enumerate` 与 `Model.execute`，逐项核对有序结果、事件数、记账步数和默认选择。这是另行执行的对照，未提高命令入口的轨迹预算。

1. 容量为 15，先放九项零重量，再放 $[5,5,1,5]$。独立枚举长度 9 的二元前缀并附上 $[1,1,1,0]$。512 条结果各用 45 步，第一条为默认路径。
2. 长度 193，配额 43，收益按 $[1,0,-2]$ 循环。前 43 个正收益位置入选，唯一结果用 627 步。
3. 栈枚举深度还需包含最终状态。深度分别取 46 和 628 时得到完整列表，分别取 45 和 627 时均返回 `none`。

**拒绝路径。** [对应测试](../../tests/test_stack_refinement.py)在提取后独立改动定型指令。新增长度条件时，原有两组输入仍得到相同结果和步数，长度 6 时输出不同。另插入恒真的退出断言时，结果相同但多执行一步。两次原模型的 `familyBound` 均通过，`atHead` 与 `stackFamily` 均无法闭合。测试初版仅比对公理列表开头，误把含有 `sorryAx` 的恢复声明当作通过，造成两项断言失败。修正为检查完整审计状态及各声明依赖。

七次命令行拒绝均未写入或覆盖报告。旧清单、替换候选、篡改等价范围、删除关键定理和擅自签发宿主解释器对应均收到 `E_EVIDENCE`，后三次按篡改内容重算了摘要。空动作没有回退收到 `E_COVERAGE`。长度 1 时加入违反保证的非首选动作收到 `E_PROOF`。

**开发记录。** 首轮证明在状态投影、条件化简和生成的归纳分支上未闭合。一次索引化简反复展开默认取值并触发 Lean 栈溢出，现已限制改写方向。短路条件、评分次序、回退和两个用量相等时的上限义务分别重验。沿用历史清单测试的进程单独设置 `core.autocrlf=true`。六组分别通过 36、18、31、49、65、7 项，共 206 项。

**历史排程。** 使用[第 140.1 节](#1401-合并后的调度观测复核)两份原始摘要，按[跨环境流程](../guides/commands.md#235-公开作业车间基准与跨问题方法迁移)复算 52 次执行和 B03 对照。完整源码标识为 `9a0a11a253696ccdc236b32c08c34f856e47a64636a1152b53b7d84e6153e565`，新建和重放均得到报告 `6cfc1100cf09a27d4c7991c37fd6b4b153fb1811ad69834343ba3c526d116fbe`，结论为 `observations_match`。原环境重放仍为 `not_claimed`。第 143 节所列七项需原 Python 构建的严格重放未执行。S17 保持暂停，M1 及 M2 均未签发正式验收。

## 146. 核对程序族的增量证明

[程序族增量清单](../../tests/p7/p7-family-revisions.lock.json)保护 1062 项。相对[定型栈对应清单](../../tests/p7/p7-stack-refinement.lock.json)新增[证明分段与复用](../../formal/family_parts.py)、[修订入口](../../frontends/family_revisions.py)、[测试](../../tests/test_family_revisions.py)、两份修改后的程序与两份修订清单。修改[标量生成器](../../formal/family_cost.py)、[向量生成器](../../formal/vector_fold.py)、[栈对应证明](../../formal/stack_refinement.py)及[程序族入口](../../frontends/family_cost.py)，无删除。

```powershell
python -B -m checks.freeze --expect 6a9c0390d31013e1c588eb294071ae9d3ec9733560c6a7660107d78c3f757eaf
python -B -m unittest tests.test_family_revisions tests.test_stack_refinement tests.test_prefix_comparison tests.test_vector_fold tests.test_family_cost tests.test_stack_paths tests.test_stack_machine tests.test_program tests.test_loop_frames tests.test_run_correspondence tests.test_local_proofs tests.test_path_execution tests.test_knapsack_proof tests.test_task_cost tests.test_audit tests.test_m1 tests.test_m2 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms tests.test_analysis tests.test_contracts tests.test_analysis_bounds tests.test_p7_jsp_replay.ReportInput.test_only_strict_finite_bounded_json tests.test_p7_jsp_replay.ReportInput.test_exact_archive_inventory_with_domain_observer tests.test_p7_jsp_replay.ReportInput.test_event_sweep_requires_every_operation_and_half_open_intervals tests.test_p7_jsp_archive tests.test_p7_jobs tests.test_p7_weighted tests.test_revision_source tests.test_source_program tests.test_extension
```

按[修订命令](../guides/commands.md#2657-核对程序族的增量证明)分别运行和重放。每次先在临时目录内核验修订链，再从空缓存启动另一进程，逐版独立核验整份证明。两次的义务图、公理、结果、路径和步数相同。下表数字为 Lean 审计的声明数，含库定理和宿主期望命题。根版本的声明均为新增。

Table 146-1. 两组程序族证明的运行与重放。

| 任务 | 每版声明 | 三次修改复用数 | 首次摘要与重放摘要 |
| --- | --- | --- | --- |
| 向量扫描 `sizes` | 62 | 32、0、0 | `df4878d389af103f8378fe692022dae9d1f78f1d4305b4b2421f2c063ddd37fe` |
| 标量程序 `execution` | 21 | 0、0、0 | `02e4b3356d4fea1fe80a78285320495be8d24073b2ef4ea2f91b90fc99163310` |

**向量扫描。** 原版与换评分版的三组路径数均为 1、2、1。第二组的默认路径下标从 0 变为 1。删去零重量项的选入动作后，第二组只剩一条路径。前三版的步数上界均为 $6+3n$。改用条件更新后上界为 $6+4n$，三个输入实际用 6、14、21 步，最后一个输入的上界为 22。开发中第一次删动作时，栈归纳没有从自然数向量取得当前元素非负的前提，Lean 拒绝了 `atHead`。现按当前位置从原输入取出非负与上限证明。

**独立小规模检查。** 容量 $C$ 取 0、3、6、9，向量长度取 0 至 4，逐项穷举从 0 到 $C/3$ 的所有整数。对每组输入穷举二元向量求出精确最优值，另按剩余容量逐项计算预期允许动作。逐版核对解释器的返回向量多重集、默认选择和步数。498 组输入分别得到 1274、1274、498、498 条路径。换评分改变 340 组默认选择。12 组输入的输出值小于最优值，均满足 $3/2$ 近似保证。

**标量程序。** 增量循环、递归、嵌套循环、含递归调用的嵌套循环分别证明上界 $32$、$5+3C$、$68$、$131$。容量 2 和 4 时，最后一版分别有两条和三条路径，最多用 20 和 35 步。任意合法输入的定理针对提取的标量程序。与定型栈的对照限于给定输入。

**拒绝路径。** [定向测试](../../tests/test_family_revisions.py)确认上游证明变化会使正文未变的下游模块失效，篡改编译文件不能复用。另把选择守卫改为长度 1 时只允许零动作。三个样例仍与原版一致，容量 3、重量为 1 时删去唯一最优动作。程序族证明在第一段即被拒绝。七次命令行拒绝覆盖旧清单、已占用的报告路径、替换修订清单、父版本错序、外加复用字段、空修订序列和重算摘要的伪造复用记录。均未写入新报告或覆盖已有报告。

**同版回归。** 六组分别通过 36、18、31、54、65、7 项，共 211 项。另运行 `python -B -m unittest tests.test_guarded tests.retention`，12 项通过。后者使用临时目录和替代核验器检查授权、撤权与清理，未执行 Linux 原生隔离。历史清单检查沿用进程级 `core.autocrlf=true`。按[跨环境流程](../guides/commands.md#235-公开作业车间基准与跨问题方法迁移)使用第 140.1 节的两份原始摘要，完整源码标识为 `4a25b43ced247b6bdd3623d3e3d5eba2409325d690a77c7d52195abab3c1eabf`。52 次执行及 B03 对照的创建与重放摘要均为 `e74237c217d88a7976bdcf8b8da83168d56ace3bd1c08bf1e1eea58bdfe14023`，结论为 `observations_match`。第 143 节列出的七项严格历史重放仍需要原 Python 构建。S17 未执行，M1 与 M2 仍待正式验收。

## 147. 核对两种精确算法的全输入保证

[精确算法对照清单](../../tests/p7/p7-exact-comparison.lock.json)保护 1066 项。相对[程序族增量清单](../../tests/p7/p7-family-revisions.lock.json)新增[共同定义域与最优性定理](../../formal/ORProof/Selection.lean)、[证明生成器](../../formal/selection.py)、[对照入口](../../frontends/exact_comparison.py)和[拒绝与并列最优测试](../../tests/test_exact_comparison.py)。修改[队列策略](../../formal/ORProof/Policy.lean)、[限额策略的完备性证明](../../formal/ORProof/PolicyTotal.lean)与[队列翻译](../../formal/queue_proof.py)，无删除。

```powershell
python -B -m checks.freeze --expect 52b6af85c55a106b52a57505f7237c3eab4bf1c11b8dfe813f4a7a42f6d6dad4
python -B -m unittest tests.test_exact_comparison tests.test_monitor tests.test_run_correspondence tests.test_queue_work tests.test_frontier tests.test_box_search tests.test_knapsack_proof tests.test_local_proofs tests.test_source_program tests.test_m1 tests.test_m2 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms tests.test_audit tests.test_expected tests.test_family_revisions tests.test_guarded tests.retention tests.test_box_exchange tests.test_program tests.test_contracts tests.test_analysis tests.test_task_cost tests.test_queue
```

**联合核验。** 依照[复现命令](../guides/commands.md#2658-对照两种精确算法)绑定两份任务、原文与各自的义务。报告首次生成和重放的摘要均为 `6e2da76e1af123d186ec323393a851988ab64c5cc02df59ef86604304168f459`。Lean 核对 68 个声明，包含全输入比较、实际执行及预期命题。两份程序都得到收益 15。搜索初始秩为 243，核验时钟为 1949，实际用 360 步，49 次区域操作后前沿为空，区域工作量为 5206。表格轨迹有 370 个事件。未证明宿主解释器全输入细化和表格指令数的一般上界。

**独立对照。** 长度取 0 至 3，容量取 0 至 3。每项的重量与收益依次从 $(0,-1)$、$(0,2)$、$(1,0)$、$(2,2)$ 中取值。每组输入重新绑定实例契约，穷举全部二元向量求可行最大值。对照表格执行和四种队列执行。340 组输入中，表格与每种搜索的见证均可行且达到相同的最优值。分别检查前沿排空、上下界相等、区域操作数和指令数上界。

Table 147-1. 340 组输入中搜索与表格选择不同最优点的次数。

| 选区顺序 | 第一个自由轴 | 最后一个自由轴 |
| --- | --- | --- |
| 队尾 | 115 | 134 |
| 队首 | 22 | 0 |

**失败与拒绝。** 开发时混用磁盘入口和内存快照触发 `E_SCOPE`，现以完整快照编译。另一次尝试把新输入直接交给旧实例契约也被拒绝，改为逐组重建契约。首轮并列最优测试已通过 Lean，但摘要读取缺失的操作计数时失败。现按轨迹在 Lean 中重新核对区域操作次数。回归还包括未执行的错误递推、错误跳转、改变限额标志、改动容量、虚报最优值和将全输入定理弱化为恒真命题。七次命令行拒绝覆盖旧清单、占用报告路径、颠倒任务、不同停止契约、替换重放对象、未匹配策略、篡改最优值与宿主细化后重算摘要。均未创建或覆盖目标报告。

**同版回归。** 七组分别通过 17、28、25、116、7、7、7 项，共 207 项。历史清单核对使用进程级 `core.autocrlf=true`。沿用第 140.1 节两份原始摘要，按[跨环境流程](../guides/commands.md#235-公开作业车间基准与跨问题方法迁移)复核 52 次执行及 B03 对照。完整源码标识为 `27248c5ba0b83187295d2f7144cf6507b791c15e7e6af73143fe36e60c3653c0`，创建与重放均得到 `bbdfbab405aa8c2ecefda057db1e4c883791f68c618f2f407133210cbc09fe88`，状态为 `observations_match`。未执行原 Windows 环境的严格重放及 S17，M1 和 M2 均未正式验收。

## 148. 核对表格程序的执行成本

[表格执行成本清单](../../tests/p7/p7-table-work.lock.json)保护 1068 项。相对[精确算法对照清单](../../tests/p7/p7-exact-comparison.lock.json)新增 [Lean 计费规则](../../formal/ORProof/TableWork.lean)和[定理生成器](../../formal/table_work.py)，修改监测器、联合定理、对照入口和测试。保留原清单，按六项差异反推上版标识。

```powershell
python -B -m checks.freeze --expect 743ecc4e20b9c2f191cbb5a33494142940a57ca9b0b9027e9d10c54aa0f05965
python -B -m unittest tests.test_exact_comparison tests.test_monitor tests.test_run_correspondence tests.test_queue_work tests.test_frontier tests.test_box_search tests.test_knapsack_proof tests.test_local_proofs tests.test_source_program tests.test_m1 tests.test_m2 tests.test_p7_relocation tests.test_traceability checks.test_frozen_terms tests.test_audit tests.test_expected tests.test_family_revisions tests.test_guarded tests.retention tests.test_box_exchange tests.test_program tests.test_contracts tests.test_analysis tests.test_task_cost tests.test_queue
```

**联合核验。** 按[重放命令](../guides/commands.md#2658-对照两种精确算法)创建第二版报告并重放，两次得到 `0b91055cc947650bdb61866c13ed96befafc49df22ee979557f67332d5d79979`。核对 94 个声明。实际步数分为 4、329、33、4 共 370，最坏为 395。独立读取两份任务和全部导入文件，核对原始字节、目标程序与实例绑定，枚举 32 个向量得到相同最优值 15。

**规模与边界。** 取长度和容量各 0 至 3，各项的重量和收益从 $(0,-1),(0,2),(1,0),(2,2)$ 中任选。逐一重新编译 340 组输入，枚举可行向量核对最优值，按事件编号核对 28 个块的执行次数，16 组达到上界。另从空输入的联合证明实例化 `tableWorst 20 6`，得到一个长 1055 步的成功执行。此处使用全输入定理，未放宽提交轨迹的 512 个事件上限。

**失败与拒绝。** 开发中单位收益的归纳步因化简顺序丢失可改写的子项，改为先代入归纳假设。对空输入把回溯写入事件编号从 22 换为 21，实例未触发该分支，`Observed.checked` 仍通过，`Observed.recoveryWork` 未能证明，审计拒绝整份模块。回归另检查虚报阶段、步数、写入、循环和最坏步数。命令行拒绝旧清单、占用路径、任务颠倒、契约不同、重放对象替换、未匹配策略及把上界改为 369 后重算摘要的报告。目标报告均未被覆盖。

**同版回归。** 七组分别通过 18、28、25、116、7、7、7 项，共 208 项。历史清单仅在测试进程中设置 `core.autocrlf=true`。沿用第 140.1 节原始摘要，按[跨环境流程](../guides/commands.md#235-公开作业车间基准与跨问题方法迁移)复核 52 次执行及 B03 对照。源码标识为 `aa471f11e2d9da14eb6dc913907c75609a39613efd979c08f40b39b33ce1a510`，创建与重放均得到 `cf496d80b3d01b070890d570733bee3ce9232273d95c1f20e39eeb1a05093801`，状态为 `observations_match`。未执行原 Windows 环境严格重放及 S17，M1 和 M2 仍待正式验收。

## 149. 核对邻域修订与早停

[邻域修订清单](../../tests/p7/p7-neighborhood-revisions.lock.json)保护 1073 项。相对[表格执行成本清单](../../tests/p7/p7-table-work.lock.json)新增[通用证明](../../formal/ORProof/Neighborhood.lean)、[证明生成器](../../formal/neighborhood.py)、[核验入口](../../frontends/neighborhood_revisions.py)、[修订计划](../../examples/search/neighborhood-edits.json)和[测试](../../tests/test_neighborhood_revisions.py)。修改增量模块的动作范围标识和冷启动对照入口。保留旧清单，按七项差异反推上版标识。

```powershell
python -B -m checks.freeze --expect 908c68d3e13563b5a91da9b5cb08a56f91d1f51372ce50966987c44e79e10b49
python -B -m unittest tests.test_neighborhood_revisions tests.test_descent tests.test_two_opt tests.test_regions tests.test_traceability tests.test_p7_relocation tests.test_contracts tests.test_analysis tests.test_family_revisions tests.test_family_cost tests.test_stack_refinement tests.test_prefix_comparison tests.test_m1 tests.test_m2 tests.test_expected tests.test_audit tests.test_program tests.test_guarded tests.retention checks.test_frozen_terms tests.test_box_exchange tests.test_task_cost tests.test_local_proofs tests.test_run_correspondence tests.test_vector_fold tests.test_loop_frames
```

**六版修订。** 按[命令](../guides/commands.md#2181-核对邻域修订与早停)创建和重放，摘要均为 `8a4244d2b1de3de204047a2406da5f3712abdb48b10ff331f5ab42cebdd26dc4`。逐版重新读取原始文件，核对父版本、全部声明审计和模块复用记录。另按路线首尾相接直接核价，对照每个中心、候选、选择和检查次数。

Table 149-1. 各版声明及相对直接父版的变化。

| 版本 | 全部声明 | 复用 | 同名重验 | 新增 | 移除 |
| --- | --- | --- | --- | --- | --- |
| 原始 | 46 | 0 | 0 | 46 | 0 |
| 预算 7 | 46 | 36 | 10 | 0 | 0 |
| 预算 15 | 54 | 36 | 10 | 8 | 0 |
| 重排 | 54 | 22 | 32 | 0 | 0 |
| 删除并重排 | 48 | 22 | 26 | 0 | 6 |
| 预算 1 | 42 | 32 | 6 | 4 | 10 |

**独立核价。** 回归用四城有向图的 6 个起点固定排列、5 种有序子集和 7 档预算，检查 210 组。另以种子 3410 生成四、五、六城的有向距离和初始路线。四城和五城分别遍历 5、326 种有序子集，六城抽取 80 次。每组检查零预算、一次检查、整轮、整轮加一、两轮和 100000 次检查，合计 2466 次，包含小邻域的重复预算。其中 238 次在修订邻域内结束，独立核价发现原邻域仍有改进，原契约均保留待证。示例第五版另在 Lean 中证明原邻域局优为假。

**失败与拒绝。** 开发时局部递归名和保留字导致编译失败。首轮末轮日志和改进见证的改写没有匹配策略别名，改为显式代入扫描等式。回归分别拒绝改变中心、费用、末轮次序、总量、未查集合、改进见证和并列选择。命令行拒绝旧清单、已用路径、缺计划、重复动作、恢复已删动作、原件摘要错误、改动输入字节、布尔预算和伪造原局优并重算摘要的报告。未覆盖目标文件。

**共用入口。** 按[程序族修订命令](../guides/commands.md#2657-核对程序族的增量证明)重新创建并重放两组四版程序。标量程序摘要为 `7f8bf53656c309caad6bd2346ee0485f2057ab356f5a85fa2687a693fa87d02f`，向量程序摘要为 `a9ac5e3e3639af5a880b5806743e167cb7f0733f6bb5660b343994ddb97d07f5`。分别重新计算父版本、声明审计和报告摘要。向量换评分复用 32 个声明，永久删动作和替换算法重验全部 62 个声明。标量程序三次替换均重验 21 个声明。

**同版回归。** 六组分别通过 6、68、16、9、79、17 项，共 195 项。历史清单核对只在测试进程设置 `core.autocrlf=true`。[跨环境复核](../guides/commands.md#235-公开作业车间基准与跨问题方法迁移)沿用第 140.1 节原始摘要。完整源码标识为 `97554b3f93ab292cf157d5e3ad319cbb5d6ebdb2782acb7d3388b86061097520`。创建和重放均得到 `18c3be371663159538f7a633d4ab15f6aff6dbece2eeae00e9e9703bd851ebf0`，52 次执行和 B03 对照为 `observations_match`。未执行原 Windows 环境严格重放及 S17。M1 与 M2 均待正式验收。

## 150. 核对同版验收索引

[M2 验收索引清单](../../checks/p7.lock.json)保护 1076 项。相对[邻域修订清单](../../tests/p7/p7-neighborhood-revisions.lock.json)新增[索引入口](../../checks/m2_ledger.py)、[场景登记](../../checks/m2_ledger.json)及[拒绝测试](../../tests/test_m2_ledger.py)。保留旧清单及三项文件摘要，逐项反推前一版。新清单只保护本次复核逻辑，不将此前成绩转为本次结果。迁移前第一次测试因新增文件未登记而报源码漂移，迁移后九项索引测试通过。完整索引的生成与重放见[命令指南](../guides/commands.md#26510-核对同版验收索引)。

```powershell
python -B -m checks.freeze --expect 3577145a964ddbe99d1658bae0aa9bceca997d1af97da10f413956a262a60555
python -B -m unittest tests.test_m2_ledger tests.test_m2 tests.test_m1 tests.test_traceability tests.test_p7_relocation
```

## 151. 逐版重建程序族证明图

[当前源码清单](../../checks/p7.lock.json)保护 1080 项。相对[同版验收索引清单](../../tests/p7/p7-m2-ledger.lock.json)新增 [Lean 类型与依赖检查](../../formal/ORProof/FamilyAudit.lean)、[义务连接](../../formal/family_graph.py)、[重放入口](../../frontends/family_evidence.py)与[拒绝测试](../../tests/test_family_graph.py)。[场景登记](../../checks/m2_ledger.json)和[索引入口](../../checks/m2_ledger.py)各有一次变更。保留前后摘要并从新清单反推旧清单。证明包与目标按扩展材料单独固定，见[逐版核对命令](../guides/commands.md#26511-逐版重建程序族证明图)。

```sh
python -B -m checks.freeze --expect cbc82ef5545b54b23351557c5059fff2d733b2113c31c0934d369146eebe90d2
python -B -m unittest tests.test_family_graph tests.test_p7_relocation tests.test_m2_ledger
```

首次接入时，提前声明实例报告名遮蔽了同名引理。该次编译虽有全部审计行，仍未通过。随后将实例报告放在通用引理之后、最终绑定之前。数学目标仍在加载算法证明前确定。

## 152. 从原始契约重建全输入命题

[本次清单](../../tests/p7/p7-source-goals.lock.json)保护 1083 个文件。保留[前一版清单](../../tests/p7/p7-family-graph.lock.json)，由[迁移测试](../../tests/test_p7_relocation.py)逐项反推。新增 [Lean 原文解释](../../formal/ORProof/FamilySource.lean)、[定型目标生成](../../formal/family_goal.py)和[独立对照](../../tests/test_family_goal.py)。四处改动涉及证明图、命令行、证明图测试和 M2 场景登记。两个扩展证明包另按各自摘要复核。

```sh
python -B -m checks.freeze --expect b9693713b99886e83cf0a0ec49c2a89f7a359380a9de0be74c115c7f8053441f
python -B -m unittest tests.test_family_goal tests.test_family_graph tests.test_p7_priority tests.test_p7_relocation
```

第二版证明包必须提供 `sourceOptimal`。旧包、旧报告与旧签名不能直接重放到新版。滚动程序改为正序后，保留原来八个失败声明，另要求新目标的证明也失败。双产品和滚动数组的全输入最优性均从原问题重建，事件数声明按单独的补充目标核对。操作见[命令指南](../guides/commands.md#26512-在提交证明前生成目标)。

## 153. 从契约生成近似保证

[本版清单](../../tests/p7/p7-ratio-goals.lock.json)保护 1084 个文件。[前版清单](../../tests/p7/p7-source-goals.lock.json)与[反向迁移](../../tests/p7/relocation.py)保留原始摘要。五处修改涉及原文与定型目标生成、证明图、命令行和场景登记，新增[方向、倍数与参照测试](../../tests/test_family_ratio.py)。任务、程序和 Lean 证明按扩展规则另行固定。

```sh
python -B -m checks.freeze --expect 2af1bb0659e8d02751a78f7a42952f49dc2e5cadf61efdd44d5846a1d68e554d
python -B -m unittest tests.test_family_ratio tests.test_family_goal tests.test_family_graph tests.test_p7_priority tests.test_p7_relocation
```

原最优性证明包仍使用 `sourceOptimal`。近似保证要求 `sourceRatio`，相同样例不能授权更强的保证。上一版报告须在原版重放。新版本按[命令指南](../guides/commands.md#26513-核验近似保证)生成新证据。

## 154. 定型栈上的最大值与向上取整

[当前清单](../../checks/p7.lock.json)保护 1085 项。[上版清单](../../tests/p7/p7-ratio-goals.lock.json)保留 1084 项及其原始摘要。三处修改分别为[宿主编码](../../formal/stack_machine.py)、[定型键解码](../../formal/ORProof/StackDecode.lean)和[指令求值](../../formal/ORProof/StackMachine.lean)。新增[运算对照](../../tests/test_stack_aggregates.py)。[逆向迁移](../../tests/p7/relocation.py)校验新增文件与全部三对摘要后还原旧清单。[测试](../../tests/test_p7_relocation.py)拒绝缺失、改动和旧版标识。另按扩展规则固定[扫描证明](../examples/scheduling.md#4-原版双机程序的扫描证明)。

```sh
python -B -m checks.freeze --expect 3f6c7f9be7ec20e55cb022eb96a3dc847a70da29d1c1225cdfe8b5601df23071
python -B -m unittest tests.test_p7_relocation tests.test_stack_aggregates tests.test_p7_schedule_start
```

旧报告只在原版本重放。即使任务和证明包未变，新基线也应重新生成报告，使用独立路径和摘要。新增运算只扩展程序表达式。契约目标可使用的表达式仍按[目标生成器](../language/proofs.md#227-从原始契约生成全输入最优性命题)的范围核对。

## 155. 从含选择的程序生成全路径保证

[当前清单](../../checks/p7.lock.json)保护 1086 项。[上版清单](../../tests/p7/p7-stack-aggregates.lock.json)原样保留 1085 项。提交 `4fbf66c` 更改[原文解释器](../../formal/ORProof/FamilySource.lean)、[定型项生成器](../../formal/family_goal.py)和[程序族证明图](../../formal/family_graph.py)，增加[标量反例](../../tests/test_branch_goal.py)。[逆向迁移](../../tests/p7/relocation.py)核对新增文件和三对摘要。[拒绝测试](../../tests/test_p7_relocation.py)要求改动、遗漏和错版清单均不能通过。

```sh
export ORPROOF_BASELINE=4320fc9ec390ded4827c42dd6137ce7b2c08b894d85ae1d2a979750ac6521996
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_relocation tests.test_branch_goal tests.test_family_goal tests.test_family_ratio tests.test_family_graph
```

程序是否包含选择指令决定证明模式。既有确定性程序仍须证明唯一报告。新增的[双机任务](../examples/scheduling.md#5-任意长度下的分配和保证)按扩展规则单独固定任务和 Lean 证明包。重放须核对任务、保护清单、证明包及原报告摘要。请在原版本重放旧报告。

## 156. 间接下标与有符号最大值

[当前清单](../../checks/p7.lock.json)保护 1087 项。[上版清单](../../tests/p7/p7-branch-goals.lock.json)保留 1086 项。提交 `1d6e16a` 修改[原文解释器](../../formal/ORProof/FamilySource.lean)与[定型目标](../../formal/family_goal.py)，增加[间接下标测试](../../tests/test_indirect_goal.py)。[逆向迁移](../../tests/p7/relocation.py)逐项核对新增文件和两对摘要。[迁移测试](../../tests/test_p7_relocation.py)拒绝错版清单、漏文件及第三种摘要。

```sh
export ORPROOF_BASELINE=6c320d8c67b055c207c17bcb390c1bba862c6e7412fb4806f18e9e461dd700ee
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_indirect_goal tests.test_p7_relocation tests.test_family_goal tests.test_family_ratio tests.test_branch_goal tests.test_family_graph tests.test_p7_schedule_placement
```

间接下标的边界由证明者从输入假设推出。空集最大值取零，非空时按实际数据计算。[覆盖修订](../guides/commands.md#26515-核对覆盖程序的评分和动作删除)使用独立固定的扩展。旧版报告按其原始身份在原版本重放。

## 157. 程序族证明的模块复用

[当前清单](../../checks/p7.lock.json)保护 1089 项。[上版清单](../../tests/p7/p7-indirect-goals.lock.json)保留 1087 项。提交 `64985ca` 修改[证明图](../../formal/family_graph.py)和[对照入口](../../frontends/family_evidence.py)，新增[模块复用](../../formal/family_reuse.py)和[拒绝测试](../../tests/test_family_reuse.py)。[逆向迁移](../../tests/p7/relocation.py)检查两对摘要及两个新增文件。[迁移测试](../../tests/test_p7_relocation.py)拒绝错版清单、缺项与未审核改动。

```sh
export ORPROOF_BASELINE=7a35598507dd95a07f6bec2b34ee8f7e0f1866d9af0b17e9795d73e125ec204b
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_family_reuse tests.test_p7_relocation tests.test_p7_family_reuse
```

旧报告仍在原版本按原基线重放。省略 `--shared` 保持单文件格式。使用[模块对照](../guides/commands.md#26516-对照公共引理和逐版定理)时须独立保存新报告摘要，不能沿用单文件摘要。选址替换在此清单上只增加三个扩展文件，后续的公开回归测试单独记录。

## 158. 按输入规模检查局部动作

[当前清单](../../checks/p7.lock.json)保护 1091 项。[上版清单](../../tests/p7/p7-family-reuse.lock.json)保留 1089 项。提交 `431208c` 修改[局部目标](../../formal/local_goals.py)、[局部证明](../../formal/local_proofs.py)和[增量入口](../../frontends/family_evidence.py)，增加[有限范围引理](../../formal/ORProof/LocalRange.lean)与[测试](../../tests/test_local_ranges.py)。[迁移](../../tests/p7/relocation.py)检查三个改动文件的前后摘要和两个新增文件。[迁移测试](../../tests/test_p7_relocation.py)核对还原结果并拒绝缺项、其他版本及未审核改动。

```sh
export ORPROOF_BASELINE=30bd2bee274c81aac29da91249a28b7518f6938eca2759e947c31cb324b1128e
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_local_ranges tests.test_p7_relocation tests.test_local_proofs tests.test_loop_frames tests.test_p7_family_reuse
```

带 `--shared` 的报告从第 3 版迁移到第 4 版。新版在同一任务中实际复用局部证明，并另起进程冷启动核对。重放旧报告须检出原提交并使用原清单和摘要。切换清单后重新生成[四组对照报告](../guides/commands.md#26516-对照公共引理和逐版定理)。

## 159. 检查跨循环的标记读取

提交 `8287a24` 的[清单](../../tests/p7/p7-array-facts.lock.json)保护 1094 项，[上版清单](../../tests/p7/p7-local-ranges.lock.json)保留 1091 项。修改[局部核验](../../formal/local_proofs.py)、[修订核验](../../formal/revision.py)、[任务入口](../../frontends/task.py)、[程序族入口](../../frontends/family_evidence.py)、[同版索引](../../checks/m2_ledger.py)及[登记场景](../../checks/m2_ledger.json)。新增[候选生成](../../formal/array_facts.py)、[标记引理](../../formal/ORProof/GridFacts.lean)及[正反例](../../tests/test_array_facts.py)。

在该提交上使用下列基线。此版本的两个回归问题见[同版记录](../development-status.md#15-m2-同版运行记录)。

```sh
export ORPROOF_BASELINE=91f1b1141102cc783668711440bf2b944a4f6cf289b0f9349b4871fdc6ddb46f
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_array_facts tests.test_p7_relocation
```

## 160. 核对证明模式与审计调用

提交 `351c5b7` 只在受保护文件中修改两份测试。[当前清单](../../checks/p7.lock.json)与[上版清单](../../tests/p7/p7-array-facts.lock.json)各保护 1094 项。[重放测试](../../tests/test_family_reuse.py)检查新旧两种模式不能互换。[调用测试](../../tests/test_backend_gate.py)保留原有 39 处检查，另按文件、函数和参数核对 M2 的 15 处调用。[逆向迁移](../../tests/p7/relocation.py)和[拒绝测试](../../tests/test_p7_relocation.py)核对两次迁移，逐一拒绝历史摘要冒用、漏项和未审改动。

```sh
export ORPROOF_BASELINE=063b8a7d8d1ea9c9d3b76c82a8f27b9ecb79ab5c9f6cca00c05f76f0f1c4b2fe
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_family_reuse tests.test_backend_gate tests.test_p7_relocation tests.test_m2_ledger
```

[班次衔接](../examples/scheduling.md#6-能接上的班次是否都被考虑了)只增加声明，另有独立的回归文件。生成[带标记条件的报告](../guides/commands.md#26518-检查跨循环的标记读取)时重新保存报告摘要。复核历史程序族报告须检出原版本，按原清单、证明选项和摘要重放。

## 161. 核对搜索源文与原决策契约

[清单 160](../../tests/p7/p7-replay-tests.lock.json)的 1094 项保留原始摘要。[新清单](../../checks/p7.lock.json)保护 1095 项。增加[单前沿源文解释](../../formal/ORProof/QueueSource.lean)，修改[问题与契约读取](../../formal/ORProof/FamilySource.lean)、[联合证明](../../formal/selection.py)、[重放入口](../../frontends/exact_comparison.py)、[正反例](../../tests/test_exact_comparison.py)和[M2 场景登记](../../checks/m2_ledger.json)。保留最优值 15 和两份步数的原有要求，增加四项声明检查。

[逆向迁移](../../tests/p7/relocation.py)先核对新增项及五份改动文件，再逐项还原前版摘要。[迁移测试](../../tests/test_p7_relocation.py)拒绝漏项、错误摘要和用旧清单验证新版。两处开发对照入口更新清单标识，其中无权覆盖测试的文件摘要同时登记在历史迁移检查中。

```sh
export ORPROOF_BASELINE=a40a11c933e61e5e833d62eb558a235e8394d904c366813fa4c5b0639cff1859
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_relocation tests.test_backend_gate tests.test_m2_ledger tests.test_exact_comparison
```

按[联合核验](../guides/commands.md#2658-对照两种精确算法)在新路径生成 v3 报告。v2 原报告仍由原版本重放。新版本从两份原程序、共同问题、实例与契约重建证明。即使重算摘要，也拒绝将旧模式报告冒充新版。各次运行见[同版记录](../development-status.md#15-m2-同版运行记录)。

## 162. 分别恢复答案与核对替换成本

[上版清单](../../tests/p7/p7-queue-source.lock.json)与[本版清单](../../checks/p7.lock.json)各保护 1095 项。[迁移表](../../tests/p7/relocation.py)逐项核对七份改动。两处开发测试更新清单标识，并登记无权覆盖入口的变更摘要。保留前版清单及历史拒绝用例。

- [Lean 数学证明](../../formal/ORProof/Selection.lean)从搜索轨迹恢复最优点，并证明按给定长度重新读取向量保持最优性。
- [联合证明生成](../../formal/selection.py)为两份执行分别构造原契约证明。[依赖读取](../../formal/family_graph.py)复用程序族的声明检查，保留命题和依赖核对。
- [修订比较](../../formal/changes.py)复用义务及局部证明差异检查。[联合入口](../../frontends/exact_comparison.py)将编译、执行、局部核验与恢复声明写入同一个报告。[场景登记](../../checks/m2_ledger.json)在原有结果之上核对义务、重验、复用和恢复结论。
- [拒绝测试](../../tests/test_exact_comparison.py)覆盖错误剪枝、同值换点、借用对方证明、失败批次、跨任务冒用和旧版报告。[迁移测试](../../tests/test_p7_relocation.py)核对按摘要还原上版清单及新旧版本隔离。

```sh
export ORPROOF_BASELINE=45eccd0463091672c3e608bbc78de361ea8d25093e232a5f62e233011b26e5d4
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_relocation tests.test_m2 tests.test_m2_ledger tests.test_family_graph tests.test_exact_comparison
```

按[命令指南](../guides/commands.md#2658-对照两种精确算法)另存 v4 报告及其摘要。重放 v3 报告时使用上版代码和清单。成本口径见[背包示例](../examples/knapsack.md#13-两种精确算法怎样核对同一个最优值)。

## 163. 从源文执行队列并核对时钟

[上版清单](../../tests/p7/p7-replacement.lock.json)原样保留 1095 项，标识为 `45eccd0463091672c3e608bbc78de361ea8d25093e232a5f62e233011b26e5d4`。本次复核九项变更，新增[队列解释器](../../formal/ORProof/QueueExec.lean)和[直接执行测试](../../tests/test_queue_exec.py)，共 1097 项。

- 精确决策下，程序读到的剩余步数为零。限额执行仍先扣本步再判断。两个模式分别核对原始指令和轨迹。对执行时钟的证明见[精确决策](../language/proofs.md#165-精确决策的执行与最优性)。
- [迁移测试](../../tests/test_p7_relocation.py)逐项还原上版清单。遗漏新增文件、更换摘要、使用旧标识核对当前源码均须拒绝。按[命令指南](../guides/commands.md#2658-对照两种精确算法)另存 v5 报告。旧报告仍在原版本重放。

```sh
export ORPROOF_BASELINE=1628f71f514efed33e3a73ca3b36354806ab1884f5657630fdc67ad5731dd06e
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_relocation tests.test_queue tests.test_queue_work tests.test_queue_exec tests.test_exact_comparison
```

## 164. 在有界整数模型上核对局部改进

[上版清单](../../tests/p7/p7-queue-exec.lock.json)保留 1097 项，标识为 `1628f71f514efed33e3a73ca3b36354806ab1884f5657630fdc67ad5731dd06e`。五项变更涉及动作扫描、原契约出口、证明生成、修订入口和 M2 台账。新增[汉明邻域定理](../../formal/ORProof/Hamming.lean)、[拒绝测试](../../tests/test_hamming_descent.py)及三份输入，共 1102 项。

[迁移测试](../../tests/test_p7_relocation.py)逐项还原上版清单，拒绝缺失、更换摘要和交叉使用基线。按[新命令](../guides/commands.md#2182-核对单坐标局部改进)另存修订报告和摘要。原旅行商反转案例保留，旧证据按对应版本重放。

```sh
export ORPROOF_BASELINE=d01eec34cf9b5de9edf63741bd5ff1d6e6ed2e7849dd35d7ee63f39cf94b891a
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_relocation tests.test_m2_ledger tests.test_contracts tests.test_neighborhood_revisions tests.test_hamming_descent
```

## 165. 预览版体验入口

保留[上版 1102 项清单](../../tests/p7/p7-hamming.lock.json)，标识为 `d01eec34cf9b5de9edf63741bd5ff1d6e6ed2e7849dd35d7ee63f39cf94b891a`。本次更新首页，新增[有限输入实验入口](../../frontends/demo.py)与[回归测试](../../tests/test_demo.py)，受保护文件共 1104 项。沿用既有编译、执行和证明机制。[迁移复核](../../tests/test_p7_relocation.py)逐项还原上版，拒绝遗漏、更换摘要与错版重放。历史结果仅适用于对应版本。

```sh
export ORPROOF_BASELINE=77fb3aad9832d18622b9f5c8f6f28c96aab60a6403bbc3497777284fe4c7ec56
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_demo tests.test_p7_relocation tests.test_m2_ledger
```

## 166. 通用组件与自动核验

保留[上版 1104 项清单](../../tests/p7/p7-preview.lock.json)，标识为 `77fb3aad9832d18622b9f5c8f6f28c96aab60a6403bbc3497777284fe4c7ec56`。本版更新首页、证明配置装配和冷重建，新增[自动入口](../../frontends/compose.py)，受保护文件共 1105 项。[迁移测试](../../tests/test_p7_relocation.py)还原上版，拒绝遗漏、更改摘要和跨版重放。[组件目录](../../library/p7/ScalarKit.json)由受保护代码固定，各 Lean 文件按目录中的独立摘要读取。清单一致只说明受保护源码一致，扩展和验收另行核验。

```sh
export ORPROOF_BASELINE=076b7c3249dcfc477b25c624d087cddce9762ae0952dcf33acc519829ebf3e0e
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_compose tests.test_p7_stack_parallel tests.test_p7_relocation
```

## 167. 英文首页与实验复现

保留[上版 1105 项清单](../../tests/p7/p7-compose.lock.json)，标识为 `076b7c3249dcfc477b25c624d087cddce9762ae0952dcf33acc519829ebf3e0e`。更新[英文首页](../../README.md)，将原实验提取到[公开入口](../../frontends/experiment.py)，新增[输入分布图](../guides/images/assembly-grid.svg)，受保护文件共 1107 项。[迁移测试](../../tests/test_p7_relocation.py)还原上一版并拒绝缺项、改动摘要和跨版重放。历史证明保留在原候选名下，本版需单独重建。程序、契约和 Lean 证明策略没有改变。

```sh
export ORPROOF_BASELINE=0a6c23b9f49596943793930b89907b73d6b7230467fa93ce71bd5e7ec8d5f9f8
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_experiment tests.test_p7_relocation
```

## 168. 连续循环与跨任务复用

保留[上版 1107 项清单](../../tests/p7/p7-launch.lock.json)，标识为 `0a6c23b9f49596943793930b89907b73d6b7230467fa93ce71bd5e7ec8d5f9f8`。检查过的变更包括[自动入口](../../frontends/compose.py)、[通用选路和批处理](../../frontends/compose_series.py)和[英文首页](../../README.md)，受保护文件共 1108 项。[迁移测试](../../tests/test_p7_relocation.py)逐项还原上版并拒绝缺失、改动和跨版重放。原编译器、运行时、数学核验器与报告重建逻辑保持不变。新入口独立绑定[后继规则](../../library/p7/StackSequence.lean)的摘要。旧证据留在原版本。

```sh
export ORPROOF_BASELINE=51f0ba93289d7734ecb800b87678e9cc92b3225782ed01fb034bcb2fbda6af04
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_compose tests.test_p7_compose_series tests.test_p7_relocation
```

## 169. 从保证选路与迭代补证

保留[上版 1108 项清单](../../tests/p7/p7-series.lock.json)，标识为 `51f0ba93289d7734ecb800b87678e9cc92b3225782ed01fb034bcb2fbda6af04`。本版新增[会话前端](../../frontends/research_session.py)、[单点试删](../../examples/research/drop.orp)和[带恢复的扫描](../../examples/research/prune.orp)，共 1111 项。原有受保护文件未改动。保留[清单迁移与错误重放测试](../../tests/test_p7_relocation.py)，历史回执只属于原候选。

```sh
export ORPROOF_BASELINE=7ea778b9db7ab37603541e09d5b85a63bc545c76346e4d36ae79ba39491e54d3
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_relocation tests.test_p7_research_session
```

## 170. 跨问题结构迁移与引理复用

保留[上版 1111 项清单](../../tests/p7/p7-m3-cover.lock.json)，标识为 `7ea778b9db7ab37603541e09d5b85a63bc545c76346e4d36ae79ba39491e54d3`。新增[结构迁移前端](../../frontends/research_transfer.py)，共 1112 项。旧受保护源码、数学核验器和 Lean 审计逻辑不变。新前端提交候选程序和证明片段。任务清单与程序库分别绑定来源。旧结果不迁移。[迁移测试](../../tests/test_p7_relocation.py)重建上版清单，拒绝错误版本及文件缺失或改动。

```sh
export ORPROOF_BASELINE=b0fec8e39a7537e424b3e98194c54e5fc23c8a88a271e1e036d8345cb4865de9
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_relocation tests.test_p7_research_transfer
```

## 171. 持久研究预算与同版复核

保留[上版 1112 项清单](../../tests/p7/p7-m3-transfer.lock.json)，标识为 `b0fec8e39a7537e424b3e98194c54e5fc23c8a88a271e1e036d8345cb4865de9`。新增[研究宿主](../../frontends/research_host.py)，共 1113 项。旧受保护文件未改动。沿用原有搜索、证明与日志核对逻辑，另加[迁移拒绝测试](../../tests/test_p7_relocation.py)。[同版汇总](../../tests/p7/m3_review.py)按当前工作区绑定文档和源码清单，历史实验只作历史复核。

```sh
export ORPROOF_BASELINE=7e01d65256bb7a2ec1c56acdec3ec931a288ac5c44f7f3df8d80ee05cc40bdec
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_relocation tests.test_p7_research_host tests.test_p7_m3_review
```

## 172. 研究引理调用审计

保留[上版 1113 项清单](../../tests/p7/p7-m3-host.lock.json)，标识为 `7e01d65256bb7a2ec1c56acdec3ec931a288ac5c44f7f3df8d80ee05cc40bdec`。本次只改[后端入口测试](../../tests/test_backend_gate.py)。上次全量回归发现引理提议已使用统一入口，但调用清单遗漏了这处。现单独核对函数位置、调用次数与完整参数语法树。原有调用集合及核验逻辑保持不变。[迁移测试](../../tests/test_p7_relocation.py)拒绝旧清单直接重放。

```sh
export ORPROOF_BASELINE=ef6537a6fe886f2592c22508820cedd727eafe579ffb3458da1031fcca55fbee
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_backend_gate tests.test_p7_relocation tests.test_p7_research_host tests.test_p7_m3_review
```

## 173. 研究与基础设施职责分工

[上版清单](../../tests/p7/p7-m414.lock.json)保留标识 `ef6537a6fe886f2592c22508820cedd727eafe579ffb3458da1031fcca55fbee`。在 1113 个受保护文件中，仅 [AGENTS.md](../../AGENTS.md) 的摘要改变。没有改动核验器、删减保护项或更改冻结检查规则。[迁移测试](../../tests/test_p7_relocation.py)逐项恢复旧清单，拒绝旧标识重放。历史实验仍归属原版本。

```sh
export ORPROOF_BASELINE=9d86518f01252dbe1bb4b469d32fe0267728a0a0b43fa62e40dd6e2bdb7bf9f7
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_relocation tests.test_preflight
```

## 174. 公共语言入口

[上版清单](../../tests/p7/p7-m415.lock.json)的标识为 `9d86518f01252dbe1bb4b469d32fe0267728a0a0b43fa62e40dd6e2bdb7bf9f7`。原有 1113 个文件逐项未变。将扩展语法、执行调度和可选展开移至 [orproof](../../orproof/driver.py)，连同包和命令入口共增加 5 个受保护文件。现有 Python 核验器、Lean 库和冻结规则保持原样。[迁移测试](../../tests/test_p7_relocation.py)核对这五个摘要、恢复上一版清单并拒绝错误版本。历史结果仍归原版。

```sh
export ORPROOF_BASELINE=7942898f09d8ce01c055daad8a43e352d67d7f413b01d310ad8f51848dd46078
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_unified tests.test_p7_relocation tests.test_preflight
```

## 175. 动态整数子问题与解恢复

[上版清单](../../tests/p7/p7-u123.lock.json)保留标识 `7942898f09d8ce01c055daad8a43e352d67d7f413b01d310ad8f51848dd46078`。在原有 1118 项中，只改动 [命令参数](../../orproof/__main__.py)和[执行调度](../../orproof/driver.py)。新增[整数块前端](../../orproof/integer.py)、[求解适配器](../../orproof/solver.py)和[证明生成](../../orproof/transfer.py)，共保护 1121 个文件。Python 核验器、Lean 库和冻结检查规则不变。求解器返回的数值在 Lean 中重新核验。[迁移测试](../../tests/test_p7_relocation.py)逐项比对五个文件，恢复上一版清单并拒绝旧标识。

```sh
export ORPROOF_BASELINE=dc204ef5f1485eb320ceb57d144bd7438fcb5527767f2ee26d40dc6751283c3a
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_integer tests.test_p7_relocation tests.test_preflight
```

## 176. 数学声明与程序族证明入口

[上版清单](../../tests/p7/p7-u456.lock.json)保留标识 `dc204ef5f1485eb320ceb57d144bd7438fcb5527767f2ee26d40dc6751283c3a`。在原有 1121 项中，修改了[数学语法](../../orproof/language.py)和[执行调度](../../orproof/driver.py)，另新增[程序族后端选择](../../orproof/family.py)及[反馈整理](../../orproof/feedback.py)。现有 Python 核验器、Lean 库和冻结规则保持不变。[迁移测试](../../tests/test_p7_relocation.py)逐项检查四个前端文件并恢复旧清单。旧回执仍归原版。

```sh
export ORPROOF_BASELINE=284d240d84c4f38bcff044931919cc0f116404111a370b94655fc012e3ec2338
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_quantified tests.test_p7_relocation tests.test_preflight
```

## 177. 成本记录与二元原模型证明

[上版清单](../../tests/p7/p7-u789.lock.json)保留标识 `284d240d84c4f38bcff044931919cc0f116404111a370b94655fc012e3ec2338`。在 1123 项中调整了执行调度、程序族调度和整数调用的计时，加入[成本记录](../../orproof/cost.py)、[证明生成](../../orproof/binary.py)和[二元行列引理与解码器](../../library/p7/BinaryRows.lean)。现有 Python 核验器与冻结规则保持不变。[迁移测试](../../tests/test_p7_relocation.py)核对六个文件、逐项拒绝改动并恢复旧版清单。新回执须从原输入重建。

```sh
export ORPROOF_BASELINE=c8f2c441bb97bcf17c91f4952ee6195edcf21b7068f3f04af6aa941b362b6757
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_u1012 tests.test_p7_relocation tests.test_preflight
```
