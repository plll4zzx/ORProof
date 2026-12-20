# ORProof 阶段档案

> 写作日期：2026-12-20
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

新运行使用右列的[冻结清单](../../checks/p7.lock.json)。旧报告沿用左列。只有需求索引在 380 项中改变。清单之外的 P7 重放程序同时调整了基线校验。[兼容记录](../../tests/p7/relocation.py)逐文件限定允许的新旧摘要对。作业车间重建原选题前的 401 项清单，并核对原始回执列明的扩展。选址重放只在旧版报告的其他字段完全匹配时恢复旧作用域。历史选型继续绑定旧的开发报告，不能将新生成的报告替换进去再沿用旧的选择身份。

在仓库根目录执行以下检查。第一条核对现行基线，第二条验证迁移范围及拒绝第三种摘要、错版本和预算改写的行为。重放原版本时使用该版的命令与输入。

```powershell
python -B -m checks.freeze --expect 8637c359ad46743e0a0da7148418774ce7a19bfc457ef2c113abd9b1ff5ea8c3
python -B -m unittest tests.test_p7_relocation
```

本次迁移的调度、选址和覆盖专项检查通过 37 项，最终副本的需求追踪、基线负例与调度归档检查通过 24 项。两组有重叠。选址原始评价结果与归档摘要一致，新调度冻结记录也已原样重放。这些检查不构成新版全量回归。
