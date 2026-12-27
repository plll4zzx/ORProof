# ![ORProof](docs/guides/images/orproof.svg)

**面向人与 Agent 的运筹优化研究语言，用机器可核验的证明说明算法提供什么保证。**

[English](README.md) · [中文入门](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/compose.md) · [技术报告](paper/README.md) · [开发计划](https://github.com/plll4zzx/ORProof/blob/develop/docs/implementation-plan.md) · [版本说明](RELEASE.md)

**v0.3.0-alpha 候选版**，用于研究与复现。独立验收待办。

[ORProof Agent](https://github.com/plll4zzx/ORProof-Agent) 提供可选的研究用 Skill、本地 MCP 服务和 Codex 插件。当前预览版支持检查固定整数优化实例、运行候选算法和重放 Lean 证明。

![Agent 先交付样例答案，接入 ORProof 后根据反例修订算法，再交付答案和证明](docs/guides/images/agent-comparison-zh.gif)

Fig. 1-1-1. 样例同样得到 23 分，接入 ORProof 后多验证了什么？

本例先让 Agent 用[初始算法](examples/p7/assembly/serial.orp)求解一笔订单。加入 ORProof 后，再用只有一份库存和一个配件的订单检查算法。程序扣了库存，却没有记下套件。Agent 把三项更新合并，[修订程序](examples/p7/assembly/match.orp)在小订单上得到 3 分。Lean 另行核验了类型化程序对所有合法输入的最优性。

这是流程演示。原流程只检查一笔样例是演示设定，未测量两组 Agent 的成功率。[复现步骤](#1-用一个订单发现错误) · [实测结果](#2-比较五种算法) · [静态流程图](#4-研究边界)

## 1. 用一个订单发现错误

在仓库根目录用 Python 3.11 执行以下命令。这个实验只使用标准库。

```sh
python -m frontends.experiment
python -m frontends.experiment --case 13 5
python -m frontends.experiment --case 1 1
```

每套套件需要一份库存和一个配件，收益 3 分。单件只消耗一份库存，收益 1 分。两类最多各卖八份。库存 13、配件 5 时，有缺陷的程序也能拿到最优的 23 分。

库存和配件各一份时，[顺序更新](examples/p7/assembly/serial.orp)先扣库存，再读更新后的库存计算套件数，结果用掉了库存却没有记下套件。程序报告 `E_INVARIANT`。[同步更新](examples/p7/assembly/match.orp)在扣减前读取两个数量，得到 3 分。

## 2. 比较五种算法

![五种算法的最优、满足契约但未达最优、违反契约的输入计数](docs/guides/images/algorithm-results-zh.svg)

Fig. 2-1-1. 限售算法有 126 次满足契约但未达最优。顺序更新有 181 次违反契约。

Table 2-1-1. 同一契约下的 324 个输入与独立的 Lean 证明结果。

| 程序 | 改动 | 满足契约 | 达到最优 | 程序族结论 |
| --- | --- | ---: | ---: | --- |
| [match](examples/p7/assembly/match.orp) | 固定批量 | 324 | 324 | 最优 |
| [doubling](examples/p7/assembly/doubling.orp) | 批量翻倍 | 324 | 324 | 最优 |
| [direct](examples/p7/assembly/direct.orp) | 闭式计算 | 324 | 324 | 最优 |
| [limited](examples/p7/assembly/limited.orp) | 单件限售四份 | 324 | 198 | 二倍界 |
| [serial](examples/p7/assembly/serial.orp) | 拆分更新 | 143 | 143 | 未证 |

![顺序更新的 181 个失败输入和限售算法的 126 个非最优输入](docs/guides/images/assembly-grid.svg)

Fig. 2-1-2. 两种改写在相同输入网格上的结果。

每个输入枚举 81 个候选决策。有限枚举说明这些输入的结果，程序族结论另见 [Lean 重放步骤](docs/guides/quickstart.md#3-run-lean)。

## 3. 替换算法

[闭式算法](examples/p7/assembly/direct.orp)先组套件，再把剩余库存用于单件。

```text
program v1

algorithm DirectAllocation() implements host
  return x = min(8, min(a, b)), y = min(8, a - min(8, min(a, b)))
```

```sh
python -m frontends.compose examples/p7/assembly/match-task.json --program examples/p7/assembly/direct.orp
python -B -m orproof check --program examples/p7/audit/dynamic.orp --task examples/p7/audit/residual.json
```

第一条命令的样例结果应为 5 套、8 件。`Lean family not_run` 表示本次未运行族证明。第二条命令检查另一份程序与指定任务的对应。完整核验请使用干净检出并按[环境指南](docs/guides/quickstart.md#3-run-lean)安装工具链。

## 4. 研究边界

![从原问题、Agent 设计算法、ORProof 生成证明义务，到 Lean 核验和修订](docs/guides/images/proof-flow-zh.svg)

Fig. 4-1-1. 保持模型和目标保证不变，在未闭合的证明义务处修订算法或证明。

Agent 提出模型、算法和证明。ORProof 保存输入与修订、执行算法并生成证明义务。求解器可以提供候选，Lean 核验受支持片段中的数学命题。

自动证明路径支持部分确定性整数程序，包括直线代码和连续的顶层标量循环。作者给出循环不变量和递减量。解析、翻译以及与实际解释器的对应仍有信任假设。当前版本不适合生产决策。

### 4.1 找到了四色解，为什么三色不行？

MIPLIB 的两个边着色模型分别有 36,864 和 73,728 个二元变量。我们从中选出相同的 12 条边，核对原矩阵中的 21 对冲突。只要这 12 条边无法用三色着色，整张图就至少需要四种颜色。

![三色方案在顶点 0 冲突，给边 0–7 换上第四种颜色后冲突消失](docs/guides/images/obstruction.svg)

Fig. 4-1-2. 左图是漏掉一对冲突时可行的反例。右图只展示局部修复。完整模型的四色上界来自逐行复核的 MIPLIB 公开解。

[同一份证明](examples/p7/miplib/FourResources.orp)在 Lean 中排除了所有三色分配。矩阵到定理前提的转换由程序在运行时核对，尚未在 Lean 内核中证明。按[复现指南](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent.md#1756-%E4%BB%8E%E5%9B%9B%E8%89%B2%E8%A7%A3%E5%88%B0%E4%B8%8B%E7%95%8C%E8%AF%81%E6%98%8E)准备环境后，第一条命令离线检查证明和反例，第二条下载并核对一个完整模型。

```bash
python -B -m tests.p7.assignment_demo proof --out .tools/colors-proof
python -B -m tests.p7.assignment_demo chromaticindex512-7 --download --out .tools/colors-512
```

在 Hard 实例 `nursesched-medium-hint03` 的完整标准化模型上，Lean 内核已核验 **66 ≤ 最优值 ≤ 115**。[定价证书](examples/p7/miplib/pricing-refined.json)将[此前的下界 62](examples/p7/miplib/rounding.json)提高到 66。使用原始输入和候选点可[重放证明](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent.md#17613-%E9%87%8D%E6%94%BE%E5%A4%9A%E5%B1%82%E4%B8%8B%E7%95%8C%E5%92%8C%E5%B1%80%E9%83%A8%E5%88%86%E7%A6%BB%E5%AE%9E%E9%AA%8C)。上下界还差 49，原始 MPS 与标准化模型的对应仍依赖运行时检查。

[五条研发线](https://github.com/plll4zzx/ORProof/blob/develop/docs/implementation-plan.md#118-%E4%BA%94%E6%9D%A1%E7%A0%94%E5%8F%91%E7%BA%BF%E7%9A%84%E5%AE%9E%E6%96%BD%E4%B8%8E%E9%AA%8C%E6%94%B6) · [通用能力缺口与证据](https://github.com/plll4zzx/ORProof/blob/develop/docs/development-status.md#174-%E9%80%9A%E7%94%A8%E8%83%BD%E5%8A%9B%E7%BC%BA%E5%8F%A3%E5%8F%B0%E8%B4%A6)

`markshare2` 仅复核了目标值为 1 的可行解。四例均为公开对照，不能据此判断其他 Agent 无法求解或证明。

## 5. 复现实验

- [从原始 MPS 字节到整数规划最优性的 Lean 内核证明](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent.md#1758-%E4%BB%8E%E5%8E%9F%E5%A7%8B%E5%AD%97%E8%8A%82%E8%AF%81%E6%98%8E%E6%9C%80%E4%BC%98%E6%80%A7)
- [技术报告](paper/README.md)包含 Lean 证明、变异实验、原始结果与失败记录。复现实验使用报告指定的历史快照。
- [公开对照](https://github.com/plll4zzx/ORProof/blob/develop/docs/implementation-plan.md#1139-%E5%85%AB%E4%B8%AA%E5%85%AC%E5%BC%80%E5%AE%9E%E4%BE%8B%E7%9A%84%E5%88%86%E7%BB%84%E5%A4%8D%E6%A0%B8)登记 LLM4MIP 八题，另有 OptinAGI 对照计划。公开样例不计入独立未见题。
- `dfn-bwin-DBE` 重建候选经精确可行性检查得到 73,623.79。树形动态规划得到相同费用。[条件下界定理](library/p7/TreeCover.lean)仍需与原始模型和递推表绑定，完整最优性证明待完成。
- 按 [Agent 指南](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent.md)另行取得公开数据，记录提交、工具链、输入摘要和结论范围。

## 6. 参与项目

接下来重点验证模型变换、程序实现对应和未见问题上的自主研究能力。详见[开发状态](https://github.com/plll4zzx/ORProof/blob/develop/docs/development-status.md)、[Agent 接入规划](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/agent-integration-plan.md)和[项目交接](https://github.com/plll4zzx/ORProof/blob/develop/docs/guides/handoff.md)。

[下载独立 Logo](docs/guides/images/orproof-mark.svg)。参阅[贡献指南](https://github.com/plll4zzx/ORProof/blob/develop/CONTRIBUTING.md)与[安全说明](SECURITY.md)。引用实验结果时请使用[引用信息](CITATION.cff)并写明提交与实验编号。

ORProof 自有软件采用 [MIT 许可证](LICENSE)。论文及第三方材料的范围见[版本说明](RELEASE.md#3-license-and-external-material)。
