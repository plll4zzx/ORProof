# ORProof · 面向 Agent 的运筹优化研究语言

> 写作日期：2026-12-20
>
> 范围：当前能力、首次运行、研究路线与文档入口。

ORProof 让研究者和 Agent 从数学保证出发构造优化算法，在修改程序时同步检查证明，并在满足保证的候选中寻找更好的解法。Lean 核验数学命题，ORProof 记录模型、程序、证明目标及其依赖。

## 1. 当前能做什么

当前支持有限离散优化的部分模型、程序与证明。**本轮优先核对原始输入、带类型的中间表示和 Lean 命题是否一致**，再让 Agent 根据未解义务改进模型、算法和证明。逐项实现和未解问题见[开发状态](docs/development-status.md)。

- [双机调度](docs/examples/scheduling.md)从反例出发搜索程序和阈值，核验相对于指定下界的 $4/3$ 保证与紧性。
- [顶点覆盖](docs/legacy/p7-public/p7.md)已有无权匹配、加权原始对偶两个构造程序的抽象机器族定理。[LP 舍入](docs/legacy/p7-public/p7.md#7-从-lp-证书到参数化舍入程序)在证书前提成立时也已核验参数化程序的两倍界。精确搜索仍限于有限对照。
- [公开作业车间](docs/legacy/p7-public/benchmarks.md)在六题上比较启发式程序。最早开工策略首次通过 4/6，修订后开发集重测通过 6/6。另在[六道公开留出题](docs/legacy/p7-public/benchmarks.md#63-新样本结果)上，固定模板与修订程序均通过 6/6。程序族保证仍待验收。
- [容量选址](docs/legacy/p7-public/facility.md)在 OR-Library 的 `cap41` 上用流证书核对下界。[Lean 实例证明](docs/legacy/p7-public/facility.md#9-怎样在-lean-中证明原整数模型的最优性)核验了首轮的两倍保证和追加实验的最优性。输入翻译仍由 Python 负责。另一次[固定预算对照](docs/legacy/p7-public/facility-selection.md)中，三种策略都未证明最优，组合策略未取得改进。

## 2. 首次运行

在仓库根目录执行下列命令。第一条检查一个背包决策，预期可行且价值为 15。第二条检查需求、设计、计划和测试之间的映射。两条命令都不需要运行 Lean。

```powershell
python -B -m frontends examples/knapsack.json --dialect orproof.problem.v1 --data examples/items.json --point examples/pack.point.json
python -B -m checks.trace --require-current
```

证明重放先按 [F0 工具链说明](formal/README.md)准备环境。其他入口见[命令与示例](docs/guides/commands.md)和 [Agent 修订协议](docs/guides/agent.md)。

## 3. 阅读与开发

从[文档总览](docs/README.md)按任务查找指南。[需求](docs/requirements.md)、[顶层设计](docs/architecture.md)和[详细设计](docs/detailed-design.md)规定目标能力。下一步按[开发计划第 6 节](docs/implementation-plan.md#6-下一阶段的开发顺序)先交付[输入与证明的对应检查](docs/detailed-design.md#55-从源输入到定理声明)。[公开基准阶段档案](docs/legacy/p7-public/README.md)保存旧设计以及实验结论。

历史代码与 0.1 至 0.4 文档见[原型存档](legacy/ORProof.md)。早期评审与已替换的冻结命令见[阶段档案](docs/legacy/README.md)。
