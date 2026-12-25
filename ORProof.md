# ORProof · 面向 Agent 的运筹优化研究语言

> 写作日期：2026-12-25
>
> 范围：当前能力、首次运行、研究路线与文档入口。

ORProof 让研究者和 Agent 从数学保证出发构造优化算法，在修改程序时同步检查证明，并在满足保证的候选中寻找更好的解法。Lean 核验数学命题，ORProof 记录模型、程序、证明目标及其依赖。

从[统一入口](docs/guides/agent.md#1720-统一检查执行和证明)检查、运行和证明同一份程序。执行记录、固定实例证明和程序族定理各有独立状态。

换机开发先读[工作区恢复步骤](docs/guides/commands.md#11-在新电脑恢复工作区)。Agent 从[交接说明](AGENTS.md)开始，查看[开发状态](docs/development-status.md)中的当前验收范围。

## 1. 当前能做什么

当前支持有限离散优化的部分模型、程序与证明。**双机调度和背包已共用[统一任务入口](docs/guides/commands.md#260-编译修订和重放统一任务)。** 同一声明绑定模型、实例、算法、保证、引理库和可编辑位置，支持授权修订与 Lean 实例证明重放。Lean 从两题的问题、数据与契约原文[独立核对实例结论](docs/language/proofs.md#9-统一任务的源输入回执)。修改评分或递归过程后，可查看[哪些局部引理必须重验](docs/language/proofs.md#10-局部引理与失效范围)。受信宿主也可[在受限环境中核验合成实例](docs/guides/commands.md#263-在受限环境中核验实例)，只返回脱敏回执。程序族保证仍需单独证明。另可[核验共同排程](docs/guides/commands.md#261-核对共同排程)，或[检查七类扩展的语义](docs/guides/commands.md#262-检查七类扩展的语义)。[里程碑进度](docs/development-status.md#11-里程碑进度)列出已验证范围、正在开发的功能与剩余缺口。

- [双机调度](docs/examples/scheduling.md)从反例出发搜索程序和阈值，核验相对于指定下界的 $4/3$ 保证与紧性。
- [顶点覆盖](docs/legacy/p7-public/p7.md)已有无权匹配、加权原始对偶两个构造程序的抽象机器族定理。[LP 舍入](docs/legacy/p7-public/p7.md#7-从-lp-证书到参数化舍入程序)在证书前提成立时也已核验参数化程序的两倍界。精确搜索仍限于有限对照。
- [公开作业车间](docs/legacy/p7-public/benchmarks.md)在六题上比较启发式程序。最早开工策略首次通过 4/6，修订后开发集重测通过 6/6。另在[六道公开留出题](docs/legacy/p7-public/benchmarks.md#63-新样本结果)上，固定模板与修订程序均通过 6/6。程序族保证仍待验收。
- [容量选址](docs/legacy/p7-public/facility.md)在 OR-Library 的 `cap41` 上用流证书核对下界。[Lean 实例证明](docs/legacy/p7-public/facility.md#9-怎样在-lean-中证明原整数模型的最优性)核验了首轮的两倍保证和追加实验的最优性。输入翻译仍由 Python 负责。另一次[固定预算对照](docs/legacy/p7-public/facility-selection.md)中，三种策略都未证明最优，组合策略未取得改进。

## 2. 首次运行

使用 Python 3.11 检查[需求分配程序](examples/p7/audit/dynamic.orp)。将 `check` 换为 `run` 可执行，配置 Lean 后使用 `prove` 核验固定实例。工程检查见[维护入口](docs/guides/maintenance.md)。

```sh
python -B -m orproof check --program examples/p7/audit/dynamic.orp --task examples/p7/audit/residual.json
```

在仓库根目录执行下列命令。第一条检查一个背包决策，预期可行且价值为 15。第二条检查需求、设计、计划和测试之间的映射。两条命令都不需要运行 Lean。

```powershell
python -B -m frontends examples/knapsack.json --dialect orproof.problem.v1 --data examples/items.json --point examples/pack.point.json
python -B -m checks.trace --require-current
```

证明重放先按 [F0 工具链说明](formal/README.md)准备环境。其他入口见[命令与示例](docs/guides/commands.md)和 [Agent 修订协议](docs/guides/agent.md)。

## 3. 阅读与开发

从[文档总览](docs/README.md)按任务查找规范、指南和案例。交付顺序见[开发计划](docs/implementation-plan.md#11-怎样阅读计划)。

- **M1 统一语言核心。** 从[装配完整研究任务](docs/detailed-design.md#27-完整研究任务的装配与核对)开始，用双机调度和背包检验换题成本。
- **M2 通用算法与证明。** [换算法](docs/detailed-design.md#46-更换算法时如何验收证明义务)后重新生成义务，说明哪些引理仍适用。
- **M3 数学保证驱动的自主研究。** [按目标选择多种方法](docs/detailed-design.md#933-从目标选择多种研究方法)，保留失败和改进依据。
- **M4 跨领域通用性验收。** 冻结核心后独立选题，记录扩展成本和失败。
- **M5 产业化能力。** 用授权历史检验服务预算、审批与回退。[验收计划](docs/implementation-plan.md#66-跨领域验收与生产验收)分别规定 M4 和 M5 的证据。

验收时核对[九个能力层](docs/implementation-plan.md#52-九层验收矩阵)和[五个里程碑的必交成果](docs/implementation-plan.md#53-五个里程碑的必交成果)。每层最低目标为 80%，所有必验项都要通过。[35 条安全需求](docs/requirements.md#8-安全需求)另列[验收台账](docs/development-status.md#5-安全需求台账)，适用项须 100% 通过。非线性、凸、随机、在线、多目标优化、动态规划和大规模分解的进度见[七类扩展](docs/development-status.md#13-七类扩展的现状)。

### 3.1 已有实验入口

[需求](docs/requirements.md)、[顶层设计](docs/architecture.md)和[详细设计](docs/detailed-design.md)说明目标能力。可复现实验按任务分组，证明范围和未完成项见[证据台账](docs/development-status.md#12-已有案例与适用范围)。

Table 3-1-1. 已有实验与操作指南。

| 研究任务 | 实验入口 |
| --- | --- |
| 输入、情景与解恢复 | [固定决策命令](docs/guides/commands.md#240-固定决策与语义对应)、[情景增补](docs/guides/commands.md#241-按反例增补情景)、[仿射模型重构](docs/guides/commands.md#242-仿射重构与单向松弛) |
| 修改算法与研究会话 | [程序草稿与路径证明](docs/guides/commands.md#243-程序草稿与路径证明)、[保证驱动的搜索](docs/guides/commands.md#244-从比例保证反推程序和证明)、[Agent 研究会话](docs/guides/commands.md#245-中断和恢复比例研究会话) |
| 算法对照与生产决策 | [算法与证明对照](docs/guides/commands.md#246-比较算法和证明成本)、[重构对照](docs/guides/commands.md#247-比较自动重构与直接求界)、[合成决策重放](docs/guides/commands.md#248-重放生产决策事件)、[分级实验](docs/guides/commands.md#249-多种子分级规模实验) |
| 模型和整数界 | [MIPLIB 输入核验](docs/guides/commands.md#250-核对有界整数-mps-输入)、[仿射变换与界传递](docs/guides/commands.md#251-在-mps-模型间传递界并恢复原解)、[整数分支证明](docs/guides/commands.md#252-按原目标选择整数分支) |
| 分支证明与搜索 | [分支增量核验](docs/guides/commands.md#253-增量核验整数分支)、[分支修复](docs/guides/commands.md#254-按权限修复分支证明)、[自主分支对照](docs/guides/commands.md#255-比较自主分支搜索) |
| 坐标条件与方法复用 | [局部取等条件](docs/guides/commands.md#256-从局部取等条件选择分支)、[叶节点核验](docs/guides/commands.md#257-核验叶节点与坐标证明)、[研究方法复用](docs/guides/commands.md#258-检索研究方法与追踪撤销影响)、[严格整数界](docs/guides/commands.md#259-在切分前核验严格整数界) |

[公开基准阶段档案](docs/legacy/p7-public/README.md)保存旧设计以及实验结论。

历史代码与 0.1 至 0.4 文档见[原型存档](legacy/ORProof.md)。早期评审与已替换的冻结命令见[阶段档案](docs/legacy/README.md)。
