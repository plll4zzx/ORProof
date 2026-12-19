# ORProof 0.1 至 0.4 · Python 原型存档

> 更新日期：2026-12-20  
> 范围：P0 原型与早期设计。下列命令均在 `legacy/` 中运行。[返回项目首页](../ORProof.md)。

**ORProof 希望让研究者和 Agent 从数学保证出发构造优化算法，在改写程序时同步检查证明，并在保证成立的范围内寻找更好的算法。**

当前可执行版本是 0.4 研究原型。新架构采用 Lean 4 与 Mathlib 作为数学基础，ORProof 负责优化语义、问题变换、算法构造与证明搜索。Lean 接入实验尚未完成。

1. [顶层设计](../docs/architecture.md)回答五个基础问题，用加权顶点覆盖贯穿模型、算法与证明的联合搜索。
2. [需求规格说明书](../docs/requirements.md)定义用户场景、保证范围、失败语义和验收要求。
3. [详细设计](../docs/detailed-design.md)定义类型、数学与算法语义、证明规则、反向推导和 Agent 接口。
4. [开发计划与验收基线](../docs/implementation-plan.md)列出 Lean 前置实验、P1 至 P7 的工作包、迁移路径和交付条件。

运行原型使用 Python 3.9+。从[0.4 反推调度策略](docs/quickstart-v04.md)开始。编写循环和重放反例见[0.3 算法编程指南](docs/quickstart-v03.md)，策略搜索和证据组合见[0.2 使用指南](docs/quickstart-v02.md)。数学原理与早期实验见[研究提案](docs/orproof-design.md)。

0.4 可以从双机调度模板的放置条件和领域引理推导阈值，独立复核局部证书，并用可达反例筛选候选。导出的单循环算法可以修改和检查。可选的 Z3 后端支持同一实例上的增量重验。任意输入规模的循环证明与实现细化仍然开放。

```powershell
python -B orproof.py derive tasks/derive.json --verify results/derived-conditions.json
python -B orproof.py synthesize tasks/derive.json --target 4/3
python -B orproof.py check models/schedule.orp algorithms/place.json
python -B orproof.py run models/knapsack.orp algorithms/pack.json
python -B orproof.py replay models/two_machines.orp algorithms/place-unguarded.json results/unguarded-replay.json --data models/unit-pair.json
python -B orproof.py synthesize tasks/schedule.json --target 4/3
python -B orproof.py synthesize tasks/schedule.json --nonworse
python -B orproof.py verify models/two_machines.orp results/schedule-combined.json --data models/five_jobs.json --decide
```

设计测试包括删除全部示例后核心语义仍完整，同一条保证可以由不同算法提供，修改算法能定位失效的证明，以及收紧保证能驱动系统找出新策略或给出可核查的障碍。

## 1　语言要表达什么

一个问题族 P 包含输入 I、输入假设 A(I)、决策空间 X(I)、可行谓词 F(I,x)、目标 f(I,x) 与优化方向。可行集合可能为空，最优值可能不取到，目标可能无界。定义最小化问题的值为可行目标的下确界。最大化对目标取负后复用最小化规则，返回时恢复方向。多目标优化须另行定义偏序和输出要求。

一个算法包含状态 S、初始化、可选转移、不变量、停止判据和输出映射。策略 π 在允许的转移中选择。证明必须说明它对哪些 π 成立。若只用到候选排列的覆盖性质，则对一切返回完整排列的策略成立。若用到分布、独立性或公平性，则这些条件也必须写进契约。

三个量词各有用途。

Table 1-1-1. 各种量词所覆盖的范围。

| 层次 | 要证明的命题 | 示例 |
|---|---|---|
| 算法族 | 对所有符合假设的 I 和策略 π 成立 | 有限域完整分支搜索终止且正确 |
| 实现 | 每个程序步骤细化算法允许的抽象步骤 | 缓存的目标增量等于重新计算的差 |
| 实例 | 验证器接受见证后，这个 I 上的结论成立 | 目标为 15 的可行背包，所有候选均不超过 15 |

原型实现规则限制和实例重放。下文的归纳论证是人工数学证明，尚未交给通用证明助手检查。Python 实现到抽象语义的细化也尚未形式化。

## 2　通用内核的接口提案

以下签名是后续语言的设计，当前可执行语法见第 5 节。P 和 I 是类型参数。不同模型、不同实例、不同作用域的证据不得混用。

```text
Region<P,I>                      原问题可行域中的一个区域
Feasible<P,I,x>                  x 满足原始约束
Bound<P,I,R,L>                   R 内每个可行目标都不低于 L
Cover<P,I,R,children>            R 的每个可行点都在某个子区域里
Empty<P,I,R>                     R 中不存在可行点
Score<R>                         排序用的值
Move<P,I,N>                      在邻域 N 中构造候选
Refines<A,B>                     A 的行为满足 B 的规约
```

对最小化，令 Ω 为根区域。下面是小型证明规则库的接口。每条规则都要有数学语义和核验过程。

Table 2-1-1. 目标规则库的前提与结论。

| 规则 | 输入 | 结论 |
|---|---|---|
| witness | 可行性证据与准确核价 U | 全局最优值 ≤ U |
| aggregate | 区域覆盖和所有非空子区域的下界 | 父区域下界等于所给下界的最小值。全部为空时得到 Empty |
| prune | 局部下界 L 和全局可行值 U，且 L ≥ U | 此区没有严格更优的解 |
| tighten | 同一区域的两个下界 | 两者较大值仍是下界 |
| close | 根下界 L 与可行目标 U，L = U | 全局最优 |
| improve | 可行候选且费用不增 | 继承原解的上界及已有的适用质量保证 |
| relax | 每个原可行点可映射到松弛可行点且费用不升 | 松弛下界可传回原问题 |
| recover | 提供回映射、可行性和目标关系 | 用重构后的解恢复原问题的解及相应保证 |

**特别容易出错的三处。** 子区域下界不能直接当全局下界。两个合法下界不能无条件相加。松弛问题找出的解必须恢复并核验可行性，才能成为原问题的可行见证。

为最小化问题证明 U−L≤ε，立即得到加性误差保证。若 ρ≥1 且 L>0，U≤ρL 可推出乘性保证。若全局界不足，也可以只证明邻域最优、可行性、非劣性或概率命题。不同性质之间是偏序关系。有限时间的经验均值不能升级为所有输入上的保证。

## 3　算法构造与 Agent 的分工

以下为目标语法草案，目的是使证明义务在产生它的代码旁边出现。

```text
algorithm Explore<P: FiniteDomain>(problem: P, policy: Policy)
  requires policy.order : Permutation
  maintains feasible(best) when present
  maintains cover(open, excluded, evaluated)
  decreases multiset(rank(region) for region in open)
  ensures optimal(best) or infeasible(problem)
{
  while open.nonempty {
    let r = open.pop(policy)
    match inspect(r) {
      Empty(proof)       => discard(r, proof)
      Bound(l) if l >= U => prune(r, l, best)
      Singleton(x)       => evaluate(x)
      otherwise          => push_all(policy.order(split(r)))
    }
  }
}
```

运行时无可行见证时不能通过上界剪枝。提前停止应返回剩余区域及其界，完整判定的后置条件需改成部分结果。已找到可行点但没有闭合证明时，状态为 feasible。当前尚无见证且不能排除所有区域时，状态为 unknown。

**Agent 修改的三个范围**

1. 改排序、选择分支变量或提出候选。只要输出满足规定类型或通过运行时检查，可以复用通用证明。
2. 改有效界、割、支配规则、邻域剪枝或问题重构。需要相应的有效性、覆盖性或等价性引理。若暂时未证，可以将预测值用于排序。
3. 改假设、数学目标、证明规则或验证器。此举改变了要证明的命题或可信基础，应作为独立版本审查。生产环境应由宿主固定模型和目标，隔离候选程序与检查器。

0.2 的搜索报告输出参数区间、所用条件、候选费用、淘汰原因、证明范围和适用的反例。未实现自动引理发现、开放式证明脚本或通用反例生成。

### 3.1　从数学保证出发搜索算法

将算法本身作为外层优化问题的决策变量。宿主固定问题族、输入假设、必须成立的保证和评价标准。Agent 可以改算法结构、策略和证明思路。每次修改都要报告未解决的目标。只有满足硬性要求的候选才能进入最终选择。

建议工作流为**提出数学保证 → 推导允许的算法操作 → Agent 搜索算法 → 增量验证 → 性能优化**。若反例暴露当前选择规则过弱，可以修改作业顺序、状态表示或回退方式。若卡在一个过松的下界，可以寻找更强的界。搜索失败只能说明当前尝试的范围和原因。

“更好”要写明比较对象。最坏情况保证更强、对每个输入都不劣于原算法、在指定数据上平均更快是三个不同目标。双机调度的[设计与推导](docs/orproof-design.md)和[可运行实验](docs/schedule_synthesis.py)演示了这种区别。

## 4　如何超越分支定界

Table 4-1-1. 不同算法族的证明需求。

| 算法族 | 状态和关键算子 | 可复用的证明 | 特殊义务 |
|---|---|---|---|
| 整数规划与约束规划 | 部分域、传播、分支 | 覆盖、排空、上下界 | 传播不删除有效补全，割对作用域有效 |
| 动态规划 | 状态摘要、转移、合并 | 良基归纳、最优子结构 | 相同摘要保留相同的未来可行集和收益关系 |
| LP 与凸优化 | 原始解、对偶解、迭代点 | 弱对偶、界闭合 | 对偶可行性、适用条件、数值误差 |
| Benders 与列生成 | 主问题、子问题、割或列 | 界的传递、重构 | 割有效，定价无改进需有全局证据 |
| 局部搜索与 ALNS | 当前解、历史最好解、邻域 | 接受时核验、有限预算 | 允许中间不可行，历史最好解须可行。局优声明要求覆盖指定邻域 |
| 随机优化 | 分布、随机过程、势函数 | 期望或高概率命题 | 独立性、信息可见性、停止时间条件 |

这些扩展各自需要证明库。比如把 TSP 的两倍近似移到图论库，由最小生成树、三角不等式及捷径引理共同导出。在通用层只保留“接受更好的可行解继承既有质量界”这条规则。对于连续问题，不能用有限域穷尽的归纳替代收敛或对偶证明。

## 5　当前能运行的语言

算法文件使用 `orproof.algorithm.v1`。参见[调度示例](algorithms/place.json)、[背包示例](algorithms/pack.json)及[语句与表达式说明](docs/quickstart-v03.md)。`check` 检查当前输入全部可达选择，`run` 按偏好执行，`replay` 重现失败路径。可选的 `--smt` 用 Z3 检查固定输入下的局部归纳条件。

模型文件为 UTF-8，每行一条声明，# 开始注释。表达式采用受限 Python 语法解析为内部树，不执行任意 Python 代码。

```text
param n = 5
param w = [2, 3, 4, 5, 9]
param v = [3, 4, 5, 8, 10]
var x[n] in 0..1
require sum(w[i]*x[i] for i in range(n)) <= 10
maximize sum(v[i]*x[i] for i in range(n))
```

- 内联 param 接受 JSON 整数和非空数组。外部参数用 `param n` 和 `param p[n]` 声明并从 `--data` 绑定。定长向量可为空，空求和为零。var 声明一个整数或一维整数向量，域为闭区间。下标从 0 开始。
- 支持加、减、乘、负号和编译期整数取模。数组允许决策变量索引，须通过区间安全检查。支持 sum、min、max 和每层单个 range(n) 的生成式。
- require 支持单个 <=、>=、== 比较及 all_different。只允许一个 minimize 或 maximize 目标。示例文件均为具体数据与模型的合并形式。
- 分支策略 choose 取 first 或 widest，order 取 low、high 或 bound。budget 为非负整数或 full。ensure 为 bounds 或 decide。bounds 不保证一定能在预算内找到可行点。预算统计进入处理的节点，排序预估和证书检查不计入该数。
- 运行时传入 --decide 可独立要求完整判定。对部分预算构建会拒绝该要求。若一个部分搜索的结果碰巧足以闭合所有界，可通过 verify --decide 单独确认该实例。
- LP 采用独立 JSON 适配器，支持 min cᵀx 且 Ax≥b，x≥0。系数和见证为整数或分数字符串。它检查外部提供的解和对偶乘子，尚不生成 LP 解。

### 5.1 复现原有分支搜索与线性规划核验

在 ORProof 目录中运行下列命令。Windows 下可将 python3 换为 python。

```bash
python3 orproof.py check models/knapsack.orp algorithms/exact.json --decide
python3 orproof.py run models/knapsack.orp algorithms/fast.json quick.json
python3 orproof.py run models/knapsack.orp algorithms/exact.json proof.json --decide
python3 orproof.py verify models/knapsack.orp proof.json --decide
python3 orproof.py run models/schedule.orp algorithms/exact.json
python3 orproof.py run models/tsp.orp algorithms/exact.json
python3 orproof.py lp models/cover.lp.json models/cover.witness.json --decide
python3 -m unittest -v
```

试运行 `python3 orproof.py check models/tsp.orp algorithms/invalid.json`，会看到 E_GOAL。将预算改成 full 或将承诺改成 bounds 可通过。若宿主已固定要求完整判定，只有前一种改法能满足请求。

### 5.2 同一对配置的结果

Table 5-2-1. 有限域分支搜索结果。

| 输入 | 方向 | 8 节点后可行值 | 8 节点后已证区间 | 完整搜索 | 完整搜索访问节点 |
|---|---|---:|---|---:|---:|
| knapsack | 最大 | 12 | [12,27] | 15 | 49 |
| schedule | 最小 | 7 | [3,7] | 6 | 33 |
| tsp | 最小 | 35 | [7,35] | 34 | 211 |
| impossible | 最小 | 无 | 已证不可行 | 不可行 | 7 |

这里的 TSP 为五城费用表。使用通用区间界，未使用专门的生成树界。三个区间较宽，说明建模能力和求解效率需要分开评估。

## 6　原型的证明思路和可信边界

**区间归纳。** 常数的界等于自身，变量的界来自当前整数盒。加法、减法和乘法分别通过端点和、交叉端点差和四个端点积的极值包围实际结果。单调归约分别作用于上下端点。索引表达式在允许索引的各项中取包围区间。通过表达式树的结构归纳得到目标下界。若比较中的区间已排除满足条件的可能，或不同变量在 all_different 中被固定为相同值，就能证明该盒为空。在单点盒上这些运算精确。

**覆盖归纳。** 每次选择一个非单点变量，按它的每个整数值产生一个子盒。子盒并集等于父盒，沿任何路径的非单点变量个数严格减少。叶证据分为 empty、point、cut、open。重放器对每个盒重新计算下界，并检查分支数和每个子盒。cut 必须有可行见证且下界不小于最终目标。open 仍计入根下界，故提前停止不会悄悄遗失区域。若所有叶为空就证明不可行，否则根下界是未排空叶的下界最小值。若搜索完整且存在可行点，所有非空叶均不可能改善最终见证，故可证全局最优。

**连续问题。** 对可行的 x 和满足 y≥0、Aᵀy≤c 的 y，有 bᵀy≤yᵀAx≤cᵀx。示例中 A 的两行是 (2,1)、(1,2)，b 和 c 都是 (1,1)。令 x=y=(1/3,1/3)，两端均为 2/3。验证器使用有理数，无需浮点容差。

**边界。** 重放器不调用搜索过程，但与执行器共享模型解析和区间求值代码。证书确认给定模型上的结论，不认证分支实际访问顺序、性能统计或模型与业务意图的一致性。检查器、数学规则、Python 运行时与资源充足假设仍需信任。穷举可能产生指数级证书，示例适用于小规模研究。请勿直接处理不受信任的大型输入。当前版本不含通用约束求解器、完整连续建模前端、任意启发式自动证明或已形式验证的编译器。

## 7. 从原型到通用语言

0.1 至 0.4 作为 P0 原型保留。[原型阶段存档](docs/prototype-plan-v04.md)记录原有版本目标与验收结果。[新计划](../docs/implementation-plan.md)按能力安排后续交付。

1. 先验证 Lean 中的定理能否绑定到实际核心程序。P1 至 P2 分离符号问题与具体实例，支持用户编写带契约的过程和搜索算法。
2. P3 至 P4 机器检查首个算法族定理，建立精确算法与启发式共享的优化理论库。
3. P5 至 P6 从证明目标推导可修改的算法步骤，让 Agent 搜索、修复和比较程序。
4. P7 冻结核心后，用无权和加权顶点覆盖验证新增问题、精确算法、近似算法和变换证明能否只靠语言与库完成。
