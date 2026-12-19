# P1 独立契约与数学结构

> 写作日期：2026-12-20
>
> 范围：P1-05 至 P1-07 的可执行接口、Lean 重放、失败诊断与已知边界。

## 1. 同一个解为什么会通过一项保证又违反另一项

三个作业各耗时 2，在两台机器上的最短完工时间为 4。总工时的一半为 3，给出了下界。将一个作业放在第一台，两个放在第二台，得到的完工时间为 4。这满足相对最优值的系数 1，却违反相对下界的系数 1。只要把两项保证都交给宿主，Agent 就能看到差异。

在项目根目录运行以下两条命令。第一条验证背包最优出口，退出码为 0。第二条重放上述调度反例，退出码为 1。

```powershell
python -B -m frontends.contract examples/knapsack.json examples/contracts/decision.json --data examples/items.json --exit examples/contracts/pack.exit.json
python -B -m frontends.contract examples/two_machines.json examples/contracts/workload.json --data legacy/models/three_jobs.json --exit examples/contracts/three.exit.json
```

读取第二份报告的 `exits[0].goals`。第一项为 `proved`，第二项为 `refuted`，对应的比较基准和数值分开记录。`conclusion` 仍为 `optimal`。下界本身若错误，报告会将相应目标标为 `blocked` 并附上违反该界的可行点。

## 2. 宿主如何固定要求

[契约声明](../core/contracts/spec.py)把问题、输入域、动作量词、停止要求、预算和质量要求合并为不可变对象。见[完整判定](../examples/contracts/decision.json)和[两个比较基准](../examples/contracts/workload.json)。声明版本是 `orproof.contract.v1`。

Table 2-1-1. 契约关键字段。

| 字段 | 可选值 | 核验语义 |
| --- | --- | --- |
| `scope` | `instance`、`finite`、`family` | 单实例、固定非空输入集、问题声明的全部合法输入 |
| `actions` | `all`、`fixed` | 全部允许选择或固定选择器。留给后续程序核验 |
| `stop` | `solution`、`decision`、`bounded` | 返回解、完整判定、允许部分出口 |
| `steps` | 自然数或 `null` | 算法步数预算。限额模式要求明确数值 |
| `guarantees` | 非空列表 | 解出口逐条满足，完整判定必须要求最优 |

`--data` 和 `--exit` 可以按相同顺序重复提交，少交一个出口会报覆盖错误。有限域禁止重复实例。问题族的输入只作为样例，全部通过时仍返回 `examples_only`。`--requires` 读取额外程序前提的 JSON 数组。检查方向为宿主输入假设推出程序前提。有限输入逐个重算。问题族只直接接受真值与已有假设，其他命题保持开放，样例可以提供反例。

### 2.1 质量与方向

[出口核验器](../core/contracts/check.py)保留原始方向。`kind` 可以取以下值。

- `feasible` 和 `optimal` 分别核验可行性和全局最优性。
- `additive`、`ratio` 用 `amount` 给出非负误差或不小于 1 的系数。有理数写成 `{"rat":[4,3]}`。`reference` 可用 `optimum`，也可在最小化时用 `lower`、最大化时用 `upper` 并给出参数表达式 `bound`。精确交叉相乘允许基准为零。比例保证遇到负可行目标或负基准会阻塞。
- `nonworse` 用 `version` 和 `points` 固定每个实例的可行基准决策。逐个比较，任一退步均单独报告。此版本仅支持确定的决策表。
- `local` 用正整数 `hamming` 指定邻域半径，逐个检查给定半径内的可行点。半径变化会改变契约身份。

### 2.2 出口与证据

`solution` 需要 `point`，核验器自行计算约束和目标。`infeasible` 需要穷举全部决策。`partial` 需要 `incumbent`、`lower`、`upper` 和非空的 `frontier` 决策列表。原方向的对偶界由枚举重验，另一端必须与当前可行解一致。没有当前可行解时该端和 `incumbent` 同为 `null`。前沿须覆盖全部可行改进点，缺失时返回具体决策。部分结果的最终质量保持开放。

`--limit` 默认允许每个实例枚举 100000 个决策，超出时返回 `unknown`。这项资源限制独立于算法步数。单个出口检查不会证明算法确实能产生该出口、按时终止或覆盖所有选择。`program_correctness` 保留为 `open`，完整的程序与动作量词检查属于后续阶段。命令只有在给定域的完整出口全部通过时返回 0。

## 3. 从用户的数学结构生成 Lean 定理

[结构声明](../examples/structures/distance.json)定义一个载体和二元自然数费用函数，声明三角不等式。[定理](../examples/structures/shortcut.json)指定两次前提实例化，推导直达费用不超过三段路径费用。以下命令依次检查条件定理、将定理应用到有限距离表、重放不满足前提的距离表。Lean 环境见 [F0 指南](../formal/README.md)。

```powershell
python -B -m frontends.structure examples/structures/distance.json examples/structures/shortcut.json
python -B -m frontends.structure examples/structures/distance.json examples/structures/shortcut.json --instance examples/structures/line.json
python -B -m frontends.structure examples/structures/distance.json examples/structures/shortcut.json --instance examples/structures/violating.json
```

[结构编译](../core/math/structure.py)把操作名和局部变量解析成位置。操作为一至四个载体元素到自然数的函数。性质使用全称量词、函数应用、加法和比较。具体载体是非空有限索引，操作用每个维度等长的完整表给出。

[Lean 生成器](../formal/structures.py)先对任意载体生成条件定理，再用定长向量编码具体表。Lean 用 `omega` 检查抽象推导，用 `decide` 验证所需性质，再把定理应用到该表。最终对每个声明运行[公理审计](../formal/ORProof/Audit.lean)。Python 预检可以提前报告反例，不能代替 Lean 的证明。结构名与用户文本不会直接拼成 Lean 代码。

Table 3-1-1. 能力与证据的边界。

| 对象 | 可表达 | 可执行 | 可以核验的结论 |
| --- | --- | --- | --- |
| 抽象费用函数与三角不等式 | 是 | 缺少表 | 假设三角不等式成立的条件定理 |
| 直线上三个点的距离表 | 是 | 是 | 在该表上的性质和定理实例 |
| 违反三角不等式的费用表 | 是 | 是 | 反例为 `[0,1,2]`，直达 3 大于绕行 2 |
| 最优解存在命题 | Lean 中可表达 | 不能直接产生决策 | 选择函数和正确性证明可推出存在性 |
| 实区间 $(0,1]$ 的下确界 | Lean 中可表达 | 无最小点可返回 | 下确界为 0 且无最小元素 |

最后两行分别由 [Lean 优化语义](../formal/ORProof/Optimization.lean)及 [Mathlib 扩展](../formal/bridge/Bridge.lean)覆盖。Python 前端尚未提供通用实数优化器。JSON 到 Lean 的编码仍依赖信任，核验报告不能提升为执行器细化证明。

## 4. 回归入口

```powershell
python -B -m unittest tests.test_contracts tests.test_structures
python -B -m tests.differential.replay
python -B formal/test_f0.py
```

[契约测试](../tests/test_contracts.py)覆盖基准变化、输入域收缩、负目标、零基准、逐实例退步和限额出口。[结构测试](../tests/test_structures.py)还会绕过 Python 预检，把错误表直接交给 Lean，检查缺失性质、同名弱前提、错误结论和把存在证明误作选择函数等失败情形。
