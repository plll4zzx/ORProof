# 算法、状态与动作

> 写作日期：2026-12-20
>
> 范围：文本和结构化程序的共同语义、可见信息、预算与验证条件。

## 1. 程序怎样引用任务

文本入口 `orproof.program.text.v1` 以 `program v1` 开头，用缩进划分块。`implements host` 使用宿主固定的契约。结构化入口 `orproof.program.v1` 包含 `schema`、`name`、`implements`、`procedures`、`body`。两种写法经[同一转换](../../core/program/lower.py)产生带类型的控制流。可对照[输入顺序程序](../../examples/program/greedy.orp)和[原语句表](../legacy/p2/programs.md#21-源码与类型)。

## 2. 修改程序时要重验什么

Table 2-1-1. 主要语句及其义务。

| 写法 | 执行含义 | 需要核对 |
| --- | --- | --- |
| `let`、`state` | 定义只读局部量、可更新状态 | 类型、尺寸和初始化 |
| `update x = y, y = x` | 同一旧状态求地址和右值，再一并写入 | 重复写入、索引和权限 |
| `choose`、`where`、`prefer` | 守卫决定允许动作，评分决定偏好 | 动作存在、回退及契约约束的动作范围 |
| `while`、`invariant`、`decreases` | 在循环头检查断言和度量 | 初始化、保持、严格下降、退出 |
| `call`、`return` | 调用过程或提交结果 | 前置条件、递归下降、所有出口 |
| `?repair` | 指定待填位置 | 经过该处的路径保持受阻，其他路径独立检查 |

`all` 要覆盖每个合法动作。单次执行默认取最低评分，并列时取最小编号。`fixed` 只覆盖绑定的选择器。没有允许动作时走显式回退，缺失回退报告 `E_NO_ACTION`。修改偏好可能改变轨迹和费用，即使全动作安全性定理仍可复用。

## 3. 信息与资源

在线算法在每次决策时只能使用已到达的输入。复制向量、缓存和外部调用同样受限。相同可见前缀下对照两条输入，可发现提前读取。见[在线配对检查](../legacy/p2/online.md)。

`--fuel` 限制每条执行，`--paths` 限制展开的叶子数，`--limit` 限制独立核验规模。程序主动提交的限额出口与宿主中断分列。剩余搜索区域未排空时保留已有界和可行点。参见[背包搜索](../examples/knapsack.md)和[双机结构编辑](../examples/scheduling.md)。

## 4. 由全情景保证导出允许动作

在[情景增补](../detailed-design.md#69-可证明的情景增补循环)中，宿主保留固定决策要求和全部情景。当前子问题允许暂缓检查部分情景。每次求解后，对同一个候选点检查宿主全部规则。若某个情景拒绝该点，搜索器就可以提议将该情景的全部行加入子问题。

`steps[i].allowed` 给出当前可选动作。`kind` 必须是 `add_scenario`，`parent` 绑定原任务和当前启用列表，`scenario` 取自违规情景。禁止直接提交行内容、扩大费用上限或改变决策时刻。选择顺序影响工作量，所有允许选择共用同一个终止与正确性证明。预算用完时仅保留阶段证据。见[查询与重放](../guides/commands.md#241-按反例增补情景)。

## 5. 评分缺口和路径上下文

[草稿入口](../../core/program/draft.py)允许在 `choose` 的 `prefer` 后写 `?order`，结构化表示为 `["hole","order"]`。它表示尚待提交的评分表达式。省略 `prefer` 仍表示评分恒为零。显式评分缺口不能进入常规执行。语句缺口 `?repair` 则在到达该处的分支上要求补全或证明该分支不可达。

在[容量例](../../examples/program/obligations/unfilled.orp)中，候选动作替代评分环境里的 `delta`，同时可以读取当前 `count` 和初始输入 `capacity`。`bindings` 给出变量名、槽号及 Lean 投影，`visibility` 列出输入访问位置。`goals` 中的 `domain` 给出动作范围、守卫和是否有回退。`context` 与 `route` 分别记录当前前提和到达路径。填写评分后必须在同一任务下重新提交程序。

[路径证明入口](../guides/commands.md#243-程序草稿与路径证明)目前接受离线、无资源上限、单整数决策的族最优性任务，算法类为 `total`。程序只含一个主过程和一个循环，局部变量在循环前初始化。支持线性整数表达式、断言、分支、并行赋值、提前返回和字面量范围至多 64 的选择。路径展开限制为 1024 次访问、256 条路径边和 96 项上下文。超出范围会保留结构目标并给出诊断。

## 6. 在程序中声明引理、求解子问题和恢复原解

[统一入口](../guides/agent.md#1720-统一检查执行和证明)接受常规语法和下列扩展语法。它在冻结的 v1 定型器之前展开程序。常规 `frontends.program` 入口仍使用原语法。下面的[完整示例](../../examples/p7/audit/shift.orp)对应[数量上限模型](../../examples/p7/audit/complement.json)。

```text
program v1
define reflect(bound, x) = bound - x
lemma involution(b, x) = reflect(b, reflect(b, x)) == x

algorithm Translate() implements host
  solve limit = maximize(0, 8, 3)
  solve distance = minimize(reflect(12, limit), 12, 1)
  recover quantity = reflect(12, distance)
```

第一次求解得到 8，第二次求解的下界因此为 4。恢复后的原决策为 8，原目标为 3 × 8 − 4，即 20。换成另一组数据时，必须重新核验原题。即使子问题都有最优解，恢复映射也可能丢失原问题的最优性。

### 6.1 定义和引理

在 `program v1` 之后、过程和主算法之前按依赖顺序声明。形式参数按整数解释。使用 `define` 声明整数表达式，使用 `predicate` 声明布尔表达式。名称必须唯一。声明按表达式展开，适用于整数加减乘、比较和逻辑连接。当前证明策略适合线性整数算术。

```text
define remaining(demand, used) = demand - used
predicate meets(x, y, d) = d <= x + y
lemma residual(x, y, d) when meets(x, y, d) = remaining(d, x) <= y
lemma spare(x, y, d) when meets(x, y, d) = remaining(d, x) <= y + 1 using residual(x, y, d)
```

`when` 给出证明前提。没有 `when` 时，命题对所有整数参数成立才可通过。`using` 将前面声明的一条引理实例化，作为当前证明的可用前提。可用性不代表该前提对证明必不可少。每个声明的引理都必须独立通过 Lean 审计。自动策略没有闭合目标时，结论保持开放。复杂手写证明仍可通过[受审库入口](../guides/agent.md#1718-复测过程调用和解恢复)提交。

### 6.2 求解与恢复

`solve name = minimize(lo, hi, weight)` 在闭整数区间内最小化 weight × x。`maximize` 通过权重取反转为最小化。两个端点和权重都可以依赖前面的结果。权重为零时取下端点。空区间使[求解过程](../../library/p7/Interval.orp)的前置条件失败。可在循环中多次调用，暂不支持一般多变量子模型或外部求解器协议。

`recover` 在主算法中按原决策名返回表达式。入口保留变量在原始模型中的顺序，并核对栈机输出顺序。原题由独立的 `orproof.fixed.v1` 文件给出。两份输入共同决定证明义务。区间最优性、恢复点的可行性和原目标全局最优性分别核验。

### 6.3 对应证明的范围

[Lean 证明](../../library/p7/ExecutionBridge.lean)从实际返回时的栈帧读取上下界、权重与结果，核对返回记录数和调用计数，再从端点比较推出整个区间的最优性。对同一固定输入，原始定型程序和展开后的程序必须各有完整执行，任一认证执行均返回指定答案。执行步数、调用数和栈深按版本单独保留。

递归过程必须声明严格递减且非负的度量。统一入口默认直接执行栈机，保留过程调用，受执行预算约束。仅在指定 `--compare-depth` 时额外展开标量过程，深度可选 1 到 32 层。[旧实验入口](../guides/agent.md#1719-核验扩展程序及展开前后的对应关系)默认对照深度为 8 层。展开图有 2048 个块的预算。触及未展开的调用会中止，不能产生默认答案。过程内允许循环和并行标量更新，暂不支持在辅助过程循环体内直接返回。对应证明从定型控制流开始，文本解析、扩展语法展开和原生 C 编译仍在证明范围之外。
