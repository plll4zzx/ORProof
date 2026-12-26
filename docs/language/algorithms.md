# 算法、状态与动作

> 写作日期：2026-12-25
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

在 `program v1` 之后、过程和主算法之前按依赖顺序声明。形式参数按整数解释。使用 `define` 声明整数表达式，使用 `predicate` 声明布尔表达式。名称必须唯一。声明按表达式展开，适用于整数加减乘、比较和逻辑连接。当前证明策略适合线性整数算术。多份程序共享声明时参见[跨文件数学声明](#67-跨文件数学声明)。

```text
define remaining(demand, used) = demand - used
predicate meets(x, y, d) = d <= x + y
lemma residual(x, y, d) when meets(x, y, d) = remaining(d, x) <= y
lemma spare(x, y, d) when meets(x, y, d) = remaining(d, x) <= y + 1 using residual(x, y, d)
```

`when` 给出证明前提。没有 `when` 时，命题对所有整数参数成立才可通过。`using` 将前面声明的一条引理实例化，作为当前证明的可用前提。可用性不代表该前提对证明必不可少。每个声明的引理都必须独立通过 Lean 审计。自动策略没有闭合目标时，结论保持开放。复杂手写证明仍可通过[受审库入口](../guides/agent.md#1718-复测过程调用和解恢复)提交。

### 6.2 求解与恢复

`solve name = minimize(lo, hi, weight)` 在闭整数区间内最小化 weight × x。`maximize` 通过权重取反转为最小化。两个端点和权重都可以依赖前面的结果。权重为零时取下端点。空区间使[求解过程](../../library/p7/Interval.orp)的前置条件失败。区间求解可以在循环中多次调用。耦合整数模型使用[多变量语法](#64-动态整数子问题)。

`recover` 在主算法中按原决策名返回表达式。入口保留变量在原始模型中的顺序，并核对栈机输出顺序。原题由独立的 `orproof.fixed.v1` 文件给出。两份输入共同决定证明义务。区间最优性、恢复点的可行性和原目标全局最优性分别核验。

### 6.3 对应证明的范围

[Lean 证明](../../library/p7/ExecutionBridge.lean)从实际返回时的栈帧读取上下界、权重与结果，核对返回记录数和调用计数，再从端点比较推出整个区间的最优性。对同一固定输入，原始定型程序和展开后的程序必须各有完整执行，任一认证执行均返回指定答案。执行步数、调用数和栈深按版本单独保留。

递归过程必须声明严格递减且非负的度量。统一入口默认直接执行栈机，保留过程调用，受执行预算约束。仅在指定 `--compare-depth` 时额外展开标量过程，深度可选 1 到 32 层。[旧实验入口](../guides/agent.md#1719-核验扩展程序及展开前后的对应关系)默认对照深度为 8 层。展开图有 2048 个块的预算。触及未展开的调用会中止，不能产生默认答案。过程内允许循环和并行标量更新，暂不支持在辅助过程循环体内直接返回。对应证明从定型控制流开始，文本解析、扩展语法展开和原生 C 编译仍在证明范围之外。

### 6.4 动态整数子问题

在固定整数任务的主算法、分支、循环或递归过程中使用 `solve integer`。每次调用可以读取前面的程序状态，包括已经完成的循环和前一次调用的返回值。下面的[完整程序](../../examples/p7/audit/coupled.orp)在循环结束时得到需求量 9。

```text
  solve integer(left, right)
    minimize(2, 1)
    ge(1, 0, 3)
    ge(0, 1, 0)
    le(1, 0, 31)
    le(0, 1, 31)
    ge(1, 1, demand)
  recover x = left, y = right
```

变量按声明顺序排列，默认取任意整数。第一行目标为 `minimize` 或 `maximize`，每个变量对应一个系数。每条 `ge`、`le`、`eq` 依次写全部系数和右端值，分别表示大于等于、小于等于和等于。系数和右端都可以使用运行时整数表达式。上述最后一行约束要求两个变量之和至少为需求量。

最终一块提供原题和子问题之间的两种映射。

- `recover` 用最终一块的解表达原决策。对任意子问题可行点，映射结果必须满足原变量范围和全部场景约束。
- `project` 用原决策表达一个子问题可行点，按子问题变量顺序书写。按名直接恢复时可自动反推。对任意原题可行点，投影后折算的目标必须至少同样好。
- 目标方向一致时，折算值为子目标加 `offset`。方向相反时，折算值为 `offset` 减子目标。偏移量默认为零。恢复后原题费用必须等于折算值。

在[方向反转示例](../../examples/p7/audit/offset.orp)中，子问题最小化 3(a + b)，原题最大化 3q − 4。令 q = 12 − a − b，得到原目标 32 − 3(a + b)。因此写 `offset(32)` 和 `project(12 - quantity, 0)`。子问题最小值 12 对应原题最大值 20。

[证明生成器](../../orproof/transfer.py)按具体请求生成全称整数命题。Lean 从投影和子问题最优性推出原题界，再用恢复可行性与费用等式得到原题最优解。漏掉上界时，即使当前解碰巧正确，恢复的全称命题仍可能失败。不可行或无界只对该次子问题成立。

**按路径调用。** [调度示例](../../examples/p7/audit/dispatch.orp)从栈取出深度，递归求解，结果存入映射。首次遇到新的调用位置与整数参数组合时，执行停在内部守卫。收到经 Lean 核验的最优点后，前端为该组合生成一个分支，重新执行并核对前缀。相同位置、相同参数在本轮复用该点。跳过的分支不发请求。程序自身的断言失败会中止执行。

嵌套调用只提供局部值。只有主序列中的末次求解可承担双向恢复，前面的独立求解可以提供参数。只使用嵌套调用时，Lean 直接核验具体返回点在固定原题中的最优性。证明覆盖特化后的运行轨迹。每次新请求都需要重跑前缀，目前没有一般的程序族或编译精化结论。

#### 6.4.1 有界状态

在算法或过程内声明容器，名称在程序中唯一。容量沿用向量长度规则，键从零开始，小于容量。初值决定元素类型，存放可能为负的整数时用 `-1` 或 `0 - 0` 初始化。整数存储可通过栈机重放。

Table 6-4-1-1. 容器操作和失败条件

| 声明 | 操作 | 约束 |
| --- | --- | --- |
| `set seen(3)` | `insert seen[i]`、`erase seen[i]`、`has(seen, i)` | 初始为空，越界失败 |
| `map cache(3, -1)` | `put cache[i] = v`、`fetch x = cache[i]`、`erase cache[i]`、`has(cache, i)` | 初值只用于分配，读取缺失键失败 |
| `stack pending(2, 0)` | `push pending = v`、`pop x = pending`、`size(pending)` | 后进先出，空栈取值或满栈写入失败 |

[前端](../../orproof/containers.py)将存储展开为局部向量，用成员标记区分缺键与值恰好等于初值。操作沿用原有检查、断言和更新语义。此处的局部集合与下一节的数学集合分属不同作用域。

#### 6.4.2 多级分解

[三级示例](../../examples/p7/audit/levels.orp)连续声明两层 `model integer`，随后写一个 `solve integer` 和一条 `recover`。前两层仅描述数学模型，只有末层调用求解器。声明中的变量不产生运行时值。各层约束可引用进入整段之前的程序状态。

- 第一层按前述规则与原题连接。`recover` 用第一层变量表达原解。
- 此后每层的 `lift` 按上一层的列顺序给出恢复表达式，`project` 按本层的列顺序给出反向投影。两者均须保持可行性。相邻整数层在两个方向均须满足目标换算等式。
- 例中末层解为 8，提升得到中间解 (4, 0)，再提升得到 8。两次换向的偏移各为 36，第一层再加 −4，原题目标为 20。将两处 36 同时改为 37，合成后的偏移不变，逐层义务仍会失败。

目前支持线性整数模型链。任意分解树、连续变量及一般非线性映射仍待验证。

### 6.5 整数集合、索引与量词

[容量程序](../../examples/p7/audit/quantified.orp)同时使用数学声明和程序语句。以下声明放在 `program v1` 后、过程与算法之前。

```text
set positions(i, n) = 0 <= i and i < n
function twice(i) = 2 * i
relation ordered(i, j) = twice[i] <= twice[j]
lemma monotone(n) = forall i in positions(n), forall j in positions(n), j < i or ordered(i, j)
lemma first(n) when 0 < n = exists i in positions(n) witness 0, twice[i] == 0
```

- `set` 的第一个整数参数是元素，其余参数描述集合。成员资格用布尔式给出。集合可以为空，也可以无限。这里 `positions(n)` 表示从 0 到 n − 1 的整数。
- `function` 返回整数，单参数函数可以写成 `twice[i]` 或 `twice(i)`。程序中也可调用。实际向量下标仍由原有定型器检查。`relation` 返回布尔值。
- `forall` 针对集合中任意元素，`exists` 使用显式的整数见证。见证只能引用已经在作用域内的名称。Lean 同时核验见证属于集合和结论成立。删去 `first` 的非空前提后，n 为 0 时没有合法见证。
- 量词可在引理结论开头依次嵌套。内层可引用外层索引。尾部 `using` 可把先前的引理实例化到这些索引上。声明按顺序解析，重复声明、索引遮蔽和未绑定引用会失败。

整数参数默认全称量化。数学声明展开为定型表达式，生成的证明只用内部绑定名。当前策略面向整数线性算术。全称量词不通过枚举集合来证明。存在量词仍需提交见证，尚未覆盖任意类型的集合、高阶函数或一般量词消去。

### 6.6 全输入程序族证明

使用 `prove` 并传入问题、族契约和分析声明。程序里的数学引理先独立核验，失败时保留开放状态。定义可用于不变量、守卫和更新。通过的引理不自动加入每个循环证明的前提。程序族结论仍需由[后端](../../orproof/family.py)从定型程序和契约独立推出。

Table 6-6-1. 自动核验的适用范围

| 路径 | 结构和输入 | 核验内容 |
| --- | --- | --- |
| `paths` | 离线、单整数决策、一个主循环，含分支和有限选择 | 初值、不变量保持、非负及严格递减、进展、出口可行性和最优性。按全部启用动作合成路径定理 |
| `composition` | 单整数决策、离线全动作最优性，含嵌套循环、递归或区间求解 | 过程与循环契约、终止、最优性、步数界及[执行对应](#68-组合程序族与执行对应) |
| `vector_fold` | 等长整数向量，按游标单遍遍历，支持的可行性或最优性契约 | 前缀归纳、直接执行、步数界、定型栈机对应和对任意合法执行轨迹的保证 |
| `loop` 和 `reviewed_vector` | 原有标量循环规则，或显式提交受审向量引理库 | 保留原规则的适用条件与证明范围 |

向量程序的 `stackFamily` 证明每个合法输入上的结构对应，`stackGuarantee` 以合法起始状态和执行轨迹为前提。标量路径定理基于生成的路径树。文本到定型程序的翻译仍属信任范围。以上结论不涵盖原生编译、任意递归或嵌套循环的通用对应证明。

### 6.7 跨文件数学声明

在 `program v1` 后、首条声明或过程前写 `import math Batch`。它会读取同目录的 [Batch.orp](../../examples/p7/audit/Batch.orp)。数学文件以 `math v1` 开头，可以先导入其他数学文件，再按顺序给出定义和引理。下面的 `space` 与 `grows` 来自 [Pairs.orp](../../examples/p7/audit/Pairs.orp)。

```text
math v1
import math Pairs
lemma extra(n) when 0 <= n = n + 2 <= space[n + 1] using grows(n)
```

导入名为单个标识符，后缀自动补为 `.orp`。模块只能包含数学声明。每个模块只能引用自己的先前声明和已导入的声明。多条路径到达同一文件时只载入一次。导入环、同名声明、缺失文件、符号链接和路径表达式都会被拒绝。入口和依赖共享 1 MiB 与 65536 个词法单元的上限，导入链最多 64 层。

[模块加载器](../../orproof/modules.py)把每个依赖的原文、摘要及导入边写入 `ir.json`。引理反馈保留文件、行号、导入链和数学依赖。修改依赖后必须生成新修订。即使只改注释，旧回执也不能证明新修订。声明变化和文件变化分别查看 `declaration_changes` 与 `changed`。

### 6.8 组合程序族与执行对应

[组合程序](../../examples/p7/audit/batches.orp)由外层循环确定剩余容量，在非空区间上选择批量上限，递归计算可容纳的数量，再用内层循环更新用量。用同一个[原问题](../../examples/step_capacity.json)也可以核验[另一份算法](../../examples/p7/audit/increments.orp)。二者都依赖第 6.7 节的数学模块。

[组合入口](../../orproof/composition.py)把过程入口和循环头作为归纳位置。每条 `requires` 义务检查在实际守卫和此前调用的后置条件下能否满足下一次调用的前提。`cut` 义务另查返回、断言、下降和剩余步数。Z3 搜索仿射步数界，Lean 核验完整契约。区间求解还需由端点比较推出相对区间内任意整数的最优性。外部 `solve integer` 的特化证书仍只支持固定任务。

Table 6-8-1. 三层执行证据

| 核验对象 | 核验结论 | 范围 |
| --- | --- | --- |
| `sourceTranslation`、`translation` | [独立解码](../../library/p7/ScalarSource.lean)的结构化程序、定型结构键与导出的栈指令一致 | 数学展开及语法降级后的程序 |
| `segments`、`executionFamily` | [Lean 参考执行器](../../library/p7/ScalarExecution.lean)与程序族语义的返回值及步数双向对应，深度充分时计算稳定 | 每个合法输入、全部允许动作 |
| `stack0`、`matches0`、`instanceTranslation` | 检查实际指令、事件、动作覆盖、答案与事件数 | 仅指定 `--data` 的实例 |

词法解析、数学展开、类型与契约提取、Lean 数据解码仍需信任。全输入结论限于支持的整数指令和可证仿射步数界，不覆盖 Python 或原生二进制的全域实现。运行记录与程序族结论分列，见[命令行复核](../guides/agent.md#1725-复核数学模块和组合程序族)。

### 6.9 稀疏线性与整数证书

[稀疏入口](../../orproof/sparse.py)接收 `orproof.sparse.v1`。`domain` 取 `LP` 或 `IP`，分别表示有理数和纯整数变量。`columns` 为 1 至 1000000 的变量数，实际可核验规模还受输入、时间和内存限制。`rows` 至少有一行，每行表示左侧不大于零。`objective` 为待最小化的一行。每行只写非零项 `[列号, 整数系数]`，列号不得重复。零列代表常数，变量列从 1 开始，符号不限。

`certificate` 取 `null` 时由 Z3 提议，也可直接给出证书对象。除不可行证书外均需提供 `point = [d, x₁, …, xₙ]` 和目标分子 `value`，实际坐标为各分子除以正整数 d，整数模型要求 d 等于 1。所有证书数值均为整数。

Table 6-9-1. 证书字段与 Lean 结论

| `status` | 附加字段 | 结论 |
| --- | --- | --- |
| `feasible` | 无 | 给定点可行且目标分子正确 |
| `optimal` | `weights`、`factor`、`bound`，整数模型另需 `lower` | 可行点达到全局下界 |
| `stopped` | 与最优证书相同 | 当前上下界有严格间隙，未核验停止原因 |
| `infeasible` | 仅需 `weights`、`bound` 和状态 | 约束的非负组合推出正数不大于零 |
| `unbounded` | `ray` | 方向的零列为零，沿任意非负整数步保持可行，每步目标分子至少减少 1 |

记约束行向量为 Aᵢ，目标为 c。`weights` 逐行给出非负整数 wᵢ。[通用引理](../../library/p7/SparseDual.lean)核对 k c + Σ wᵢ Aᵢ = b e₀，其中 k 为正数 `factor`，b 为 `bound`，e₀ 为常数列单位向量。于是目标至少为 b/k。整数模型可用满足 k(z − 1) < b 的整数 z 作为 `lower`。不可行证明去掉目标项并要求 b 为正。整数不可行若必须分支才能证明，当前线性组合可能无法给出证书。

[复核示例](../guides/agent.md#1726-稀疏模型与增量重验)分别保存原模型和投影。两者之间的映射、整数解恢复及原生求解器行为都需要另证。

### 6.10 参数化对象与结构化证明

[对象示例](../../examples/p7/construction/Objects.orp)用两个类型参数声明一对值。`Pair(a,b)` 构造对象，`left(p)` 和 `right(p)` 读取字段。`flip` 可以改变两个字段的类型顺序。下例无需假定元素是整数。

```text
math v1
object Pair[A,B] (left:A, right:B)
def flip[A,B] (p:Pair[A,B]) : Pair[B,A] = Pair(right(p),left(p))
theorem restore[A,B] (p:Pair[A,B]) = flip(flip(p)) == p by
  rfl
```

类型参数由调用实参推断。支持 `Int`、`Nat`、`Bool`、`Prop`、`List[T]`、`Option[T]`、`Prod[A,B]`、`Fn[A,B]` 和 `Set[T]`。集合解释为从元素到命题的谓词，`member(x,s)` 解释为 `s(x)`。`true` 和 `false` 表示命题，`btrue` 和 `bfalse` 表示布尔值。函数参数可直接应用。对象名、字段函数与声明共享可见的数学名称空间。类型不匹配会在 Lean 核验时被拒绝。新类型可用于数学声明、证明项和[对象状态程序](#612-对象状态与执行对应)。原整数栈机的存储类型保持不变。

[自然数递归和归纳](../../examples/p7/construction/Reasoning.orp)使用 `foldNat(n,初值,序号,累积量,更新式)`。在定义返回类型中，从初值出发依次处理 0 至 n−1。下例展开定义，再在后继分支中使用归纳假设。

```text
def repeat(n:Nat) : Nat = foldNat(n,0,i,acc,succ(acc))
theorem same(n:Nat) = repeat(n) == n by
  unfold repeat
  induct n
    zero
      rfl
    succ k ih
      simplify ih
```

Table 6-10-1. 证明步骤与义务。

| 写法 | 用途 |
| --- | --- |
| `when P` | 写在定理参数之后，证明中使用 `premise` 表示前提 |
| `have h = law(x)` | 实例化先前定理，有前提时可追加 `given premise` 或已证名称 |
| `have h : P by` | 缩进书写中间结论的证明，结束后才可使用 `h` |
| `rewrite h`、`backward h` | 用等式正向、反向改写目标 |
| `intro h`、`apply law(x)`、`exact h` | 引入假设、应用定理、交付证明 |
| `cases P`、`constructor` | 按命题分情况或拆分构造目标，使用同级 `branch` 及其缩进步骤 |
| `unfold f`、`simp`、`simplify h` | 展开定义、化简或带局部假设化简 |
| `rfl`、`assumption`、`omega`、`ac_rfl`、`decide` | 使用定义相等、已有假设、整数算术、结合交换律或可判定计算 |

[翻译器](../../orproof/construction.py)只接受上述受限结构，使用生成的标识符，不能嵌入任意 Lean 命令。`theorem` 要显式给出证明，原有 `lemma` 沿用原自动算术入口。引理必须先声明，跨文件可见性遵循第 6.7 节。研究者决定使用哪些引理、如何分解目标及怎样做归纳。

以下示例可存为与 `Objects.orp` 同目录的 `Maps.orp`，再用 `python -B -m orproof lemmas --program Maps.orp` 核验。两个函数分别变换左右字段，输入和输出类型都可不同。第一个分支应用本文件的定理，第二个分支复用导入的 `restore`。

```text
math v1
import math Objects
def transform[A,B,C,D] (p:Pair[A,B],f:Fn[A,C],g:Fn[B,D]) : Pair[C,D] = Pair(f(left(p)),g(right(p)))
theorem commuteMap[A,B,C,D] (p:Pair[A,B],f:Fn[A,C],g:Fn[B,D]) = flip(transform(p,f,g)) == transform(flip(p),g,f) by
  rfl
theorem both[A,B,C,D] (p:Pair[A,B],f:Fn[A,C],g:Fn[B,D]) = flip(transform(p,f,g)) == transform(flip(p),g,f) and flip(flip(p)) == p by
  constructor
  branch
    apply commuteMap(p,f,g)
  branch
    exact restore(p)
```

### 6.11 程序契约引用定理

在数学声明之后、程序过程之前添加证明注释。`prove Product using rotate(a,b,c)` 将[重排定理](../../examples/p7/construction/Facts.orp)实例化到 [Product 过程](../../examples/p7/construction/Pack.orp)的三个入口参数。它返回 `a * b * c`，契约要求 `c * (b * a)`。该定理的证明两次实例化 `commute`，而 `commute` 依赖对象上的面积等式。程序用这个过程计算价格，再按容量选取件数。

```text
program v1
import math Facts
prove Product using rotate(a,b,c)
procedure Product(a: Int, b: Int, c: Int) -> Int
  ensures result == c * (b * a)
  return a * b * c
```

`prove entry using ...` 指定算法入口。`prove entry loop 1 using ...` 指定主程序中按源码顺序的第一个循环头，也可用过程名代替 `entry`。可以逐行列出多个引用。定理有前提时，Lean 必须先从相应契约上下文推出前提。失败时不得将结论当作假设。数学阶段通过后，组合程序后端在本轮证明中再次生成相关声明和宿主检查。核对 `feedback.json` 中程序分段到 `math.` 节点的边以及全输入证明结果。参见[复核命令](../guides/agent.md#1735-复核自定义定理和程序契约)。

### 6.12 对象状态与执行对应

在 `math v1` 模块中，`machine` 以声明过的对象类型为返回类型。`state` 绑定初始对象，随后每条 `update` 修改一个字段，下一条使用更新后的对象。未更新的字段沿用旧值。最后一个状态就是返回值。可用构造器重建嵌套字段，或将另一个状态程序的结果作为初值。参见[缓冲区定义](../../examples/p7/construction/Buffer.orp)。

```text
object Buffer[T] (items:List[T], count:Int)
machine push[T] (x:T, b:Buffer[T]) : Buffer[T]
  state s = b
  update items = cons(x,items(s))
  update count = count(s) + 1
```

`observe total() : Int = count(sample())` 声明无参数、无类型变量的整数输出。`lemmas` 核验声明，`evaluate` 还会执行所有可见模块中的观测并证明输出等式。参见[复核命令](../guides/agent.md#1736-复核对象状态与执行对应)。`program v1` 可在 `prove ... using` 中使用对象值，示例见 [StatePack.orp](../../examples/p7/construction/StatePack.orp)。对象值只作为该标量程序的证明参数，未增加栈机槽位类型。

### 6.13 列表递归与结构归纳

`nil()` 构造空表，元素类型从上下文推断。`foldList(xs,base,x,acc,step)` 先递归处理尾表，再以尾表结果作为 `acc` 计算 `step`。`foldLeft` 使用相同的参数顺序，按输入顺序更新累积量。两者均写在定义或观测的等号后。空表返回 `base`。

`inductList xs` 包含 `nil` 和 `cons x rest ih` 两个分支。`generalizing s` 使归纳假设对任意初态成立，多个参数用逗号分隔，`induct` 也接受此选项。`specialize ih(move(s,n))` 把归纳假设用于下一状态。`change` 只能换成按定义化简后相同的目标。

下面的程序用嵌套对象表示两个仓位。将代码存为 `Stock.orp` 后运行 `python -B -m orproof evaluate --program Stock.orp`。对任意整数调拨量，单次移动保持总量，归纳证明将结论扩展到任意有限调拨序列。

```text
math v1
object Bin[T] (label:T, qty:Int)
object Stock[T] (origin:Bin[T], target:Bin[T])
machine move[T] (s:Stock[T], n:Int) : Stock[T]
  state p = s
  update origin = Bin(label(origin(p)),qty(origin(p)) - n)
  update target = Bin(label(target(p)),qty(target(p)) + n)
def total[T] (s:Stock[T]) : Int = qty(origin(s)) + qty(target(s))
theorem conserved[T] (s:Stock[T], n:Int) = total(move(s,n)) == total(s) by
  change (qty(origin(s)) - n) + (qty(target(s)) + n) == qty(origin(s)) + qty(target(s))
  omega
def route[T] (xs:List[Int], s:Stock[T]) : Stock[T] = foldLeft(xs,s,x,acc,move(acc,x))
theorem routeTotal[T] (xs:List[Int], s:Stock[T]) = total(route(xs,s)) == total(s) by
  inductList xs generalizing s
    nil
      rfl
    cons n rest ih
      change total(route(rest,move(s,n))) == total(s)
      specialize ih(move(s,n))
      rewrite ih
      exact conserved(s,n)
def finish() : Stock[Int] = route(cons(4,cons(3,nil())),Stock(Bin(1,10),Bin(2,1)))
observe remaining() : Int = qty(origin(finish()))
observe received() : Int = qty(target(finish()))
```

示例输出为 3 和 8。若仅把收货数量改成 `qty(target(p)) + n + 1`，`conserved` 的 `change` 失败，`routeTotal` 受阻。总量守恒允许负库存。若需要可行性保证，还需表达每步可用库存及相应前提。

### 6.14 任意调拨前缀的库存保证

在上一节的 `Stock.orp` 末尾追加下列代码。把计划拆成已执行的 `xs` 和待执行的 `ys`，调拨量用自然数表示。如果两段合计不超过初始库存，则执行任意前缀后发货仓库存非负。`amount` 显式指定折叠元素为自然数、转入库存计算时为整数。

```text
def amount(n:Nat) : Int = n
def shipped(xs:List[Nat]) : Int = foldList(xs,0,x,acc,amount(x) + acc)
def ship[T] (xs:List[Nat], s:Stock[T]) : Stock[T] = foldLeft(xs,s,x,acc,move(acc,amount(x)))
def join(xs:List[Nat], ys:List[Nat]) : List[Nat] = foldList(xs,ys,x,acc,cons(x,acc))
theorem nonneg(xs:List[Nat]) = 0 <= shipped(xs) by
  inductList xs
    nil
      decide
    cons n rest ih
      change 0 <= amount(n) + shipped(rest)
      unfold amount
      omega
theorem available[T] (xs:List[Nat], ys:List[Nat], s:Stock[T]) when shipped(join(xs,ys)) <= qty(origin(s)) = 0 <= qty(origin(ship(xs,s))) by
  inductList xs generalizing s
    nil
      change 0 <= qty(origin(s))
      have bound : shipped(ys) <= qty(origin(s)) by
        exact premise
      have tail = nonneg(ys)
      omega
    cons n rest ih
      change 0 <= qty(origin(ship(rest,move(s,amount(n)))))
      specialize ih(move(s,amount(n)))
      apply ih
      change shipped(join(rest,ys)) <= qty(origin(s)) - amount(n)
      have bound : amount(n) + shipped(join(rest,ys)) <= qty(origin(s)) by
        exact premise
      omega
observe afterFirst() : Int = qty(origin(ship(cons(4,nil()),Stock(Bin(1,10),Bin(2,1)))))
```

`available` 对任意初态成立。空前缀分支用剩余调拨量非负推出初始库存非负。非空分支先移动第一笔，再把归纳假设用于新库存，剩余计划的前提由原计划总量约束推出。样例第一笔后库存为 6。若把前提放宽到允许多发 1 个单位，初始库存 0、首笔 1 且无后续调拨时结论为假。

### 6.15 外部对象与结构化输出

在 `math v1` 的 [evaluate 入口](../guides/agent.md#1737-外部对象与结构化输出)中，`input` 按声明名从一个 JSON 对象取值。`emit` 求出指定类型的值并核验整个值的等式。两者都使用空参数表，必须给出具体类型。原有 `observe` 仍只接收闭合整数表达式。

```text
math v1
import math Stock
input initial() : Stock[Int]
input requests() : List[Nat]
emit before() : Stock[Int] = initial()
emit orders() : List[Nat] = requests()
emit moved() : Stock[Int] = move(initial(),4)
```

输入和输出支持 `Int`、`Nat`、`Bool`、列表及由这些类型组成的参数化记录。字段必须完整且唯一，不接受额外字段。布尔值与整数严格区分。负请求在解码时失败，库存字段为整数，库存非负仍需单独的契约。函数、命题和任意用户提供的序列化代码不进入数据接口。

系统按声明生成 Lean 字面量。输出经类型检查后重新构造字面量，Lean 核验它与对应表达式按定义相等。输入原始字节的摘要、解码值、声明与导入共同决定修订身份。仅改变 JSON 空白也会使旧实例回执失效。JSON 解码和表达式翻译仍依赖宿主实现。

### 6.16 条件表达式与整单发货

`chooseWhen(condition, yes, no)` 按可判定命题选择同类型的两个表达式之一。Lean 检查条件和两个分支的类型。`split` 在证明中拆分条件目标，各个 `branch` 分别处理真、假两种情形。以下片段来自[整单发货模块](../../examples/p7/construction/Dispatch.orp)。

```text
def units(n:Nat) : Int = n
def dispatch[T] (s:Stock[T], n:Nat) : Stock[T] = chooseWhen(units(n) <= qty(origin(s)),move(s,units(n)),s)
def process[T] (xs:List[Nat], s:Stock[T]) : Stock[T] = foldLeft(xs,s,x,acc,dispatch(acc,x))
```

每次折叠消耗一笔请求，拒绝发货也继续处理下一笔。有限列表的结构递归保证终止。`filled` 和 `declined` 约束单笔行为，`labels` 检查标签，`safePrefix` 与 `totalPrefix` 分别证明从非负库存开始的任意前缀仍安全、任意初始库存的总量守恒。无需假定全部需求之和不超过库存。

`specification` 用反向判断与直接构造的完整记录给出独立单步规格。`matches` 通过列表归纳把单步对应推广到整个序列。规格与实现共用 `foldLeft`，尚未独立验证折叠本身的翻译。此处只涉及纯表达式，动态求解动作另行验证。

### 6.17 在折叠中求解有界整数

[拆单示例](../../examples/p7/construction/Split.orp)允许每笔按运力部分发货。输入和第 6.16 节一样时，整单策略的第三笔被拒绝，拆单策略可以发出余下的 3 个单位。两个策略的单步规格不同。

```text
solveFold result() : Stock[Int] = maximizeBelow(requests,initial,limits,applyAmount,direct)
```

在 `evaluate` 中可声明一次 `solveFold`。五个参数按顺序是外部列表名、闭合初态名、上界函数、更新函数和参考函数。设状态类型为 $S$，元素类型为 $A$。上界函数接收状态与元素，返回非空的非负整数列表。更新函数接收同一状态、元素和整数决策，返回新状态。参考函数从状态与元素直接得到预期新状态。后续数学声明引用 `result()` 时使用参考折叠的定义。

对每个元素，执行器先核对当前位置、已处理前缀、当前状态和全部上界。设上界为 $b_1,\ldots,b_k$，目标是最大化满足 $0\le x\le b_j$ 对所有 $j$ 成立的整数 $x$。任一上界为零时直接取零，仍执行并核验用户的更新函数。其他情形按当前状态构造请求，只有最优证书通过 Lean 核验后才计算下一状态。每一步都要与参考函数和参考前缀的完整状态按定义相等。最后将实际状态与完整参考折叠核对。

量词范围分开记录。[数学模块](../../examples/p7/construction/Partial.orp)用任意库存、需求和运力证明最小值决策可行且支配所有可行发货量，并由结构归纳得到任意前缀的安全和总量守恒。求解轨迹只证明本次输入与直接实现对应。运行时、JSON 解码和源码翻译仍有信任假设。当前仅支持单个有界整数，未处理一般多变量模型或跨期收益最优性。

### 6.18 将函数作为参数传递

在数学表达式中，已声明且有参数的函数可以直接按名称传递。写 `positive` 传递函数，写 `positive(x)` 对元素求值。Lean 检查参数类型。依赖记录包含函数的定义，重验时可识别传入函数的变化。

```text
def positive(x:Int) : Bool = chooseWhen(0 < x,btrue,bfalse)
emit first() : List[Int] = firstMatch(values(),positive)
emit selected() : List[Int] = eligible(values(),positive)
emit pending() : Pending[Int] = enqueueAll(eligible(values(),positive),Pending(nil(),capacity()))
```

[选择模块](../../examples/p7/construction/Select.orp)使用布尔函数筛选列表。`firstMatch` 用空列表或单元素列表表示查找结果。`firstFiltered` 对任意列表和布尔函数证明先过滤后取首项与直接查找相等。`admit` 在仍有空位时将元素压到表头，满时保留原状态。`bounded` 证明已存元素数与剩余容量之和不变。此策略允许满时跳过元素，后续需要完整遍历的搜索栈必须单独处理容量不足。

### 6.19 递归类型与结构归纳

[树模块](../../examples/p7/construction/Tree.orp)声明元素类型为 `T` 的树。构造子名在模块中唯一。至少有一个构造子不递归。`Self` 只能独占一个字段，当前不支持容器内嵌递归或相互递归。

```text
inductive Tree[T]
  empty()
  node(T,Self,Self)
def preorder[T] (t:Tree[T]) : List[T] = foldData Tree t
  empty() = nil()
  node(v,l,r) = cons(v,concatList(l,r))
```

每个分支按声明顺序出现一次。`foldData` 只对子结构递归，节点分支收到的 `l` 和 `r` 是左右子树的遍历结果。`matchData` 将两棵子树原样交给分支。`matchList` 按空列表和表头加表尾分支。定义体不能通过自身名称递归调用。

[显式栈](../../examples/p7/construction/Traversal.orp)把左子树放在栈顶，右子树紧随其后。每次取出一个构造子，空树也占一步。`inductData t Tree generalizing rest,acc` 允许处理右子树时换用处理左子树后的累积值。节点分支先绑定三个字段，再按递归字段顺序绑定两个归纳假设。`stackOrder` 证明处理完一棵树后原有栈尾保持不变，访问记录恰好追加这棵树的先序序列。

[限容遍历](../../examples/p7/construction/StackBound.orp)将空树的栈位需求定为 1。若左右子树各需要 $l$ 和 $r$ 个位置，则父节点的充分容量为 $\max(l+1,r)$。先处理左子树时右子树占用一个位置，处理右子树时左子树已出栈。`complete` 把这两个阶段的归纳结论依次用于同一栈尾。`bounded` 则只要求初态满足容量上限，即使遍历未完成也成立。

### 6.20 量词与变换保证

`forEvery(T,y,P)` 对类型 `T` 的每个值检查命题 `P`。定义域可用类型参数、已声明的无参数对象或单参数类型，如 `List[T]`。新变量 `y` 只在命题中有效，不能遮蔽已有名称。证明时用 `intro` 引入任意候选，用 `specialize` 将已有的全称假设用于具体值。

[原模型](../../examples/p7/construction/Tariff.orp)以自然数表示运量、上界和费用。正运量才收启运费。[编码](../../examples/p7/construction/Charge.orp)用自然数 $y$ 表示是否启运，并要求 $y\le 1$ 和 $y\le x\le Uy$。`forward` 和 `forwardValue` 分别证明编码可行和费用相同。`recover` 对任意编码可行解证明原解可行且费用保持。`transfer` 和 `reflect` 分别从编码最优解恢复原最优解、从原最优解构造编码最优解。调用者须另行给出候选可行性。

[通用保证](../../examples/p7/construction/Guarantees.orp)对任意类型的候选、可行谓词和自然数目标成立。给定有效下界 $L$ 和可行候选 $x$，若 $f(x)=L$，则候选最优。若 $f(x)\le L+e$，则相对任意可行解的加性误差不超过 $e$。若整数 $a\ge1$ 且 $f(x)\le La$，则相对任意可行解满足因子 $a$ 的乘性保证。全程无除法。

### 6.21 取整与路径比较

[覆盖模型](../../examples/p7/construction/Rounding.orp)最小化自然数件数 $x$，每件覆盖两单位，需求为 $n$。原约束为 $2x\ge n$。松弛允许半件，用整数 $y$ 计半件数。原解映为 $y=2x$。松弛最优解为 $y=n$。恢复算法保证 $n\le 2x\le n+1$。整数性排除了任何更小的可行整数解。当 $n\ge2$ 时还有 $2(2x)\le3n$。需求为 1 时该界不成立。

[分数因子](../../examples/p7/construction/Guarantees.orp)用分子 $a$、分母 $b$ 表示，要求 $a\ge b>0$。若可行解满足 $bf(x)\le aL$ 且 $L$ 是已证下界，则对每个可行解 $z$ 都有 $bf(x)\le af(z)$。

`separate old as headBound,tailBound` 将局部合取证明拆为两个新名称，保留原证明。[候选选择](../../examples/p7/construction/Pick.orp)用该操作从列表归纳假设中提取表尾比较结论。选择器从可行初始解出发，遇到可行且费用不高于当前值的候选时更新。它只比较给定列表。

[路径证书](../../examples/p7/construction/Paths.orp)允许任意顶点类型，费用为自然数。每条合法边的缺失计数为零，路径必须具有零缺失总数。若每条合法边都满足 $d(v)\le d(u)+w(u,v)$，则从 $s$ 到 $t$ 的任何可行路径费用 $c$ 均满足 $d(t)\le d(s)+c$。当候选可行且达到等号时，即使存在未列入候选池的路径，仍能证明全局最短。这里比较的是至少走一条边的路径。

### 6.22 匿名函数与搜索

`lambdaOf(T,x,body)` 构造定义域为 `T` 的函数。参数 `x` 只在函数体中有效。折叠分支返回函数时，可以等到已有部分结果后再决定是否调用它。`disjoin h` 对局部析取证明分类。两个子块依次为 `inl` 与 `inr`，各自绑定一个仅在本块有效的证明名。

[搜索树](../../examples/p7/construction/SearchTree.orp)先将每个子树折叠为改进当前可行解的函数。当当前费用不高于子树下界时，直接返回当前解。否则先调用左子树，再将新解交给右子树。`achieved` 证明结果费用等于初值与全部叶子费用的最小值。`safe` 证明可行性。`globalBest` 还要求每个原问题可行候选都在树中。叶子计数仅统计实际调用的候选比较，不包括构建函数和完整核对下界的工作。

[排程表](../../examples/p7/construction/Spacing.orp)从后向前计算每个后缀的两个状态，分别表示当前位置可选或因前一项被选而锁定。两种方案收益相同时优先选择当前项。`agreement` 比较递归枚举和表格的两种状态。`upper` 证明任何动作序列按冲突时跳过的规则执行都不会超过表值。`attainable` 验证构造出的选择能达到表值。`formed` 独立证明返回序列与输入等长且没有相邻选择。

### 6.23 松弛下界与在线比较

[三站覆盖模型](../../examples/p7/construction/Facility.orp)有三个等价站点，每对站点之间有一个客户，至少要开放这对站点中的一个。原始决策为 0 或 1。半单位松弛允许 0、1、2，分别表示关闭、开放一半和完全开放。将三项覆盖约束相加得到下界 3 个半单位，三个站点各开一半达到下界。逐站调用覆盖例的 `rounded` 函数恢复，得到的原解满足因子 2 保证。原解费用以半单位计必为偶数，故至少为 4。开启其中两个站点达到这个更强的界。

[在线库存模型](../../examples/p7/construction/Online.orp)只有一件商品，每笔需求一件，正整数收益不超过已知上限 $M$。线上规则取首笔，空序列收益为零。`future` 证明首笔之后追加任意请求不影响选择。离线比较对象可放弃交易或选择任意一笔。`attainable` 和 `dominates` 证明最大值可取到且支配其他选择。`competitive` 证明离线收益不超过首笔收益的 $M$ 倍。该结论只覆盖单件库存。执行器仍读取整个实例，未验证数据流权限隔离。

### 6.24 开通数量与费用下界

[开通费用](../../examples/p7/construction/Support.orp)对任意候选列表证明费用下界。令第 $i$ 项的费用为 $p_i$，开通标志为 $y_i$，阈值为自然数 $k$。记 $N$ 为开通项数，$C$ 为已开通项总费用。对所有候选求和得到补偿量 $D$，其中包含未开通的候选。

$$
D=\sum_i \max(0,k-p_i),\qquad kN\le C+D.
$$

列表归纳分别考虑开通与关闭，再用自然数归纳证明乘以 $k$ 保持顺序。若要求 $N\ge m$，则 $C\ge km-D$。已知可行费用 $B$ 满足 $B+D<km$ 时，不比该解贵的方案至多开通 $m-1$ 项。

[公开示例](../../examples/p7/construction/SupportRun.orp)以分计费。代入 $k=815840$、$D=36160$、$m=10$ 得到费用下界 $8122240$ 分。该值高于可行费用 $7362379$ 分。去掉补偿量对应的前提或把预算提高到下界，原排除证明不再通过。此结论不排除开通九项或更少时存在更优解。参见[实际候选核对](../guides/agent.md#1754-逐行核对公开候选与开通费用)。
