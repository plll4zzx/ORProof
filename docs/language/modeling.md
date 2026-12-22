# 优化问题与建模变换

> 写作日期：2026-12-20
>
> 范围：结构化问题、实例绑定、精确重构、松弛及原解恢复。

## 1. 先固定原问题

`orproof.problem.v1` 把参数和决策分开。参数由调用方绑定，决策由算法产生。输入违反适用条件时，报告输入不适用。合法输入上没有可行决策时，才有资格讨论不可行证明。

Table 1-1-1. 以[背包声明](../../examples/knapsack.json)为例核对字段。

| 字段 | 解释 | 示例检查 |
| --- | --- | --- |
| `params`、`assumptions` | 参数类型与输入假设 | 件数与重量、价值向量长度一致 |
| `decisions` | 名称、形状、取值域 | 每件物品取零或一 |
| `constraints` | 所有必须同时成立的条件 | 已选物品重量不超过容量 |
| `direction`、`objective` | 按原方向评价完整决策 | 最大化总价值，保留负价值及目标常数 |

用[独立契约](guarantees.md)说明需要证明的性质。相同最优值并不说明两个模型等价，例如删除一条不改变最佳点的约束可能增加其他可行点。

## 2. 每次变换声明传递方向

对最小化原问题 $P$ 和松弛 $Q$，设 $f_P,f_Q$ 为费用，$u$ 为保序的费用换算。要从 $Q$ 的下界 $L$ 得到 $P$ 的下界 $u(L)$，须为每个原可行 $x$ 找到可行 $y$，满足 $u(f_Q(y))\le f_P(x)$。最大化对称地回传上界。换方向时先证明归一化关系。

- **精确重构**要分别核对投影、恢复和目标关系。允许多个编码表示同一个决策。
- **单向松弛**可以提供界。要提交原解，还需恢复算法和原约束复验。
- **近似恢复**逐段记录费用损失。加上常数通常会改变乘法比率，不能直接复用原系数。

下面的命令只列出变换产生的义务。在仓库根目录运行。

```powershell
python -B -m frontends.transform examples/transform/problem.json --data examples/transform/data.json --plan examples/transform/chain.json --goal optimal --emit obligations
```

## 3. 判断模型是否回答原问题

检查条款覆盖、单位、方向、目标顺序和决策解码，再检查数学证据。[排程案例](../examples/production.md)说明为什么总产量相同仍可能违反交期。[变换链记录](../legacy/p4/transform.md)给出费用偏移和多段重放的完整示例。

## 4. 有界整数与固定决策

[最小化例](../../examples/semantics/production.json)、[新增情景](../../examples/semantics/expanded.json)和[最大化例](../../examples/semantics/knapsack.json)共用 `orproof.fixed.v1`。这是可独立核对的输入子集，复用 `Problem`、`Instance` 和 `Contract`。声明顺序决定向量列序。

Table 4-1-1. 固定决策输入的必填字段。

| 字段 | 允许的内容 | 数学含义 |
| --- | --- | --- |
| `schema`、`unit` | 版本名及单位标识 | 目标按声明单位核价，禁止隐式换算 |
| `variables` | 1 至 12 个 `name, lo, hi` 记录 | 有界整数，左右端点都可取 |
| `scenarios` | 1 至 64 个 `name, rows` 记录 | 事先声明的有限情景集 |
| `rows` | 每情景 1 至 64 个 `rule, coefficients, sense, rhs` 记录 | `le` 表示不大于，`ge` 表示不小于 |
| `objective`、`constant`、`direction` | 系数向量、整数常数与 `minimize` 或 `maximize` | 所有情景共享目标，保留原偏好 |
| `quantifier`、`coverage` | 仅 `fixed_all` 和 `complete` | 同一决策覆盖清单中的全部情景 |
| `guarantee` | `optimal` 或 `feasible` | 由宿主决定最优性或可行性要求 |

文件为至多 64 KiB 的 ASCII JSON。标识符匹配 `[A-Za-z_][A-Za-z0-9_]{0,47}`。变量名、情景名、同一情景内的规则名各自唯一。拒绝重复键、未知字段、布尔数值和小数。整数绝对值不超过 $10^{12}$。每个向量恰好每变量一项。盒内点数最多 4096，乘以全部规则行数不超过 65536。这些是输入预算，内核超时仍按未解报告。

对任意决策 $x$，目标为 $c^\top x+b$。可行条件是属于变量盒且满足每个情景中的每一行。`complete` 约束的是声明清单内的检查，业务方仍需确认清单本身是否完整。每条约束保留 JSON 路径和情景名，转换 `ge` 时交换比较两侧。参见[对应检查](../detailed-design.md#56-固定决策的对应检查)。

## 5. 仿射变换声明

[等价重构](../../examples/semantics/complement.json)和[单向松弛](../../examples/semantics/relax.json)采用 `orproof.fixed-map.v1`。输入是至多 64 KiB 的 ASCII JSON，适用于第 4 节的有界整数任务。所有字段必填。计划声明表示变化，宿主保留原契约、原始情景清单及采用条件。

Table 5-1-1. 仿射映射的字段和拒绝条件。

| 字段 | 含义 | 拒绝条件 |
| --- | --- | --- |
| `schema`、`variables` | 版本及目标变量顺序、名称与闭区间 | 版本错误、重名、空域或超出第 4 节预算 |
| `encode` | 每个目标变量一行，按原变量顺序填写 `coefficients` 与 `offset` | 维数不符、原决策无法往返、原可行点无合法像 |
| `decode` | 每个原变量一行，列序取目标顺序 | 系数与坐标偏移必须是绝对值不超过 $10^{12}$ 的整数 |
| `unit`、`direction` | 目标模型计价单位和优化方向 | 未声明单位或方向无效 |
| `scale`、`offset` | 归一化的原费用等于目标费用乘比例再加偏移 | 比例须为不超过 $10^{12}$ 的正整数，整除和偏移须精确 |
| `dropped` | 按 `[情景名, 规则名]` 列出松弛行，空数组表示要求双向重构 | 拒绝重复、未知或删光所有规则。只要非空就不给出通用恢复规则 |

当某一情景的全部行被删除，目标省略该情景，`clauses` 仍保留每条原规则及其处理方式。精确重构可以改变目标方向和费用单位，`kind` 为 `exact`。已有变换链接口的 `equivalent` 标签只用于方向、单位和费用均保持不变的情形。参见[数学定义](../detailed-design.md#34-有界整数模型的仿射重构)和[运行指南](../guides/commands.md#242-仿射重构与单向松弛)。

### 5.1 在比例证明中使用自动变换

[自动重构](../detailed-design.md#86-自动重构与原费用下界)沿用 `orproof.fixed-map.v1`，无需改写原问题。宿主按当前下界的情景集合生成一份无删行的精确变换。程序的可编辑位置和允许动作不变。变换标识、正逆映射、比例与常数随下界证据保存。已有证明的复用范围不跨越不同的变换。

目标费用先乘正比例并加回常数，再按原单位比较。子问题的最优点只对该子问题可行。要把它作为原问题的上界，仍须在全部原约束下独立执行并核价。没有非负全域下界时，本条路线保持开放。

## 6. 有界整数 MPS 输入

[MPS 导入器](../../core/mps.py)接受用空格分隔的整数线性模型。MPS 是按行、列、右端项和变量界记录线性模型的文本格式 [R1]。本节定义 ORProof 接受的子集。每个模型产生一个 `base` 情景，目标单位为占位符 `mps`。导入时不推断业务单位。

输入限 64 KiB，可打印 ASCII，换行使用 LF 或 CRLF。节名从第一列开始，数据行以空格缩进。允许空行和第一列为 `*` 的普通注释。拒绝以注释指定方向的扩展。标识符规则同第 4 节。数值只接受可带负号的十进制整数，至多 13 位，绝对值不超过 $10^{12}$。小数、指数记法和多组右端项均拒绝。

1. `NAME` 后可选 `OBJSENSE`，下一行写 `MIN` 或 `MAX`。省略时按最小化解释。
2. `ROWS` 有且仅有一个 `N` 目标行。`L` 与 `G` 分别表示不大于和不小于。`E` 拆为同一右端项的两条规则，名称加 `_le`、`_ge` 后缀。命名冲突时拒绝。
3. `COLUMNS` 按变量首次出现的次序确定向量坐标。同一变量的记录连续，每条写一或两对行名与数值。缺失系数为零，重复系数拒绝。整数变量用 `'MARKER'` 的 `'INTORG'` 与 `'INTEND'` 包围，或在变量界中声明为二元变量。
4. `RHS` 只允许一个向量。缺项为零，目标行的右端项 $b_0$ 对应目标常数 $-b_0$ [R2]。例如目标行右端项为 $-7$ 时，目标函数为 $c^\top x+7$。
5. `BOUNDS` 只允许一组。`LO` 和 `UP` 给出下界和上界，`FX` 固定取值，`BV` 声明二元变量。缺省下界为零，必须给出有限的上界。`ENDATA` 结束文件。

至多 64 个变量，拆分后至多 64 条约束。给定点按列顺序传入。第 4 节的穷举上限继续用于最优性和不可行性穷举检查。直接导入提供[模型对应和给定点核验](../detailed-design.md#1110-从-mps-原文核对模型与给定点)。参见[命令指南](../guides/commands.md#250-核对有界整数-mps-输入)。

### 6.1 变换与界证据

`frontends.symbolic_map` 接收第 6 节的原始文件及第 5 节的 `orproof.fixed-map.v1`。未提供映射时，默认反转变量顺序，把每个 $x_i$ 换为 $l_i+u_i-x_i$，反转优化方向，用目标系数绝对值的最大公约数归一化目标。全零目标取比例 1。默认变换仅用于核验代入和界传递，不保证求解加速。目标投影仍采用 `orproof.fixed.v1`，给定点契约保持 `feasible`。

`--proposal` 接受一个 JSON 对象，字段 `weights` 按变换后保留行的顺序提供非负有理乘子。整数直接写入，有理数写作 `{"rat":[11,4]}`。可以同时提供 `point` 和 `value`。两者使用目标模型列顺序与目标单位。遗漏其中一个、乘子数量错误、分母为零或乘子为负都拒绝。

`--goal bound` 接受只有界的证据。`recover` 另要求无删行、有目标可行点并能恢复原解。`optimal` 还要求恢复点达到原界。回执中的 `target_bound` 和 `original_bound` 各自给出 `lower` 或 `upper` 及数值。`absolute_gap` 是原单位下的已证区间宽度。参见[数学推导](../detailed-design.md#342-用行乘子和变量界证明全域界)和[可运行示例](../guides/commands.md#251-在-mps-模型间传递界并恢复原解)。

### 6.2 整数分支请求

在第 6.1 节的原问题、映射和起始证据上，用 `orproof.branch-request.v1` 声明希望证明的界、分支预算和有序动作。以下例子取自[两步请求](../../examples/miplib/p0033-branch.json)的第一步。

```json
{
  "schema": "orproof.branch-request.v1",
  "goal": {"kind": "lower", "value": 2600},
  "budget": {"splits": 2, "dual_ms": 5000},
  "actions": [{"path": "", "variable": "y22", "cut": 0, "method": "dual"}]
}
```

- `goal` 使用原问题单位。最小化用 `lower`，最大化用 `upper`。若已有可行点反驳该界，拒绝请求。
- `splits` 是整段动作历史的上限，范围为 0 到 16。`dual_ms` 为每个子区间求解对偶问题的毫秒预算，范围为 0 到 30000。它不限制完整进程的运行时间或 Lean 核验时间。
- `actions` 可为空。`path` 从空字符串表示的根节点起，每步用 `L` 或 `R` 表示左侧或右侧。只能选择 `frontier` 中的未完成叶节点。`variable` 和 `cut` 使用目标模型坐标，合法整数断点由 `first` 和 `last` 给出，含两端。
- `dual` 对每侧尝试取得新的对偶乘子。若无可用候选或时间预算为零，回退到父乘子并记录 `fallback`。`reuse` 直接使用父乘子。所有乘子都需按各自子区间重新核对。
- `met` 表示当前界满足请求。`awaiting_action` 表示可以继续选择。`budget_exhausted` 表示分支预算耗尽。`no_split` 表示未完成节点已没有整数断点。后三者均不表示原目标为假。

[界的换算和合成规则](../detailed-design.md#681-在仿射重构后反推整数分支目标)适用于正整数比例。恢复旧回执时只能在原动作列表末尾追加，不能更换目标、增加预算或改写原有动作。

### 6.3 整数分支证据的逐次修订

`frontends.branch_review` 在一个进程内固定原始 MPS、映射和根节点证据。每行接收一个完整候选，包含 `base`、`rule` 和第 6.2 节的 `request`。首条 `base` 为 0，后续请求使用最近一次成功响应的 `revision`。失败响应不推进版本。禁止从请求传入缓存或自行指定某条证明已成立。

新增的 `provided` 动作要求 `left`、`right` 分别给出左右子区间的完整行乘子，顺序与第 6.1 节相同。不调用求解器。下面的请求来自自建的两变量最大化模型。

```json
{
  "base": 0,
  "rule": "bound.v1",
  "request": {
    "schema": "orproof.branch-request.v1",
    "goal": {"kind": "upper", "value": 14},
    "budget": {"splits": 2, "dual_ms": 0},
    "actions": [
      {"path": "", "variable": "y1", "cut": 0, "method": "provided", "left": [0, 1], "right": [1, 0]}
    ]
  }
}
```

`bound.v1` 证明子界 $z$ 满足 $d(z-1)<L$。`ceiling.v2` 还要求 $L\leq dz$，从而证明 $z$ 恰为余量除以正分母后向上取整的值。两种规则都要求非负乘子。规则选择只涉及子节点，根证据仍按原入口检查。

`status=checked` 表示这一修订的证明已核验。是否达到当前目标另看 `result.met`。`proof.graph` 保存各组身份及依赖，`proof.checked` 和 `proof.reused` 区分重验与复用。`--full` 另返回可独立重放的 `receipt`。审查会话允许比较不同目标，预算按每个完整候选计算。要在一个不可变目标下累计分支预算，使用第 6.2 节的 `--resume`。

### 6.4 固定契约和叶节点权限

开发者做对照实验时可按第 6.3 节更换目标。让 Agent 在固定目标下工作时，宿主另行提供 `orproof.branch-policy.v1`。下列配置保留前述两变量模型的右侧证据，只开放左侧修复。

```json
{
  "schema": "orproof.branch-policy.v1",
  "rule": "bound.v1",
  "attempts": 3,
  "permissions": {"weights": ["L"], "split": ["L"]},
  "request": {
    "schema": "orproof.branch-request.v1",
    "goal": {"kind": "upper", "value": 14},
    "budget": {"splits": 2, "dual_ms": 5000},
    "actions": [
      {"path": "", "variable": "y1", "cut": 0, "method": "provided", "left": [0, 0], "right": [1, 0]}
    ]
  }
}
```

- `rule` 取 `bound.v1` 或 `ceiling.v2`。初始动作均以 `provided` 明示两侧乘子。`actions` 为空时从根开始。
- `permissions` 按完整路径逐一授权。空串为根，`L` 和 `R` 分别进入左、右子区间。父节点权限不传给后代。根乘子由宿主固定。每类最多登记 256 个不同路径，路径长度不能超过切分上限。
- `weights` 允许改写一个待证叶节点的行乘子。`split` 允许按合法断点生成两个子区间并为两侧提供初始乘子。只有 `dual_ms` 大于零时才开放求解器候选，每侧单独限时。
- `attempts` 为 1 至 128 次累计尝试，切分总额含初始动作。以[会话余额](../guides/agent.md#10-固定契约下的分支修订)判断能否继续，单份证明树的 `remaining_splits` 仅反映该树的大小。

### 6.5 精确换算稀疏行

整数或混合模型中的十进制系数可能使逐项取整改变可行性。[开发样本](../guides/commands.md#2501-复核-miplib-2017-开发样本)把每个系数读成精确分数，按行取正公倍数。约束写成左端减右端，常数占第零列。对有理点，令第零坐标为所有坐标的正公分母，其余坐标为同尺度的整数分子。

[稀疏行引理](../../library/p7/SparseScale.lean)用四元组 $(j,n,d,a)$ 表示第 $j$ 列的原系数 $n/d$ 和换算后系数 $a$。逐项核对 $d>0$、$s>0$ 与 $sn=da$。若原式合并后的分子和分母为 $N(x),D$，换算后的整数式为 $A(x)$，则 $D>0$ 且 $sN(x)=DA(x)$。因此三类约束的符号判断不变，同尺度下两点的目标次序和并列关系也不变。恢复原目标值还需除以目标行尺度和点的公分母。

[开发对照程序](../../tests/p7/sparse_rows.py)只处理本次使用的有限文本格式。原文到行、变量域、方向与列号仍由宿主解释。该引理不提供缺失的变量上界，也不证明文件翻译、可行解、最优性或生产可用性。第 6 节的正式输入范围保持不变。

### 6.6 从约束推出有限搜索范围

**没有显式上界时，先区分要保留所有可行点，还是只需保留全部最优解。** [变量界引理](../../library/p7/ImpliedBox.lean)处理非负整数变量和最小化目标。先按第 6.5 节逐行清分母，统一写成 $r_i(x)\le 0$。大于等于行变号，等式分成两个方向。令 $g$ 为清分母后的目标，$z$ 为已核对的可行点。选非负整数乘子 $w_i$ 和非负整数 $\lambda$，按列累加得到

$$
c_0+\sum_{j=1}^n c_j x_j=\sum_i w_i r_i(x)+\lambda g(x).
$$

若 $\lambda=0$，右端对所有可行点都不大于零。若 $\lambda>0$，只对 $g(x)\le g(z)$ 的可行点使用右端不大于 $\lambda g(z)$ 的结论。当每列都满足

$$
c_j>0,\qquad \lambda g(z)-c_0<c_j(u_j+1),
$$

非负性和整数性给出 $x_j\le u_j$。严格不等号不可省略。例如 $x\le 2$ 无法推出整数上界 1。若未找到证据，保持原域，也不能据此推断变量无界。

所有最优点都不劣于 $z$，而 $z$ 自身在搜索范围内。因此只与范围内的可行点比较就能核对原最优性。列号必须位于 $0$ 至 $n$，确保每个有关的点都有一个保留坐标和费用的定长向量。若另有非负整数方向 $d$，使所有约束的线性部分在 $d$ 上非正且 $d_j>0$，则 $z+td$ 对任意非负整数 $t$ 可行。第 $j$ 列没有全域上界，目标是否无界需要另证。

[重放入口](../guides/commands.md#2502-复核整数变量的隐含界)由宿主从输入生成数字项。Lean 检查行换算、可行点、目标回传、乘子、变量界和最优性等价。求解器可以提出证据，重放时不调用候选生成器。有限搜索是否执行完、文件是否正确解码仍单独核验。

## 参考文献

[R1] MIPLIB 3.0. *MPS input format*. ZIB 归档. https://miplib2010.zib.de/miplib3/mps_format.txt

[R2] Gurobi Optimization. *Model File Formats*. Gurobi Optimizer Reference Manual, MPS RHS section. https://docs.gurobi.com/projects/optimizer/en/current/reference/fileformats/modelformats.html
