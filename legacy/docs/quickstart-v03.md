# ORProof 0.3 使用指南：编写算法、检查分支、重放反例

> 写作日期：2026-12-19  
> 范围：单循环算法语言、固定实例上的验证、可选 Z3 检查和从策略搜索导出算法。示例从原型目录 `legacy/` 运行。除 `--smt` 外只需 Python 3.9+ 标准库。

## 1. 用两个作业看清运行与验证的区别

### 1.1 先运行，再去掉一个条件

[调度算法](../algorithms/place.json)维护两台机器的负载和每件作业的机器编号。令 $B$ 为最长工时与平均负载向上取整的较大值。允许的机器必须满足放入后负载不超过 $3B/2$，有多个选择时优先轻载机器。[去掉检查的版本](../algorithms/place-unguarded.json)只把 `where` 改成了 `true`。

```powershell
python -B orproof.py check models/two_machines.orp algorithms/place.json --data models/unit-pair.json
python -B orproof.py run models/two_machines.orp algorithms/place-unguarded.json --data models/unit-pair.json
python -B orproof.py check models/two_machines.orp algorithms/place-unguarded.json --data models/unit-pair.json
python -B orproof.py replay models/two_machines.orp algorithms/place-unguarded.json results/unguarded-replay.json --data models/unit-pair.json
```

两个作业的工时均为 1，故 $B=1$。第一条命令检查所有允许的选择。第二条按偏好选择 $[0,1]$，得到最优值 1。第三条发现 $[0,0]$ 也被允许，第二次放置后负载为 2，违反 $2\times2\le3\times1$。第四条重放[已保存的反例](../results/unguarded-replay.json)。

Table 1-1-1. 同一任务的四种检查结果。

| 操作 | 预期状态 | 作用域 |
| --- | --- | --- |
| 检查原算法 | `instance_verified` | 该输入上全部允许动作 |
| 执行修改版 | `optimal` | 实际返回的一个解，依据可行性与根下界 |
| 检查修改版 | `refuted` | 存在可达的坏路径，失败目标是 `loop.machine.0.preserve.cap` |
| 重放反例 | `reproduced` | 相同程序、契约、实例和动作序列触发相同目标 |

单独查看失败位置与条件可以用 PowerShell 读取 JSON。

```powershell
$report = python -B orproof.py check models/two_machines.orp algorithms/place-unguarded.json --data models/unit-pair.json | ConvertFrom-Json
$report.failed
$report.counterexample.actions
```

### 1.2 保存反例、固定要求和核验结果

以下输出文件必须是新路径。可以用 `--counterexample-out` 将具体反例另存为 JSON。反例绑定程序和外部契约的内容以及模型实例。更改程序、换数据、插入动作或截断失败路径都会使重放失败。

```powershell
python -B orproof.py check models/two_machines.orp algorithms/place-unguarded.json --data models/unit-pair.json --counterexample-out trial-bad.json
python -B orproof.py replay models/two_machines.orp algorithms/place-unguarded.json trial-bad.json --data models/unit-pair.json
python -B orproof.py run models/schedule.orp algorithms/place.json trial-place.json --contract contracts/makespan.json
python -B orproof.py verify models/schedule.orp trial-place.json
```

[外部契约](../contracts/makespan.json)允许任务发起方在算法之外固定结果要求。它只能使用输入参数、已核验的模型事实、`result` 与 `cost`。内部声明与外部契约须同时满足。反例若在带契约的命令下保存，重放时也需传入相同契约。

`verify` 重放的是可行点和已附带的界，不能据此确认整个程序的所有执行都符合契约。要检查程序本身，请用 `check`。算法文件不接受旧分支搜索的 `--decide` 承诺。

## 2. 算法文件怎样写

### 2.1 单循环程序

0.3 使用 JSON 作为源格式。下面是一个完整的最小例子，适用于 [0-1 背包模型](../models/knapsack.orp)。它按输入顺序决定是否取物品，在不超过容量的前提下优先选价值为正的物品。仓库中的 [pack.json](../algorithms/pack.json) 另外演示缓存一致性、提前返回和下标检查。

```json
{
  "schema": "orproof.algorithm.v1",
  "name": "PackSimple",
  "facts": [],
  "requires": {"size": "len(w) == n and len(v) == n"},
  "state": {"i": 0, "plan": "fill(n, 0)"},
  "while": "i < n",
  "invariant": {"capacity": "dot(w, plan) <= 10"},
  "decreases": "n - i",
  "body": [
    {"choose": "take", "in": [0, 1],
     "where": "dot(w, plan) + take * w[i] <= 10",
     "prefer": "-take * v[i]"},
    {"update": {"plan": "put(plan, i, take)", "i": "i + 1"}}
  ],
  "return": "plan",
  "ensures": {"accounting": "cost == dot(result, v)"}
}
```

```powershell
python -B orproof.py run models/knapsack.orp algorithms/pack.json
python -B orproof.py check models/knapsack.orp algorithms/pack.json
```

示例得到价值 12。模型原有完整搜索可以证明最优值 15。这里验证的是可行性和声明的结果性质。

Table 2-1-1. 程序字段和检查时机。

| 字段 | 含义 |
| --- | --- |
| `facts` | 空数组，或 `["workload"]`。后者仅在模型结构匹配时提供调度下界 `B` |
| `requires` | 可选的具名输入条件，只能读输入。条件为假时报告 `inapplicable`，表达式越界等求值错误报告 `refuted` |
| `state` | 具名状态和初值。初值独立求值，只能引用输入 |
| `while` | 布尔循环条件。为假时执行顶层 `return` |
| `invariant` | 非空的具名布尔表达式。初始化和每条循环回边均要检查 |
| `decreases` | 整数度量。进入循环时非负，回边上严格递减且新值非负 |
| `body` | 顺序语句，支持有限选择和嵌套条件 |
| `return` | 按模型决策变量声明顺序展开的一维整数向量 |
| `ensures` | 所有正常与提前出口都要满足的具名性质。即便留空也会核验原模型可行性 |

### 2.2 语句与表达式

- `let` 用 `value` 创建只读局部量。局部量只在当前轮次后续可见，不允许覆盖输入或状态。
- `update` 对同一对象内的右侧同时求值，再一起写回。连续两条更新按顺序执行。回到循环头时向量长度必须与初始状态相同。
- `if` 接受布尔表达式，`then` 和 `else` 均为语句数组，可以为空。分支中可以用 `return` 提前结束。
- `choose` 从 `in` 声明的不同整数中选择。省略 `where` 时允许所有动作。省略 `prefer` 时评分为零。`run` 取合法动作中评分最小的第一个，`check` 对每个合法动作检查后续条件。空的合法集合会触发 `enabled` 失败。
- 表达式只接受整数、布尔值、一维整数向量、下标、加减乘、单次整数比较、逻辑运算、条件表达式和内置函数。负下标不合法。逻辑与、逻辑或及条件表达式按需求值。比例约束通过整数交叉相乘表达。
- 可用函数为 `fill(n, x)`、`put(v, i, x)`、`len(v)`、`sum(v)`、`prefix_sum(v, i)`、`dot(v, w)`、`between(v, lo, hi)`、`min(x, y)`、`max(x, y)`、`abs(x)`。前缀不含位置 $i$，范围检查包含两个端点。`put` 生成新向量，保留旧值。
- `result` 是返回的向量。`cost` 是检查器按原始目标方向重新计算的值。输入来自模型中的整数与一维整数参数。暂不支持自定义函数、嵌套循环、任意 Python 调用或可变长度的循环状态。

## 3. 如何读证明报告

### 3.1 从正文到可执行的检查条件

[表达式模块](../orproof_core/ir.py)限制可接受的语法并做类型检查。[条件生成器](../orproof_core/vc.py)展开分支和有限动作，将状态更新同时代入后续条件。它在每条回边重新检查不变量、向量长度和递减度量，在每个出口检查返回值。每个目标包含 `id`、`source`、前提 `when` 和结论 `prove`。

[解释器](../orproof_core/runtime.py)执行同一组带条件的转移。检查模式在循环头合并完全相同的状态。状态包含全部持久信息，局部量不会跨轮次保留。默认最多访问 10,000 个不同循环头状态。可通过 `--max-states` 调整。预算耗尽时报告 `unknown`，未完成目标保持开放。

```powershell
python -B orproof.py check models/schedule.orp algorithms/place.json --max-states 1
```

`instance_verified` 只针对当前输入。`checked` 表示实际访问的状态都已通过该目标，`unreachable` 表示完整遍历后没有到达。失败时，`failed.state` 是失败轮次的入口状态，`failed.prove` 是代入更新后的条件。命令返回结构化结果时进程可以正常退出，调用方应检查 `status`。格式错误、篡改重放和类型错误会返回 `error` 并以非零状态退出。

### 3.2 可选的 Z3 归纳检查

当前 Windows 工作区已配置独立的 `.venv`。在原型目录 `legacy/` 中使用上级目录的解释器即可运行两个示例和完整测试。

```powershell
..\.venv\Scripts\python.exe -B orproof.py check models/schedule.orp algorithms/place.json --smt
..\.venv\Scripts\python.exe -B orproof.py check models/knapsack.orp algorithms/pack.json --smt
..\.venv\Scripts\python.exe -B -m unittest -v
```

在新工作区可按[依赖清单](../requirements-smt.txt)重建可选环境。未安装 Z3 时，标准库命令仍然可用，测试会跳过依赖 Z3 的检查。

```powershell
python -m venv ..\.venv
..\.venv\Scripts\python.exe -m pip install -r requirements-smt.txt
```

[Z3 后端](../orproof_core/smt.py)固定输入数据和状态向量长度，让循环头状态取任意满足前提的值，再逐项检查前提与结论的否定是否可满足。每个目标默认求解时限 1,500 毫秒。两个示例各生成 39 个局部目标。

- `induction.status=valid` 表示所有局部蕴含在该固定输入下得到 Z3 确认。检查器、模型翻译、表达式翻译和求解器仍需信任。
- `countermodel` 是局部条件的反例，可能不可达。例如删除负载与实际分配一致的不变量，求解器就可能构造出缓存错误的循环头状态。必须有具体可达路径才能用 `replay` 复现。
- `unknown` 或 `open` 表示超时、未支持的符号向量长度等原因留下的未解决目标。可达状态检查与归纳检查的结果分别报告。
- 任意规模的算法族证明和 Python 实现细化保持 `open`。这里没有证明从源码、解释器直到机器码的完整链条。

## 4. 从搜索结果生成可编辑的算法

[0.2 的任务](../tasks/schedule.json)可以直接导出 0.3 程序。选中策略以后，[导出器](../orproof_core/export.py)生成两阶段的单循环，先寻找需要提前处理的作业，再按调整后的顺序分配。开启 `--nonworse` 时，第一阶段还会构造基准方案，满足上限即可提前返回。

```powershell
python -B orproof.py synthesize tasks/schedule.json --program-out trial-algorithm.json
python -B orproof.py check models/schedule.orp trial-algorithm.json
python -B orproof.py run models/schedule.orp trial-algorithm.json
python -B -m unittest -v
```

仓库也提供[默认导出的正文](../algorithms/synthesized-program.json)。导出后可以直接修改 `where`、`prefer`、状态更新或不变量，再执行 `check`。搜索阶段仍使用人工提供的充分条件，尚未从任意程序反推参数。导出前后已对默认与非劣两种策略比较过全部 5,460 个公开输入，共 10,920 次分配和目标值一致。跨所有输入的等价性证明仍然开放。
