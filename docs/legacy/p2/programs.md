# ORProof 程序语言与有限执行核验

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P2-01、P2-02 的首批语法和执行语义，以及 P2-03 至 P2-05 的已有子集。对应[详细设计第 4 节](../../detailed-design.md)与[开发计划第 3.1、3.9 节](../../implementation-plan.md)。

## 1. 可以核验什么

程序和宿主任务独立声明。给定一个输入，可执行具体选择器、检查全部允许动作或重放指定轨迹。每次交付的决策均交给[原问题出口检查器](../../../core/contracts/check.py)重算。**有限运行只能为具体输入提供证据。** 报告的 `family`、`program_theorem` 和算法类成员资格保持开放。

### 1.1 双机调度的两种程序

[原顺序程序](../../../examples/program/greedy.orp)按工时输入顺序放置作业。[移位程序](../../../examples/program/move_first.orp)计算 B01 下界 $B$，扫描首件满足 $3p_j>2B$ 的作业并先放置它，随后按原编号依次处理其余作业。两者都调用可独立替换的过程比较负载。核心没有内建双机调度指令。

以下命令在项目根目录运行。`--inspect` 显示基本块、潜在输入读取、源码位置及证明义务。`--explore` 枚举指定输入上的动作路径。报告含反例时进程退出码为 1。

```powershell
$task = @("examples/two_machines.json", "examples/analysis/b01.json", "examples/analysis/offline.json")
$data = @("--data", "examples/analysis/bad_order.json")
$source = @("examples/program/greedy.orp", "--dialect", "orproof.program.text.v1")
python -B -m frontends.program @task @source --inspect
python -B -m frontends.program @task @source @data --explore
python -B -m frontends.program @task examples/program/move_first.orp --dialect orproof.program.text.v1 @data --explore
```

Table 1-1-1. 输入 `[1,1,2]` 在同一离线条件与原始 B01 下界下的执行结果。

| 程序 | 合法路径数 | 最大完工时间 | 违反量 $C-4B/3$ | 结论 |
| --- | ---: | ---: | ---: | --- |
| 原顺序 | 4 | 3 | $1/3$ | 该程序有可重放反例 |
| 首件移位 | 2 | 2 | $-2/3$ | 该输入全部允许动作通过 |

本例可用来否定原程序在该契约下的统一保证。要确认移位程序的族上界，还须证明排列、记账、分支覆盖、选择合法、终止和出口。与程序无关的系数下界另见[分析任务核验](../p5/analysis-check.md)。

### 1.2 从结构化源码重放文本程序的轨迹

以下脚本先生成一个原顺序反例，再通过[结构化声明](../../../examples/program/greedy.json)重放。保存时用 UTF-8，避免旧版 PowerShell 的默认文件编码影响读取。

```powershell
$record = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m frontends.program @task @source @data
    [System.IO.File]::WriteAllLines($record, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    python -B -m frontends.program @task examples/program/greedy.json --dialect orproof.program.v1 @data --replay $record
} finally {
    Remove-Item -LiteralPath $record
}
```

重放从宿主输入和程序重新执行每一步，逐字段比较动作、读取、目标、计数及结论。两次都应得到 `counterexample`。若改动旧记录的动作或结果，返回 `invalid`。更换实例、程序、基准、动作量词或可见前缀也会触发重新检查。

### 1.3 递归背包

[背包程序](../../../examples/program/knapsack.orp)递归比较跳过和取用两条分支，再恢复决策。它使用与调度相同的类型检查器、过程调用和执行器。五件物品的结果为 15，独立出口检查枚举 32 个指派。递归会重复求值，当前示例没有缓存。

```powershell
python -B -m frontends.program examples/knapsack.json examples/contracts/decision.json examples/program/pack_analysis.json examples/program/knapsack.orp --dialect orproof.program.text.v1 --data examples/items.json
python -B -m unittest tests.test_program
```

## 2. 两个前端怎样共用语义

### 2.1 源码与类型

`orproof.program.text.v1` 使用 `program v1` 文件头，空格缩进，`#` 开始行注释。过程写在主算法之前，先绑定全部签名，再检查正文。`implements host` 将契约选择留给宿主。输入参数从问题声明取得，只读。`result` 保留给过程后置条件。

`orproof.program.v1` 使用 JSON 对象，根字段为 `schema`、`name`、`implements`、`procedures`、`body`。表达式使用 P1 前缀项。两个入口经[同一降低过程](../../../core/program/lower.py)产生带类型的槽位和控制流图。局部改名、空白和注释不影响身份。求值顺序、守卫、偏好和出口均进入身份。

Table 2-1-1. 可执行语句与检查位置。下表中 `e` 表达数学项，`body` 表达语句数组。

| 文本写法 | 结构化写法 | 约束 |
| --- | --- | --- |
| `let x = e` | `["let","x",e]` | 只读局部，先定义再使用 |
| `state a = fill(n,0)` | `["state","a",["fill","n",0]]` | 可写存储，尺寸为仅依赖问题输入的自然数表达式 |
| `phase compute` | `["phase","compute"]` | 主程序切换计费阶段，见[程序计量](cost-and-dp.md) |
| `update x = y, y = x` | `["update",[["x","y"],["y","x"]]]` | 所有地址与右值读取旧状态，重复写入失败 |
| `if b` 后接缩进块 | `["if",b,yes,no]` | 可省略文本 `else`，结构化空分支用 `[]` |
| `while b invariant J decreases r` | `["while",b,[J],r,body]` | 每次到达循环头检查不变量和非负整数度量 |
| `choose k in range(n) where g prefer e` | `["choose","k","n",g,e,null]` | 已声明的自然数状态，最后一项可为无动作时的回退块 |
| `call x = F(a)` | `["call","x","F",["a"]]` | 标量传值，新建只读返回槽，检查前置与后置条件 |
| `assert b` | `["assert",b]` | 失败给出定位信息 |
| `?repair` | `["hole","repair"]` | 保留上下文，经过该位置的路径阻塞 |
| `return m = a` | `["return",{"m":"a"}]` | 主算法返回完整决策，辅助过程返回标量 |

表达式支持索引、精确整数和有理数、有限求和及带空域默认值的最大值。逻辑与、或按从左到右短路。隐式数值拓宽只允许从自然数到整数、从整数到有理数。减法至少返回整数。递归调用组的每一条内部调用边都须严格减小同一自然数度量。

### 2.2 动作、权限与预算

- `all` 模式的单次运行按最低评分选取，平局取最小动作编号。穷举覆盖所有满足守卫的动作。`fixed` 模式只允许同一稳定选择器实际选中的动作。无合法动作时执行显式 `else` 回退块，缺失回退时报 `E_NO_ACTION`。
- 过程的潜在输入读取沿调用关系传播。运行时根据实际执行路径检查标量、整向量和元素读取。固定快照用 `--arrived` 指定 JSON 文件，例如 `{"p":1}` 只允许读取 `p[0]`。整向量复制不能绕过前缀限制。[在线决策指南](online.md)说明按提交推进的计算模型、外部调用和缓存核验。
- `steps` 统计执行的基本块，`reads` 统计变量与索引读取，`writes` 统计初始化、赋值、动作与调用结果写入，`comparisons` 统计显式比较、极值运算和偏好比较。这里使用解释器操作计数。完整阶段成本、内存、位复杂度和墙钟时间仍需单独建立。
- `--fuel` 限制每条执行的宿主工作量，`--paths` 限制展开的叶子数，`--limit` 限制独立核验的决策域规模。超过宿主预算返回开放状态，保留已发现反例和未遍历的动作前缀。宿主中断无法替代程序主动提交的部分解。

## 3. 验收边界

[回归测试](../../../tests/test_program.py)独立枚举长度 0 至 3、工时 0 至 3 的 85 个输入，逐项对照动作顺序、指派和费用。另测过程前后置条件、循环回边、互递归、提前返回、动态写冲突、非法读取、回退和证据篡改。

当前入口绑定带标量质量目标的分析任务。[有限整数盒搜索](box-search.md)增加带覆盖证书的解、不可行与限额出口。[标量循环族证明](../p3/loop-proofs.md)支持首个从程序生成逻辑公式并在 Lean 中证明的片段。一般程序的义务清单可定位代码与缺口，不能代替证明。
