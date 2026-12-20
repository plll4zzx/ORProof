# ORProof 分支线性证书与程序保证回传

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P4-07 的双机调度分析模型、逐行证书、轨迹具体化和 B14 费用下界。

## 1. 从原程序重建分析模型

[双机程序](../../../examples/program/move_first.orp)先把第一件超阈值作业移至首位，随后每次选择当前负载较小的机器，负载相等时允许两种选择。[原契约](../../../examples/analysis/b01.json)要求所有执行的完工时间 $C$ 满足 $3C\le4B$。基准 $B$ 是最长工时与向上取整的半总工时的较大者。

在项目根目录执行以下命令。`--model` 只声明模型，`verified` 为 `false`。

```powershell
$m = python -B -m frontends.bounds --model | ConvertFrom-Json
$m.subject.paths | Format-Table branch, guard
$m.branches[3].rows | Format-Table name, terms, origin
```

[模型生成器](../../../library/schedule_model.py)读取类型化控制流的比较表达式，取得阈值 $t=2/3$，从契约取得目标系数。它将每条不等式关联到程序块和引理。模型使用自然数坐标 `base`、`a`、`b`、`q`、`z`，分别表示基准、放置前两台机器的负载、当前工时和放置后被选机器的负载。有限的是变量、分支和约束的数量。程序定理仍量化任意作业数和非负整数工时。

Table 1-1-1. 线性界的六个分支。

| 分支 | 关键事实 | 核验目的 |
| --- | --- | --- |
| `empty` | 空输入，$B=z=0$ | 覆盖提前出口 |
| `zero` | 非空且 $B=0$，$z=0$ | 直接检查原不等式 |
| `first` | $a=b=0,\ q\le B$ | 首次放置 |
| `small` | $q\le tB$ | 用总工时和两条选择不等式推界 |
| `largeLeft` | 后续大作业，$a\ge tB$ | 利用左侧已承载的大作业 |
| `largeRight` | 后续大作业，$b\ge tB$ | 利用右侧已承载的大作业 |

### 1.1 逐行核验

小作业分支的四条原行按非负松弛量表示。前两条来自选择语义，第三条来自工作量记账，最后一条来自分支条件。

$$
a+q-z\ge0,\qquad b+q-z\ge0,\qquad 2B-a-b-q\ge0,\qquad tB-q\ge0.
$$

各取乘子 1 得到 $2z\le(2+t)B$。证书对四行各取 $3/2$，直接得到 $4B-3z\ge0$。当 $B>0$ 时才可除以 $B$，因此实现全程保留未归一化坐标。

[通用核验器](../../../core/analysis/linear.py)以宿主重建的行作为依据，逐项核对变量、常数、来源、方向与非负有理乘子。[Lean 翻译器](../../../formal/linear.py)逐行清除分母并证明该行对所属区域成立。证明加权恒等式前清除所有区域假设，最终界只从已证加权和得到。这样删掉最后一个乘子会留下未消去的工时项。

### 1.2 从分支到程序

以下命令生成报告，再从报告提取证书，跳过乘子提议过程并重建 Lean 证明。默认使用[离线计算模型](../../../examples/analysis/offline.json)。

```powershell
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m frontends.bounds
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $r = python -B -m frontends.bounds --replay $file | ConvertFrom-Json
    $r | Format-List status, coverage, domination, transfer, program_upper
    $r.certificate.bounds.small.multipliers
} finally {
    Remove-Item -LiteralPath $file
}
```

预期 `status` 为 `kernel_transfer_checked`。`coverageOK` 证明每次真实执行有对应的分支点，`dominationOK` 证明抽象违反量不会低估原违反量。`transferOK` 用这两条事实和六个局部界推出原执行的 $3C-4B\le0$。`checkedPerformance` 还检查成员资格、基准有效性和零基准。报告的 `goals` 标出定理引用和静态检查，当前只支持离线全量可见、无资源上限的这类程序。

`program_upper` 为 $4/3$。最坏情形紧性需要另外的全类下界和组合定理，见[性能分析指南](../p3/performance.md)。实现与抽象程序的对应关系仍为开放义务。

### 1.3 新增一条有依据的行

以下示例先合成 $2B+q-2z\ge0$，再用它代替前三条行。分析目标保持不变，新模型的标识引用父模型及新增行的证书。

```python
from pathlib import Path
from core.analysis.linear import Row
from core.program import lower
from frontends.analysis import inputs
from frontends.bounds import verify
from frontends.program_text import parse
from library.performance import analysis_model

task, _ = inputs("examples/two_machines.json", "examples/analysis/b01.json",
                 "examples/analysis/offline.json", [])
src = Path("examples/program/move_first.orp").read_text(encoding="utf8")
program = lower(task.contract.problem, parse(src)[0])
model = analysis_model(program, task)
row = Row.make("pair", dict(base=2, q=1, z=-2), 0, dict(rule="sum"))
child = model.refine("small", row, dict(left=1, right=1, work=1))
saved = child.propose()
saved["bounds"]["small"]["multipliers"].update(left=0, right=0, work=0, pair={"rat": [3, 2]})
assert verify(program, task, saved)["status"] == "kernel_transfer_checked"
```

这一路径支持从已有行推出的线性后果。若要排除原区域中无法实现的点，还需额外的有效性引理。不能把未找到轨迹当成排除依据。

## 2. 从抽象点恢复执行

[具体化入口](../../../library/concretize.py)先检查区域和抽象违反量，再尝试重建输入，探索允许的选择，核对放置时刻、实际决策、基准和费用。可用 `--data` 提交指定输入。省略输入时只尝试由坐标构造的一组作业。`--paths`、`--fuel` 和 `--limit` 分别限制路径数、单次解释执行和有限出口核验。

```powershell
$r = python -B -m frontends.bounds --point examples/analysis/small.json | ConvertFrom-Json
$r.status
$r.certificate.inputs.p
$r.certificate.execution.actions
```

[等号点](../../../examples/analysis/small.json)可由 `[2,2,2]` 实现，状态为 `realized`。以下对照只修改临时副本，将阈值从 $2/3$ 改为 1，再检验[可疑点](../../../examples/analysis/suspect.json)。

```powershell
$file = [System.IO.Path]::GetTempFileName()
try {
    $src = Get-Content -Raw -Encoding UTF8 examples/program/move_first.orp
    $mutant = $src.Replace("2 * bound", "3 * bound")
    [System.IO.File]::WriteAllText($file, $mutant, [System.Text.UTF8Encoding]::new($false))
    $argsForPoint = @("--program", $file, "--point", "examples/analysis/suspect.json")
    $a = python -B -m frontends.bounds @argsForPoint --abstract-only | ConvertFrom-Json
    $a | Format-List status, counterexample
    $c = python -B -m frontends.bounds @argsForPoint | ConvertFrom-Json
    $c | Format-List status, counterexample, scope
    $c.certificate.inputs.p
    $c.certificate.violation.rat
} finally {
    Remove-Item -LiteralPath $file
}
```

只做抽象检查时得到 `needs_concretization`。具体重放恢复输入 `[1,1,2]`、动作 `[0,1,0]` 和费用 3，按原基准 2 重算的违反量为 $3-(4/3)\cdot2=1/3$。此时 `counterexample` 为真，作用域限于修改后程序的这条执行。两个命令均以非零状态退出，便于调用方区分尚未闭合与真实违例。保存具体报告后可通过 `--replay` 重放动作和投影，无需再次搜索。

## 3. 复用组合规则检查生产费用

[生产案例](../p5/production-case.md)的 `repair2` 有两个班次，令 $e_1,e_2$ 为各班额外用量。由首班交期和常规容量得 $e_1\ge1$，由总需求与常规容量得 $e_1+e_2\ge2$。乘子 4 和 2 给出 $4e_1+2(e_1+e_2)\ge8$，加上固定费用 6 得下界 14。

```powershell
$r = python -B -m frontends.bounds --allocation examples/production/task.json --case repair2 | ConvertFrom-Json
$r | Format-List status, fixed, lower, secondary, release
```

[生产费用规则](../../../library/allocation/prefix.py)从快照重取需求、交期、容量和价格，把乘子展开到原分配问题的需求等式、容量行和禁止迟交的单元格，再以[有理对偶](lp-relaxation.md)重放。该规则限于两班、常规单价相同且额外费用溢价依次不增的结构。费用下界不签发次目标最优性或采购授权。

[回归测试](../../../tests/test_analysis_bounds.py)覆盖独立重放、原行与乘子篡改、提前出口缺失、阈值变更、具体化失败、模型细化及生产快照错配。

```powershell
python -B -m unittest tests.test_analysis_bounds
```
