# ORProof 从数学保证反推程序参数

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P5-01 的单参数仿射消元、双机阈值推导、来源失效和程序族证明。

## 1. 先看一次程序改进

[双机调度契约](../../../examples/analysis/b01.json)要求任意合法选择下的最大完工时间 $C$ 满足 $C\le(4/3)B$，其中 $B$ 是最长作业工时与半总工时向上取整的较大者。[待调整程序](../../../examples/program/move_first.orp)把第一件工时严格超过 $tB$ 的作业提前处理，其余作业保持相对顺序。每次选择当前负载最小的机器。

设置初始阈值 $t=1$ 时，所有工时均不超过 $B$，程序按输入顺序处理。[输入 `[1,1,2]`](../../../examples/analysis/bad_order.json) 的基准为 2。原程序得到完工时间 3，违反量为 $3-(4/3)\cdot2=1/3$。推导器找到 $t=2/3$，新程序先放置工时为 2 的作业，同一输入的完工时间降到 2。

### 1.1 推导、重放与导出

在项目根目录运行下列命令。前两次调用都检查程序族保证。第三次将已核验程序导出为结构化声明，再用原有程序入口检查给定输入上的全部动作。

```powershell
$flags = @("--start", "1", "--data", "examples/analysis/bad_order.json")
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m frontends.derive @flags
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $r = python -B -m frontends.derive @flags --replay $file | ConvertFrom-Json
    $r | Format-List status, program_theorem, tightness
    $r.condition.parameter.rat
    $r.program_upper.rat
    $r.example.before.exit.objective
    $r.example.after.exit.objective
    $out = python -B -m frontends.derive @flags --replay $file --emit program
    [System.IO.File]::WriteAllLines($file, [string[]]$out, [System.Text.UTF8Encoding]::new($false))
    $hostFiles = @("examples/two_machines.json", "examples/analysis/b01.json", "examples/analysis/offline.json")
    $recheck = python -B -m frontends.program @hostFiles $file --dialect orproof.program.v1 --data examples/analysis/bad_order.json --explore | ConvertFrom-Json
    $recheck | Format-List status, coverage
} finally {
    Remove-Item -LiteralPath $file
}
```

预期 `status` 为 `kernel_derivation_checked`，`condition.parameter.rat` 为 `[2,3]`，`program_upper.rat` 为 `[4,3]`。示例运行用于对照，族证明由 Lean 对任意规模、任意合法选择核验。`tightness` 保持 `open`，全类下界及其与上界的组合另见[性能分析指南](../p3/performance.md)。

### 1.2 命令边界

Table 1-2-1. [推导入口](../../../frontends/derive.py)的主要参数。

| 参数 | 用途 |
| --- | --- |
| `--start 1` | 把初始比较阈值设为 1。也可指定 `1/2` 等正有理数，省略时读取程序声明 |
| `--data 文件` | 对初始程序和推导结果分别运行同一输入 |
| `--local-only` | 只运行 Python 精确消元和证书检查，程序族保证保持开放 |
| `--withdraw 名称` | 撤销一个证明来源，可重复使用 |
| `--limit 100000` | 限制消元、交点搜索和区间重放的工作量，超出时返回 `unknown` |
| `--emit certificate` | 输出参数推导证书，保存后可在相同任务和初始程序下重放 |
| `--replay 文件` | 从证书或完整报告重建原行、消元步骤、区间和改写后的程序 |
| `--emit program` | 族证明通过后导出 `orproof.program.v1`，导出前重新编译并比对程序身份 |

## 2. 参数条件如何产生

### 2.1 来源与作用域

[双机适配器](../../../library/threshold.py)读取类型化比较守卫，开放两个自然数乘数构成的阈值。它核对基准表达式、最小负载过程的后置条件和调用实参、机器选择守卫。每条前提引用[分析模型](../p4/analysis-bounds.md)中的原行、控制流块、程序义务和相关定理。推导时只把这些前提当作条件使用，候选程序仍需重新证明它们。

空输入和 $B=0$ 分支单独处理。对 $B>0$ 的路径，令 $a,b$ 为放置前的两台机器负载除以 $B$，$q$ 为待放工时除以 $B$，$z$ 为被选机器放置后的负载除以 $B$。

Table 2-1-1. 投影到 $z,t$ 时的主要前提。

| 前提 | 来源 | 用途 |
| --- | --- | --- |
| $q\le1$ | 原基准定义与作业编号有效性 | 首件不超过基准 |
| $a+b+q\le2$ | 排列、负载记账和剩余工作量 | 两台机器共享的总量界 |
| $z\le a+q,\ z\le b+q$ | 最小负载过程和选择守卫 | 覆盖平局下的所有选择 |
| $q\le t$ | 扫描阈值与小作业分类 | 小作业分支 |
| $a\ge t$ 或 $b\ge t$ | 排列、首次放置和负载单调性 | 后续大作业的两个分支 |

### 2.2 消元与区间证明

[通用消元器](../../../core/analysis/projection.py)使用非负松弛量表示仿射不等式。对待消变量，分别配对正系数行和负系数行，用系数绝对值的倒数作乘子。零系数行直接保留。每一步记录父行编号、非负有理乘子和新行，最终将各条上界的乘子展开回原行。

首件给出 $z\le1$。小作业分支把两条选择不等式相加，再使用工作量界与 $q\le t$，得到 $2z\le2+t$。若左侧已承载大作业，则 $z\le b+q\le2-a\le2-t$，右侧同理。忽略额外的可行性限制仅会放宽这条证明路径。

同一分支有多条候选上界时取最小值，再对所有分支取最大值，得到上界函数 $U(t)$。搜索阶段按直线交点划分 $[0,1]$。重放阶段检查区间覆盖，并在每段两个端点核对所选直线的次序。直线之差为仿射函数，因而次序在整段有效。

[Lean 参数定理](../../../formal/projection.py)使用整数分子和正分母验证 $U(t)$ 的下界、达到该值的参数，以及 $U(t)\le\rho$ 对应的参数集合，其中 $\rho$ 为契约要求的系数。这里的最小值只针对已投影的上界函数。它对原程序保证提供**充分条件**。

Table 2-2-1. 变更要求得到的局部结果。

| 要求 $\rho$ | 充分参数集合 | 可作出的判断 |
| --- | --- | --- |
| $4/3$ | $\{2/3\}$ | 代入程序后核验 $4/3$ |
| $7/5$ | $[3/5,4/5]$ | 仍选 $2/3$，另验 $4/3$ 保证推出 $7/5$ |
| $5/4$ | 空集 | 这条证明路径未闭合，不能据此排除算法 |

### 2.3 回到程序

推导器只替换指定比较中两个乘数，用有理阈值的分子、分母表示新守卫。随后将投影乘子换算回未归一化的整数模型，补入空输入与零基准条件。Lean 重新检查排列、记账、分支覆盖、目标支配和具体分支界。只有这些证明与参数证明全部通过，才签发程序上界。

## 3. 主动破坏前提

```powershell
python -B -m frontends.derive --start 1 --withdraw permutationOK --local-only
python -B -m frontends.derive --start 1 --withdraw pathCoverage --local-only
python -B -m unittest tests.test_parameter_projection
```

前两条命令预期返回非零状态。撤销排列证明会阻塞依赖它的工作量界。撤销分支覆盖时，局部计算可以保留，族结论保持开放。删除原行来源、修改乘子、遗漏参数区间或把充分条件改成必要条件时，旧证书均会被拒绝。

[回归测试](../../../tests/test_parameter_projection.py)还覆盖不同初始阈值、与调度无关的仿射模型、不连续区间、错误作业编号、关闭候选生成后的重放和错误最小值。当前通用部分限于单个有界有理参数与仿射分支。程序接入使用双机离线调度的既有控制流和引理库。自动发现新控制流、其他算法类及解释器实现对应证明仍需独立工作。
