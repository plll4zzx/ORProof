# ORProof 双机性能分析与紧性核验

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P3-05 的双机离线程序、执行覆盖、目标支配、独立算法类下界和证书重放。

## 1. 结论的适用范围

[首件移位程序](../../../examples/program/move_first.orp)在任意规模的非负整数工时输入上，对每种合法选择输出可行指派。设最大机器负载为 $C$，[契约](../../../examples/analysis/b01.json)指定的基准为

$$
B=\max\left(\max_j p_j,\left\lceil\frac{\sum_j p_j}{2}\right\rceil\right).
$$

空输入的 $B$ 为零。程序满足 $3C\le4B$。[离线任务](../../../examples/analysis/offline.json)允许预先读取全部输入，无外部调用和资源上限。算法类按输出关系定义，每个输入至少有一个输出，所有输出都必须可行。对这类关系，任何对所有输入与输出成立的有理系数 $\rho\ge1$ 都满足 $\rho\ge4/3$。

[三个相同作业](../../../examples/analysis/three_equal.json)说明了基准选择的影响。输入 $[2,2,2]$ 的 $B=3$，八个指派的最小目标值为 $4$，程序的四条合法执行都得到 $4$。因此相对 $B$ 的比率达到 $4/3$，相对最优值的比率在该例上为 $1$。更换基准需重新求界。

## 2. 生成和重放

在项目根目录使用[指定的 Lean 版本](../../../formal/lean-toolchain)。下列命令生成报告，写入临时文件，再读取其中的证书重新核验。

```powershell
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m library.performance
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $r = python -B -m library.performance --replay $file | ConvertFrom-Json
    $r.status
    $r.program_upper.rat
    $r.class_lower.rat
    $r.worst_case | Format-List
    $r.certificate.upper.scope.paths | Format-Table branch, guard, theorem
    $r.combination.declarations
} finally {
    Remove-Item -LiteralPath $file
}
```

预期状态为 `kernel_tight_checked`，两个系数均编码为 `[4,3]`，`worst_case.status` 为 `attained`。重放时从当前程序和任务重建证明目标，检查证书中的路径、来源位置、依赖、作用域和下界实例。报告内已有的结论、日志和 Lean 源码均不作为核验依据。

### 2.1 更换实例与限制预算

```powershell
$other = python -B -m library.performance --data examples/analysis/bad_order.json | ConvertFrom-Json
$other.status
$other.class_lower.rat
$short = python -B -m library.performance --limit 4 | ConvertFrom-Json
$short.status
$short.lower_proof.status
```

[另一组工时](../../../examples/analysis/bad_order.json)为 $[1,1,2]$，最优值与基准均为 $2$。此时得到 `kernel_bounds_checked`，下界为 $1$。程序上界仍为 $4/3$，该实例不足以证明紧性。

`--limit 4` 只允许检查四个指派，无法完成默认实例的全指派核验。命令返回非零退出码和 `incomplete`，下界状态为 `unknown`，独立核验成功的程序上界仍保留。

## 3. 证明如何衔接

### 3.1 从执行得到分析点

[通用规则](../../../formal/ORProof/Analysis.lean)将完整执行表示为从初态到合法出口的动作序列。覆盖要求每条执行至少对应一个可行分析点。支配要求每对满足对应关系的执行与分析点都满足具体违约量不超过抽象违约量。两者与抽象上界一起推出具体上界。

[双机实例](../../../formal/ORProof/Performance.lean)从最终负载最大的机器回溯到同一次执行中产生该负载的放置。记放置前两台负载为 $a,b$，当前工时为 $q$，放置后选中机器的负载为 $z$。正基准分支共享 $q\le B$、$a+b+q\le2B$、$z\le a+q$ 和 $z\le b+q$。覆盖证明使用排列、记账和首件条件，不依赖待证的容量界。

Table 3-1-1. 执行分支和局部证明依据

| 分支 | 条件 | 证明依据 |
| --- | --- | --- |
| `empty` | 空输入 | 提前返回，$B=z=0$ |
| `zero` | 非空且 $B=0$ | 两台负载之和为零，$C=z=0$ |
| `first` | 首次放置 | $a=b=0$，故 $z\le B$ |
| `small` | 后续放置且 $3q\le2B$ | $2z\le2B+q$ |
| `largeLeft` | 后续大作业且 $3a>2B$ | $z\le2B-a$ |
| `largeRight` | 后续大作业且 $3b>2B$ | $z\le2B-b$ |

对应关系保留基准并要求 $z=C$。用有符号整数比较 $3C-4B$ 和 $3z-4B$，无需除以 $B$。零基准的执行单独证明 $C=0$，不据此报告比率可达。

### 3.2 从有限指派得到算法类下界

[独立下界入口](../p5/analysis-check.md)核验给定输入上的全部可行指派。[组合证明](../../../library/ratio_bridge.py)用 `boundLink` 和 `objectiveLink` 核对该输入的有限表达式与族定义。任取一个全域可行输出关系，从该输入的非空输出集合取出一个可行指派，`classFloor` 即可应用全指派下界。

只有正基准实例上的下界与程序上界一致时，才生成 `worstInput` 和 `tightRatio`。前者证明该输入上存在执行且所有执行都取等号，后者同时给出达到系数的类成员和类内任何成员都不能改进该系数的证明。

## 4. 信任边界与回归

[当前入口](../../../library/performance.py)复用[两段循环的翻译规则](move-first.md)，仅覆盖指定双机程序结构、离线全动作契约及全域可行输出关系。Python 到 Lean 的翻译仍受信任。程序实现对应和位复杂度保持开放。分支不等式由 Lean 的 `omega` 核验，尚未生成可单独重放的线性组合证书。程序与阈值来自给定源码，本次核验未搜索阈值。

[专项测试](../../../tests/test_performance.py)覆盖删去分支、篡改支配式、混用选择器、以单条轨迹替换类下界、预算不足及组合核验超时。

```powershell
python -B -m unittest tests.test_performance
```
