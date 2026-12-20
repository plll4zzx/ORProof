# ORProof 区段反转与旅行商局部最优性

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P4-04 的邻域声明、2-opt 改进、费用核验、最终中心的局优证明和预算停止。

## 1. 一个局部最优解可以比另一个更贵

[五城市模型](../../../examples/search/tour.json)用排列表示路线，固定城市 0 为起点，计入最后一座城市返回起点的费用。使用同一份[距离矩阵](../../../examples/search/distances.json)和[邻域契约](../../../examples/search/two_opt.json)，两条起始路线会产生不同的局部最优解。

Table 1-1-1. 两条起始路线的运行对照

| 初始顺序 | 费用变化 | 最终顺序 | 最后检查的邻居数 |
| --- | --- | --- | --- |
| [0、1、2、3、4](../../../examples/search/start.json) | 37 → 35 → 34 | 0、2、1、4、3 | 5 |
| [0、1、3、4、2](../../../examples/search/local.json) | 35 | 0、1、3、4、2 | 5 |

两条最终路线都没有严格改善的合法 2-opt 动作。第一条给出了比第二条更便宜的可行解，因此第二条路线的局优结论不能升级为全局最优。两次报告的 `global_optimality` 都为 `open`。全局最优性可以用[独立的搜索证书](region-proofs.md)核验。

### 1.1 运行和独立复验

从项目根目录使用[指定的 Lean 工具链](../../../formal/lean-toolchain)运行以下命令。先核验完整改进记录，再单独导出最终路线及对应邻域的证书。契约检查只需要核价 5 个候选邻居，无需枚举全部城市排列。

```powershell
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m library.two_opt --pricing symmetric
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $r = python -B -m library.two_opt --pricing symmetric --replay $file | ConvertFrom-Json
    $r.costs
    $r.kernel.status
    $r.exit.goals | Format-Table kind, status, checked
    $out = python -B -m library.two_opt --pricing symmetric --replay $file --python-only --exit-only
    [System.IO.File]::WriteAllLines($file, [string[]]$out, [System.Text.UTF8Encoding]::new($false))
    $checked = python -B -m frontends.contract examples/search/tour.json examples/search/two_opt.json --data examples/search/distances.json --exit $file --limit 5 | ConvertFrom-Json
    $checked.exits | Format-Table status, coverage, conclusion, objective
} finally {
    Remove-Item -LiteralPath $file
}
```

预期 `kernel_checked`，局优目标为 `proved`。契约的 `conclusion` 记录原问题可行性，邻域结论在 `goals` 中。仅凭出口证书无法推出先前经过哪些路线。

### 1.2 有限预算

```powershell
$partial = python -B -m library.two_opt --budget 7 | ConvertFrom-Json
$partial.status
$partial.evaluated
$partial.local
$other = python -B -m library.two_opt --start examples/search/local.json | ConvertFrom-Json
$other.costs
```

第一个命令先检查 5 个动作，接受改善后在新中心仅检查 2 个动作。此时费用为 35，局优保持 `open`。若部分扫描已经发现可行改善，当前中心的局优可判为 `refuted`。预算单位为搜索时检查的候选动作数，独立重放和内核核验的费用另计。未完成扫描不会导出完整局优出口。

## 2. 邻域定义和选择策略

[通用邻域模块](../../../core/search/neighborhood.py)在一个向量上反转闭区间 $[i,j]$。`first` 指定首个可改位置，`exclude_full` 控制是否排除整个可改后缀的反转。该声明可用于最小化和最大化，所有候选都在原模型中重验约束和目标。只有可行候选才能反驳局优。

在[旅行商库](../../../library/two_opt.py)中，$1\le i<j<n$，并排除 $i=1,j=n-1$。这对应选取两条不相邻的环边。$n\ge3$ 时共有 $n(n-3)/2$ 个动作。有向情形采用同一组反转，整条路线反向不在本邻域内。

程序每轮完整扫描，根据费用变化选择严格改善最多的动作，并列时按端点字典序选择。接受动作后重新核验可行性和整条路线费用，再以更新后的路线开始下一轮。证书逐轮绑定问题、实例、方向、中心及邻域。改变起点、动作定义、矩阵、选择策略或预算后不能沿用原运行记录。

## 3. 费用与证明范围

默认 `--pricing full` 重算整条路线，适用于非对称距离。`--pricing symmetric` 还检查完整距离矩阵的对称性，并比较两条边的费用差与完整核价。设反转前两条边为 $(a,u)$ 和 $(v,b)$，反转后边界变为 $(a,v)$ 和 $(u,b)$。只有内部反向的费用保持不变时，才能使用

$$
\Delta=d(a,v)+d(u,b)-d(a,u)-d(v,b).
$$

[Lean 库](../../../formal/ORProof/Reversal.lean)证明合法反转保持排列及固定起点，对称距离下内部反转费用相等，严格改善使非负整数费用的自然数度量下降。若原解已经满足 $sC\le L$ 且 $s\ge0$，费用不增的结果继承该不等式。原解的上界仍须独立提供。

[实例核验器](../../../formal/reversal.py)核验给定路线、每次接受的反转、费用和严格改善。完成扫描后，`localOK` 在 Lean 中量化全部合法端点，独立检查最终中心。使用对称公式时还核验矩阵对称性及边界公式。Python 负责输入翻译、选择策略和搜索预算的重放。`--python-only` 可仅执行 Python 核验。

[专项测试](../../../tests/test_two_opt.py)覆盖固定起点下的全部 24 条五城市路线、并列费用、跨中心证书、遗漏动作、非对称距离和预算停止。

```powershell
python -B -m unittest tests.test_two_opt
```
