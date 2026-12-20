# ORProof 线性松弛与整数节点界

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P4-03 的有理数对偶见证、整数节点映射、Lean 核验和区域证书重放。

## 1. 分数最优值如何成为整数下界

[二元覆盖问题](../../../examples/lp/cover.json)要求 $2x_0+x_1\ge1$ 和 $x_0+2x_1\ge1$，目标为最小化 $x_0+x_1$。[LP 见证](../../../examples/lp/cover.witness.json)给出原始解 $(1/3,1/3)$ 和前两条约束各为 $1/3$ 的对偶乘子。两条变量上界的乘子为零。原始值与对偶值均为 $2/3$，因此松弛最优值为 $2/3$。

原决策的目标值是整数，故下界可向上取整为 1。还需要在原模型中核验[指派 $(0,1)$](../../../examples/lp/cover.point.json)，才可报告整数最优值为 1。只提交 LP 见证时，整数上界保持空值。

### 1.1 从生成到契约重放

在项目根目录运行以下命令。第一轮用 Lean 核验界的来源，第二轮从同一报告重建数学证明。随后导出[区域证书](region-proofs.md)并通过独立的 Python 契约核验器检查完整整数出口。该问题没有实例参数，契约入口的数据文件内容为 `{}`。

```powershell
$model = "examples/lp/cover.json"
$inputs = @($model, "--witness", "examples/lp/cover.witness.json", "--point", "examples/lp/cover.point.json")
$file = [System.IO.Path]::GetTempFileName()
$data = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m frontends.relaxation @inputs
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $r = python -B -m frontends.relaxation $model --replay $file | ConvertFrom-Json
    $r.status
    $r.transfer.lp.lower.rat
    $r.integer.bounds
    $proof = python -B -m frontends.relaxation $model --replay $file --emit proof --python-only
    [System.IO.File]::WriteAllLines($file, [string[]]$proof, [System.Text.UTF8Encoding]::new($false))
    $exit = python -B -m frontends.regions $model --proof $file --emit exit
    [System.IO.File]::WriteAllLines($file, [string[]]$exit, [System.Text.UTF8Encoding]::new($false))
    [System.IO.File]::WriteAllText($data, "{}", [System.Text.UTF8Encoding]::new($false))
    $checked = python -B -m frontends.contract $model examples/contracts/decision.json --data $data --exit $file --limit 1 | ConvertFrom-Json
    $checked.exits | Format-Table coverage, conclusion, objective
} finally {
    Remove-Item -LiteralPath $file, $data
}
```

预期 `kernel_bound_checked`，对偶下界编码为 `[2,3]`，整数上下界均为 1。最后的 `region_proof` 出口给出 `optimal`。`--limit 1` 将后备穷举限制在一个指派以内。

### 1.2 最大化与非根节点

不传见证时，[命令行入口](../../../frontends/relaxation.py)输出当前节点的变量顺序、每一行的来源和标准形 LP。准备见证时，`dual` 按行排列，`primal` 按列排列。两者均使用非负的平移后坐标或乘子。有理数用整数或 `{"rat":[分子,分母]}` 表示。分母不能为零，浮点数会被拒绝。

```powershell
$argsLP = @("examples/knapsack.json", "--data", "examples/items.json")
$map = python -B -m frontends.relaxation @argsLP | ConvertFrom-Json
$map.rows | Format-Table
$r = python -B -m frontends.relaxation @argsLP --witness examples/lp/pack.witness.json --point examples/pack.point.json | ConvertFrom-Json
$r.transfer.lp.lower.rat
$r.integer.bounds
```

[背包见证](../../../examples/lp/pack.witness.json)的标准形下界为 $-15$。原问题求最大值，故原方向上界为 15，与可行解价值一致。

`--box` 接受一个区间列表文件。每项为一个标量决策的闭整数区间，顺序见 `columns`。未指定时使用根区域。重放子节点证书需再次指定同一个节点。`--emit step` 生成可嵌入区域证明的 `relax` 步骤，子区必须通过 `cover` 等规则才能向上合成。`--emit proof` 要求根区域。

## 2. 节点映射与界回传

### 2.1 从原模型恢复 LP

[映射生成器](../../../core/search/relaxation.py)把节点 $l\le x\le u$ 内的决策映射为 $z=x-l$。最小化取 $s=1$，最大化取 $s=-1$。将原目标 $f$ 展开为 $s f(l+z)=k+c^\top z$，其中 $k$ 包含原目标常数和变量平移产生的常数。

标准形为

$$
\min_{z\ge0} k+c^\top z,\qquad Az\ge b.
$$

约束来自当前实例和节点。等式拆成正反两行，严格不等式先清除分母，再利用原变量的整数性收紧一个单位。每个坐标还增加 $-z_j\ge l_j-u_j$。证书中的方向、偏移、行、列、原问题、实例和区域身份必须与重新推导的内容一致。

### 2.2 只有对偶证据能给出这条下界

[有理数核验器](../../../core/math/linear.py)检查 $y\ge0$ 及 $r=c-A^\top y\ge0$。对任意松弛可行点，有

$$
(k+c^\top z)-(k+b^\top y)=y^\top(Az-b)+r^\top z\ge0.
$$

由此得到标准形下界 $L=k+b^\top y$。最小化时原问题下界为 $L$，最大化时原问题上界为 $-L$。当原目标类型为整数时分别向上、向下取整。有理目标保留精确分数。可选的原始向量独立检查非负性及每一行，只在两端值相等时证明 LP 最优。

## 3. 核验层次与限制

[Lean 生成器](../../../formal/relaxation.py)将有理向量表示为共用正分母的整数坐标，逐行清除分母，并使用[弱对偶与界传递定理](../../../formal/ORProof/Dual.lean)。

Table 3-1-1. Lean 声明与适用范围

| 声明 | 核验结论 |
| --- | --- |
| `gapIdentity`、`lpBound` | 所给乘子与列松弛量的组合恰好是目标差，任意有理可行点都满足该下界 |
| `mapOK` | 原节点每个可行指派均能映入 LP，归一化目标相等 |
| `transferred`、`checkedNode` | 恢复原方向下的整数节点界，包括允许的取整 |
| `primalOK`、`tightLP` | 需要原始可行见证，后者还需要原始值与对偶值相等 |

输入翻译仍受信任。Lean 检查单个整数节点的界。整棵区域证明的组合和整数可行点核价使用 Python 精确核验。`--python-only` 跳过 Lean，结果仅标记 `bound_checked`。后端不可用时保留独立的宿主结果并将内核状态标为 `unknown`。

当前支持仿射目标、仿射比较及合取、静态索引和有界求和。变量乘积或决策相关索引会被拒绝。Lean 入口限制为 64 个标量决策、128 条 LP 行和 4096 个展开项。该入口核验给定乘子，不搜索乘子。

[专项测试](../../../tests/test_relaxation.py)覆盖错误方向、目标偏移、跨区域滥用、缺失前提、负数取整、原始与对偶角色混用、平局剪枝以及篡改 Lean 目标。

```powershell
python -B -m unittest tests.test_relaxation tests.test_regions
```
