# ORProof 问题变换与解恢复

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P4-05 的有限整数实例、变换链、目标回传、Lean 核验与原契约重放。

## 1. 从原问题的保证反推证据

[原问题](../../../examples/transform/problem.json)在 $1\le x\le3$ 上最小化 $6(x+\mathrm{base})+13$。[输入](../../../examples/transform/data.json)指定 $\mathrm{base}=4$。[变换链](../../../examples/transform/chain.json)先令 $u=\mathrm{base}-1,\ y=x+1$，再令 $v=u-1,\ z=y+1$。中间问题的费用为 $3(y+u)+5$，终点问题的费用为 $z+v$。

在项目根目录运行以下命令。规划阶段只需要原模型、输入、变换链和希望得到的保证。

```powershell
$src = "examples/transform/problem.json"
$data = "examples/transform/data.json"
$base = @($src, "--data", $data, "--plan", "examples/transform/chain.json")
$p = python -B -m frontends.transform @base --goal optimal --emit obligations | ConvertFrom-Json
$p.obligations | Format-Table transform, rule
$p.target_data
$p.target_requirements
$p.source_checks
```

这里 `verified` 为 `false`。两段变换各需正向覆盖与反向恢复。终点输入为 $v=2$，需要一个下界和一个可行点。最后还要检查原问题的上下界相等。若缺少恢复程序，单靠终点最优解也无法沿这条路径完成原任务。

Table 1-1-1. 原问题为最小化时的充分路径。终点的对偶界在最小化时为下界，在最大化时为上界。

| 原目标 | 每段所需的规则 | 终点证据与附加条件 |
| --- | --- | --- |
| `lower` | `forward` | 对偶界 |
| `infeasible` | `forward` | 不可行证明 |
| `upper`、`feasible` | `recovery` | 可行点 |
| `optimal` | 两个方向 | 对偶界、可行点，回传后原问题上下界相等 |
| `loss` | 两个方向 | 对偶界、可行点和仿射保证，正向合成斜率严格为正 |
| `equivalent` | 两个方向 | 两个合成费用函数均为恒等函数，首尾方向和单位相同 |

原问题为最大化时交换表中 `lower` 和 `upper` 的规则。`equivalent` 表示两端有相同的最优值界，允许一个原决策有多个表示。此时可以提交 `{"bound":null,"point":null,"loss":null,"infeasible":false}`，无需给出具体最优点。`inspect` 用于查看已有证据能推出哪些结论。

## 2. 声明变换并核验组合

`orproof.transform-chain.v1` 的 `problems` 存放目标问题声明，`source` 保留给宿主。`links` 按正向顺序排列。每段都声明两端的 `problem`、`unit` 和 `box`。`box` 为 `null` 表示完整决策域。中间端点必须具有相同的问题、参数实例、方向、区域与单位。首端还要与宿主的 `--unit` 和 `--box` 匹配。

`requires` 和 `input_map` 只能读取带 `src_` 前缀的源参数。映射后，目标问题重新绑定参数并检查假设。`relation` 是可同时读取两端参数与决策的布尔表达式。`forward.map` 读取源决策并生成目标决策，`recovery.map` 沿反方向计算。两种映射均可读取两端参数。决策向量支持整向量复制和 `["tabulate","i",表达式]` 逐项生成。

### 2.1 区分关系与程序

为统一方向，令最小化问题的 $g=f$，最大化问题的 $g=-f$。每段的 `cost` 给出斜率非负的有理仿射函数。以下量词只遍历该端区域内的可行点。

- `forward` 要求每个 $x$ 都有满足关系的 $y$，使 $F(g_Q(y))\le g_P(x)$。若 `forward.map` 为 `null`，核验器在有限域中为每个 $x$ 寻找见证。
- `recovery` 要求每个 $y$ 经过指定程序生成满足关系的 $x$，使 $g_P(x)\le R(g_Q(y))$。恢复必须提供可执行映射。
- 整个 `forward` 或 `recovery` 为 `null` 时，该段不具备对应能力。缺少任一段的恢复时，报告中原决策保持空值。

组合后的关系要求存在满足每段关系的可行中间点。费用函数按 $F_1(F_2(t))$ 和 $R_1(R_2(t))$ 组合。本例两个方向均有 $2(3t+5)+3=6t+13$。终点[最优见证](../../../examples/transform/optimal.json)给出 $z=3$ 和下界 5。恢复先得到 $y=2$、费用 20，再得到 $x=1$、费用 43。原下界也为 43。

### 2.2 重放与契约出口

```powershell
$src = "examples/transform/problem.json"
$data = "examples/transform/data.json"
$base = @($src, "--data", $data, "--plan", "examples/transform/chain.json")
$proof = @("--target", "examples/transform/optimal.json", "--goal", "optimal")
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m frontends.transform @base @proof
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $r = python -B -m frontends.transform @base @proof --replay $file | ConvertFrom-Json
    $r.status
    $r.result.path | Format-Table point, objective
    $out = python -B -m frontends.transform @base @proof --replay $file --emit exit --python-only
    [System.IO.File]::WriteAllLines($file, [string[]]$out, [System.Text.UTF8Encoding]::new($false))
    $checked = python -B -m frontends.contract $src examples/contracts/decision.json --data $data --exit $file | ConvertFrom-Json
    $checked.exits | Format-Table coverage, conclusion, objective
} finally {
    Remove-Item -LiteralPath $file
}
```

预期 Lean 返回 `kernel_transform_checked`，契约出口报告 `transform_chain`、`optimal` 和 43。重放核对当前宿主、目标、变换链和终点证据，重新计算费用与结论。`--emit exit` 仅用于完整原域、默认单位和 `optimal` 或 `infeasible` 目标。契约核验器采用 Python 精确重放，并对照恢复点检查提交的决策。

`--target` 也接受 `{"region_proof":...}`，其中放入完整终点实例上的[区域证书](region-proofs.md)。核验器从证书提取已证界、点或不可行性，支持[线性松弛见证](lp-relaxation.md)产生的节点界。

## 3. 近似损失如何经过费用偏移

设正向与恢复合成函数为 $F(t)=at+b$ 和 $R(t)=ct+d$，其中 $a>0,\ c\ge0$。终点证明 $g_Q(y)\le\rho L+\delta$，其中 $L$ 为归一化下界，$\rho\ge1,\ \delta\ge0$。对任意原可行点 $x$ 有 $aL+b\le g_P(x)$，因此恢复点 $\hat x$ 满足

$$
g_P(\hat x)\le\frac{c\rho}{a}g_P(x)+c\delta+d-\frac{c\rho}{a}b.
$$

[近似见证](../../../examples/transform/approximate.json)取 $z=4$，费用为 6。沿用第一节的 `$base` 运行以下命令。

```powershell
$r = python -B -m frontends.transform @base --goal loss --target examples/transform/approximate.json | ConvertFrom-Json
$r.status
$r.result.bounds
$r.result.normalized_loss | ConvertTo-Json -Depth 5
```

原问题区间为 $[43,49]$。取 $\rho=6/5,\ \delta=0$ 时，得到 $g_P(\hat x)\le(6/5)g_P(x)-13/5$。`normalized_loss` 保留常数项。`bounds`、`objective` 和 `path` 按各自问题的原始方向报告。该仿射不等式本身不授予通用近似比保证。

## 4. 核验范围

[变换与组合](../../../core/transforms/model.py)生成证明义务。[精确核验器](../../../core/transforms/lift.py)逐段枚举有限决策域，检查所有声明的规则。`--limit` 默认允许 100000 次候选指派检查，关系见证搜索按每次申请的完整区域大小计费。超预算时命令报告 `unknown`。`--python-only` 跳过 Lean，成功时报告 `instance_checked`。

[Lean 组合定理](../../../formal/ORProof/Transform.lean)覆盖关系复合、恢复复合、界传递和不可行性。[实例翻译器](../../../formal/transform.py)将有理费用统一缩放到整数，生成参数、关系、映射、费用与原目标定理并审计公理。翻译器仍在信任边界内。当前翻译限于静态索引、每端至多 64 个决策标量、每个编码器至多 4096 个展开项、每段至多 64 个关系选择。非线性表达式可能无法由当前策略证明。实例成功时问题族保证仍为 `open`。

[回归测试](../../../tests/test_transform.py)覆盖单向松弛、仅恢复、等值多表示、区域错配、目标方向切换、偏移篡改和原契约重放。

```powershell
python -B -m unittest tests.test_transform
```
