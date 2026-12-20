# ORProof 外部求解与数值恢复

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P4-06 的 Z3 离散求解适配器、外部数值记录、原问题重验与 Lean 证据。

## 1. 从整数流到可重放证书

[最小费用流模型](../../../examples/backend/flow.json)有四个节点。按 $0\to1,\ 0\to2,\ 1\to2,\ 1\to3,\ 2\to3$ 排列五条弧。[输入](../../../examples/backend/network.json)要求从节点 0 向节点 3 输送 4 个单位，每个节点的流出量减流入量等于其供给。每条弧的流量必须是非负整数且不超过容量。

[求解适配器](../../../core/backends/discrete.py)先调用 Z3 求整数候选，再用剩余预算求线性松弛的对偶乘子。两次求解各自保留状态。ORProof 在原模型上逐条核验流量，并使用[线性松弛规则](lp-relaxation.md)检查有理乘子。只有费用与已证界相等时，才能输出原问题的最优解证书。

### 1.1 运行与重放

在项目根目录运行。启动本地求解器需要可选依赖 [z3-solver](../../../requirements-backend.txt)，离线重放只使用保存的记录。默认核验还需要项目的 [Lean 工具链](../../../formal/README.md)。

```powershell
.\.venv\Scripts\python.exe -m pip install -r requirements-backend.txt
```

以下命令先求解整数问题与对偶问题，保存完整报告，随后在不调用求解器的环境中重建证明并导出契约出口。

```powershell
$model = "examples/backend/flow.json"
$data = "examples/backend/network.json"
$base = @($model, "--data", $data)
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = .\.venv\Scripts\python.exe -B -m frontends.backend @base
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $r = python -B -m frontends.backend @base --replay $file | ConvertFrom-Json
    $r | Format-List status, conclusion, bounds
    $r.point.f
    $out = python -B -m frontends.backend @base --replay $file --python-only --emit exit
    [System.IO.File]::WriteAllLines($file, [string[]]$out, [System.Text.UTF8Encoding]::new($false))
    $check = python -B -m frontends.contract $model examples/contracts/decision.json --data $data --exit $file | ConvertFrom-Json
    $check.exits | Format-Table coverage, conclusion, objective
} finally {
    Remove-Item -LiteralPath $file
}
```

预期流量为 $[3,1,2,1,3]$，费用为 $3+3+2+5+3=16$。`kernel_evidence_checked` 表示 Lean 通过了本次列出的命题。`conclusion` 为 `optimal`，上下界均为 16。最后一步使用独立的区域证书核验器，报告 `region_proof` 和 `optimal`。

### 1.2 选择证据

Table 1-2-1. [命令行入口](../../../frontends/backend.py)的输入与输出。

| 参数 | 行为 |
| --- | --- |
| `--emit mapping` | 不调用后端，列出能力、作用域、列顺序、非零列、约束来源与预计规模 |
| `--timeout-ms 10000` | 设置两次外部求解共享的毫秒预算，默认值为 10000 |
| `--candidate-only` | 跳过对偶搜索，只核验候选可行性和费用 |
| `--emit raw`、`--response 文件` | 导出或导入原始观测，保留求解状态、费用和界 |
| `--emit certificate`、`--replay 文件` | 保存原始响应及摘要，按当前模型重放证书或完整报告 |
| `--emit proof` | 有已验对偶见证时导出区域证书 |
| `--emit exit` | 最优性闭合后导出解和区域证书 |
| `--python-only` | 仅做 Python 精确核验，跳过 Lean |

求解器报告 `unsat` 时，仅有该状态无法签发不可行证明。超时、后端缺失或候选数值不确定时，保留原始记录和仍可独立核验的事实。仅有可行点时返回 `feasible`，仅有已核验的界时返回 `bound`，两者均缺少时返回 `unknown`。无效对偶乘子会在 `dual` 中记录拒绝原因。

## 2. 分数候选如何恢复

[浮点示例](../../../examples/backend/fractional.json)是手工构造的观测，第一条弧为 `"2.9999999"`，后端声称最优并报告界 16，但没有提供对偶乘子。沿用第一节的 `$base` 运行以下命令。

```powershell
$r = python -B -m frontends.backend @base --response examples/backend/fractional.json | ConvertFrom-Json
$r.certificate.response.status
$r.recovery.before.maximum
$r.recovery.after.maximum
$r | Format-List status, conclusion, objective, bounds
```

恢复后最大残差为 0，原问题精确费用为 16。此时只能报告 `feasible` 和上界 16。声称的最优性和浮点下界仍留在原始记录中。

### 2.1 解释原始响应

`orproof.backend-response.v1` 的 `scope` 必须与当前实例、列和行映射、费用单位匹配。`--unit` 默认取 `cost`。`backend` 标明名称和版本，`status` 与 `details` 保存原始状态和诊断。`objective` 和 `bound` 使用原目标方向。`dual` 可为空，或给出与映射行顺序一致的精确有理乘子。

Table 2-1-1. `precision` 决定 `values` 各坐标和两个报告值的表示。

| 取值 | 表示 | 核验含义 |
| --- | --- | --- |
| `exact` | 整数或 `{"rat":[分子,分母]}` | 按有理数读取 |
| `binary64` | 有限十进制数字字符串 | 转为二进制浮点后取该机器值的精确分数 |
| `interval` | 有序的两个有理端点 | 整个闭区间须能恢复到同一整数 |

设第 $j$ 个原决策坐标下界为 $l_j$，`scale` 为正数 $s$，响应值为 $v_j$。解码公式为 $x_j=l_j+s v_j$。原单位下的整数容差 $\epsilon$ 满足 $0\le\epsilon<1/2$。只有解码区间 $[a_j,b_j]$ 对某个整数 $k_j$ 满足下式，才生成该坐标的候选。

$$
k_j-\epsilon\le a_j\le b_j\le k_j+\epsilon.
$$

跨越容差阈值的区间保持未知。原始记录的区间和浮点误差来源未经证明，不能仅凭这些记录推断真实最优值。[数值核验器](../../../core/backends/numeric.py)对生成的整数点重新检查原决策域、全部硬约束和目标。`before` 与 `after` 保留各行的残差上界和是否满足关系，严格小于约束在等号处即使残差为零也不成立。

例如，$10^6x\le999999$ 在 $x=0.999999$ 处恰好成立。即使容差允许取整为 1，新点也会违反原约束，必须拒绝。

## 3. 信任与规模边界

[Lean 核验入口](../../../formal/backend.py)对解码偏移、缩放、整数容差、原约束及费用生成定理。提供有效对偶时，再检查原行到松弛的映射、对偶恒等式和整数界。上下界相等时生成 `recoveredOptimal`。求解器状态不作为证明前提。数字解析和 Lean 翻译仍在信任边界内，报告只覆盖当前实例。

当前适配器支持有界整数决策、静态索引和仿射约束。矩阵展开前按列数、行数、坐标基和系数单元估算规模，每单元按 64 字节估算。超过工作量限制时停止。估计不包含求解器内部内存。后端超时参数约束求解调用，转换与建模也消耗共享预算。原问题重验和 Lean 重放单独计时。当前尚未实现进程级强制取消或总内存限制。

[回归测试](../../../tests/test_backend.py)包括最小费用流、背包最大化、分数覆盖、错误取整、跨阈值区间、伪造界、证书篡改和零预算。使用安装了可选依赖的虚拟环境可运行所有后端测试。

```powershell
.\.venv\Scripts\python.exe -B -m unittest tests.test_backend
```
