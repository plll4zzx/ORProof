# ORProof 外部求解与数值恢复

> 写作日期：2026-12-20
>
> 范围：Z3 离散求解适配器、外部数值记录、原问题重验与 Lean 证据。

## 1. 接入外部求解器

### 1.1 检查映射与运行条件

先在仓库根目录检查变量排列、原单位、行来源和模型规模。查看映射不调用求解器。运行 Z3 需要安装[固定依赖](../../requirements-backend.txt)，默认核验还需要 [Lean 工具链](../../formal/README.md)。

```powershell
$model = "examples/backend/flow.json"
$data = "examples/backend/network.json"
$base = @($model, "--data", $data)
python -B -m frontends.backend @base --emit mapping
python -B -m frontends.backend @base
```

[适配器](../../core/backends/discrete.py)先求整数候选，再在剩余预算内尝试生成对偶乘子。检查器回到原模型核对决策和费用。若有可用对偶证据，还要核对松弛映射与界方向。完整的保存、离线重放和出口核验见[历史操作记录](../legacy/p4/backend.md#11-运行与重放)。

### 1.2 选择证据

Table 1-2-1. [命令行入口](../../frontends/backend.py)的输入与输出。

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

[浮点示例](../../examples/backend/fractional.json)是手工构造的观测，第一条弧为 `"2.9999999"`，后端声称最优并报告界 16，但没有提供对偶乘子。沿用第一节的 `$base` 运行以下命令。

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

跨越容差阈值的区间保持未知。原始记录的区间和浮点误差来源未经证明，不能仅凭这些记录推断真实最优值。[数值核验器](../../core/backends/numeric.py)对生成的整数点重新检查原决策域、全部硬约束和目标。`before` 与 `after` 保留各行的残差上界和是否满足关系，严格小于约束在等号处即使残差为零也不成立。

例如，$10^6x\le999999$ 在 $x=0.999999$ 处恰好成立。即使容差允许取整为 1，新点也会违反原约束，必须拒绝。

## 3. 信任与规模边界

[Lean 核验入口](../../formal/backend.py)对解码偏移、缩放、整数容差、原约束及费用生成定理。提供有效对偶时，再检查原行到松弛的映射、对偶恒等式和整数界。上下界相等时生成 `recoveredOptimal`。求解器状态不作为证明前提。数字解析和 Lean 翻译仍在信任边界内，报告只覆盖当前实例。

当前适配器支持有界整数决策、静态索引和仿射约束。矩阵展开前按列数、行数、坐标基和系数单元估算规模，每单元按 64 字节估算。超过工作量限制时停止。估计不包含求解器内部内存。后端超时参数约束求解调用，转换与建模也消耗共享预算。原问题重验和 Lean 重放单独计时。当前尚未实现进程级强制取消或总内存限制。

[回归测试](../../tests/test_backend.py)包括最小费用流、背包最大化、分数覆盖、错误取整、跨阈值区间、伪造界、证书篡改和零预算。使用安装了可选依赖的虚拟环境可运行所有后端测试。

```powershell
.\.venv\Scripts\python.exe -B -m unittest tests.test_backend
```
