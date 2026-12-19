# ORProof 0.2 使用指南

> 写作日期：2026-12-19  
> 范围：双机调度任务、有限策略搜索、可重放证据与 0.1 兼容接口。以下命令从原型目录 `legacy/` 执行，只依赖 Python 标准库。

## 1. 先运行一次完整实验

### 1.1 让契约选择策略

```powershell
python -B orproof.py synthesize tasks/schedule.json
python -B orproof.py synthesize tasks/schedule.json --nonworse
```

[任务](../tasks/schedule.json)固定双机调度、输入范围、两条数学充分条件和四种候选策略。第一次调用返回 `selected`，可直接作为 `run` 的策略文件。第二次调用要求每个输入上的费用都不高于基准，并重新按组合后的训练费用排名。

基准按输入顺序将作业分配给当前轻载机器。两种首项规则分别选择第一件、最长的一件超过阈值的作业。两种机器偏好分别选择合法机器中较轻、较重的一台。首项不存在时保持原顺序。并列时优先原顺序靠前的作业或编号较小的机器。

Table 1-1-1. 任务文件默认数据下的结果。

| 设置 | 入选策略 | 改善 | 持平 | 退步 | 额外构造次数 |
| --- | --- | ---: | ---: | ---: | ---: |
| 默认 | 最长超阈值作业优先，再选轻载机器 | 42 | 5,068 | 10 | 0 |
| `--nonworse` | 先用基准，超限时用首个超阈值作业优先、轻载优先 | 11 | 5,109 | 0 | 11 |

训练集为工时 1 至 4、长度 1 至 4 的全部 340 个有序输入。固定胜者后，在长度 5 与 6 的 5,120 个有序输入上比较。默认策略训练费用总和为 1,783。非劣回退策略有两个候选并列，以任务中的排列顺序决胜。留出集属于公开回归样例，无法代表任意业务分布。

### 1.2 运行策略并核验证据

首轮可以直接使用仓库中[已导出的策略](../algorithms/synthesized.json)。下面的三条命令都不写文件。

```powershell
python -B orproof.py run models/two_machines.orp algorithms/synthesized.json --data models/five_jobs.json
python -B orproof.py compose models/two_machines.orp results/schedule-fast.json workload models/schedule.point.json --data models/five_jobs.json --decide
python -B orproof.py verify models/two_machines.orp results/schedule-combined.json --data models/five_jobs.json --decide
```

命令一在五作业样例上得到费用 7，已知最优值区间为 $[6,7]$。命令二依次核验旧树、总工时下界和一个费用为 6 的[独立可行解](../models/schedule.point.json)，区间从 $[3,7]$ 收紧至 $[6,7]$ 再到 $[6,6]$。命令三重放[组合证书](../results/schedule-combined.json)。后两条命令均不调用搜索器。最优性来自新见证与根下界相等，不能归功于第一条命令的策略。

下列命令将本次实验保存到新文件。新接口拒绝覆盖已有输出，请在再次保存时使用新的文件名。

```powershell
python -B orproof.py synthesize tasks/schedule.json --policy-out trial-policy.json --rows trial-rows.jsonl
python -B orproof.py run models/two_machines.orp trial-policy.json trial-proof.json --data models/five_jobs.json
python -B orproof.py verify models/two_machines.orp trial-proof.json --data models/five_jobs.json
python -B orproof.py compose models/two_machines.orp trial-proof.json models/schedule.point.json --data models/five_jobs.json --out trial-combined.json --decide
```

`--rows` 记录每个候选的训练结果以及冻结胜者的逐例留出结果。默认共 6,480 行。留出行包含分配、目标值、基准值、是否额外调用和纳秒计时。基准与候选分别计时，回退策略的耗时包含其内部运行的基准。计时随机器和负载变化。

## 2. 修改目标，观察搜索边界

### 2.1 改变比较对象与量词

设 $B$ 为最长工时和总工时一半向上取整两者的较大值，$C$ 为返回分配的最大负载，$\rho$ 为质量系数，$t$ 为作业阈值系数。调度器使用 $\rho B$ 作为负载上限，提前安排一件工时超过 $tB$ 的作业。

```powershell
python -B orproof.py synthesize tasks/schedule.json --target 3/2
python -B orproof.py synthesize tasks/schedule.json --target 4/3 --scope finite
python -B orproof.py synthesize tasks/schedule.json --target 5/4
python -B orproof.py synthesize tasks/schedule.json --target 5/4 --reference optimum
```

Table 2-1-1. 如何解读顶层状态。

| 输入 | 状态 | 能支持的结论 |
| --- | --- | --- |
| $3/2$，全族 | `candidate` | 阈值区间 $[1/2,1]$，选择 1。全族机器证明仍开放 |
| $4/3$，有限输入集 | `finite_verified` | 阈值只能取 $2/3$，已核验声明的全部有限输入 |
| $5/4$，相对 $B$ | `refuted` | 三个长度为 2 的作业，$B=3$，枚举 8 种分配得最优值 4 |
| $5/4$，相对真实最优值 | `unknown` | 上述证据只排除相对 $B$ 的要求，当前充分条件不够 |

有效的搜索请求即使返回 `refuted` 或 `unknown` 也正常退出。Agent 必须读取 `status` 与 `claims`，仅在存在 `selected` 时才能使用候选。非法输入和证书核验失败返回 `error` 并以非零状态退出。

### 2.2 自定义任务

复制 [schedule.json](../tasks/schedule.json)，修改以下字段。CLI 选项只覆盖当前调用，不会重写任务文件。

- `contract.scope` 可取 `family` 或 `finite`。有限输入域为训练集与留出集的并集。全族要求下，当前实现保留未证目标。
- `contract.reference` 可取 `workload` 或 `optimum`。后者在有限评价时使用独立的可达负载动态规划。合成仍使用工作量上限作为充分条件。
- `contract.rho` 可取 `minimize`、整数或精确分数字符串。禁止使用 JSON 浮点数。最小化只针对给定充分条件的包络。
- `contract.nonworse` 为布尔值。开启后若基准费用已在负载上限内，直接返回基准分配，否则执行新策略。
- `conditions` 中每行表示 $\rho\ge c+mt$，其中 $c$ 为 `intercept`，$m$ 为 `slope`。可以增加限制。调度库要求保留 `small` 与 `large` 两条经人工推导的条件，避免删掉前提后误用旧证明。
- `axes` 指定可用的 `pivot` 与 `preference`。系统取最大可用阈值，再对指定策略做笛卡尔积枚举。它不在连续区间中优化平均费用。
- `evaluation` 指定非负整数工时取值及两组互不重叠的序列长度。长度可为零。穷举规模按取值个数的长度次方增长，只适合小型实验。

报告中的 `parameter.conditions` 只核验精确有理不等式。`selected.execution` 只覆盖枚举输入。`implementation.refinement` 尚未形式化。具体算法与数学论证见[设计提案第 3.4 节](orproof-design.md)。

## 3. 参数化模型与证据组合

[参数化模型](../models/two_machines.orp)使用 `param n` 和 `param p[n]` 声明外部参数。后者校验整数向量长度。通过 `--data` 传入[五作业数据](../models/five_jobs.json)或[三作业数据](../models/three_jobs.json)。缺少参数、长度不匹配、额外字段和覆盖固定参数均会报错。旧式内联模型和分支搜索配置仍然可用。

`compose` 接受原有树证书、作用域匹配的证据包、关键字 `workload` 或单步 JSON 文件。可行点使用 `kind=point`。下例是一个局部区域的区间检查文件。

```json
{"kind":"interval","region":{"m[0]":[0,0]}}
```

局部区间只记入 `trace`。空的 `region` 表示整个原始区域。内核根据原模型计算界，拒绝把预测分数或自报的数值当作界。证据包记录问题、实例、方向和语义版本。用三作业数据重放五作业证据包会收到 `E_SCOPE`。身份匹配后仍须逐步重验，身份标记本身没有证明力。

```powershell
python -B -m unittest -v
```

测试覆盖旧版证书、错误证据、模型作用域、反例范围、策略枚举、非劣回退和导出的策略与证书。
