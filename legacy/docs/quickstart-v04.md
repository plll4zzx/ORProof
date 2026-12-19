# ORProof 0.4 使用指南：从目标反推调度策略

> 写作日期：2026-12-20  
> 范围：双机调度模板的参数推导、局部证书、训练反例和固定输入下的增量验证。命令从原型目录 `legacy/` 运行。只有 SMT 检查需要 Z3。

## 1. 收紧保证会怎样改变算法

两台相同机器处理一组非负整数工时的作业。以最长工时和平均负载向上取整的较大值为下界 $B$，目标是把完工时间控制在 $\rho B$ 以内。参数 $t$ 决定是否把一件工时超过 $tB$ 的作业移到队首。

[新版任务](../tasks/derive.json)声明可改动的处理顺序、放置条件和策略选项，无需填写任何参数不等式。先检查两种质量要求，再让搜索器比较候选。

```powershell
python -B orproof.py derive tasks/derive.json --target 3/2
python -B orproof.py derive tasks/derive.json --target 4/3
python -B orproof.py synthesize tasks/derive.json --target 4/3
```

Table 1-1-1. 默认模板在不同目标下的搜索行为。

| 目标系数 | 充分阈值区间 | 取最大阈值时的行为 |
| --- | --- | --- |
| $3/2$ | $[1/2,1]$ | $t=1$，维持输入顺序 |
| $4/3$ | $[2/3,2/3]$ | 存在超过 $2B/3$ 的作业时，先安排其中一件 |
| $5/4$ | 空 | 该组充分条件无法给出候选 |

`derive` 只做局部推导。省略目标时，示例任务在推导出的充分条件下最小化 $\rho$，得到 $4/3$。这只说明该证明路径能达到的最小系数。全体算法的下限需要另外证明。

`synthesize` 还会搜索和评价策略。目标为 $5/4$ 时，以工作量下界为参照，工时 $[2,2,2]$ 的八种分配能独立证明最优值为 4，而 $B=3$，因此族要求被否定。改用 `--reference optimum` 后，推导仍用 $B$ 作为保守下界，原反例失效，结果为 `unknown`。

## 2. 检查参数从哪里来

### 2.1 修改算法模板

任务中的 `program` 是一段受限的放置模板。默认配置如下。

```json
{
  "order": "promote",
  "where": "h[machine] + job <= cap"
}
```

`order` 可设为 `input` 或 `promote`。前者保留输入顺序，后者允许提前处理第一件或最大的一件超阈值作业。`where` 由 [0.3 表达式解析器](../orproof_core/ir.py)检查，左侧必须能化为当前负载加上正整数 $k$ 倍的当前工时，右侧为容量 `cap`。实际更新只累加一次工时。导出程序用整数交叉相乘表达有理数比较。

可在内存中修改模板并立即观察结果。

```python
from orproof import load
from orproof_core.synthesis import derive_task

task = load("tasks/derive.json")
for order, k in [("input", 1), ("promote", 1), ("promote", 2)]:
    task["program"] = {"order": order, "where": f"h[machine] + {k} * job <= cap"}
    search = derive_task(task)["search"]
    print(order, k, search["rho"], search["threshold_interval"])
```

输入顺序得到 $3/2$，提前处理得到 $4/3$。把 $k$ 改为 2 后，守卫为新作业预留双倍空间，充分系数变成 $11/5$，阈值为 $4/5$。这个改动用于检验推导是否依赖程序，不能据此推断实际调度成本更高。

### 2.2 从放置条件消元

当 $B=0$ 时，所有工时为零。否则以 $B$ 为单位，令 $a,b$ 表示两台机器当前负载，$q$ 为待放作业工时，$z=\min(a+kq,b+kq)$ 是至少一台机器能接受该作业所需的容量。只要 $z\le\rho$，就存在合法动作。因为 $k\ge 1$，任何合法动作也满足实际负载上限。

[调度引理](../orproof_core/derive.py)提供 $q\le 1$、$a+b+q\le 2$ 和非负性等前提。[消元器](../orproof_core/projection.py)用 Fourier–Motzkin 消元消去 $a,b,q$，记录原始不等式的非负组合。每个分支选取一条充分上界。默认 $k=1$ 时，结果如下。

Table 2-2-1. 推导出的三条上界。

| 分支 | 额外前提 | 可复核的推导 |
| --- | --- | --- |
| 首件 | 机器为空 | $z\le a+q\le 1$ |
| 小作业 | $q\le t$ | $2z\le a+b+2q\le 2+t$ |
| 后续大作业 | 先放过一件大作业，把其所在机器记作 $a$，故 $a\ge t$ | $z\le b+q\le 2-a\le 2-t$ |

最小化这三条上界的最大值，后两条在 $t=2/3$ 相交。改为输入顺序后，不能使用大作业已提前放置的前提。

### 2.3 不运行消元器也能复核

```powershell
python -B orproof.py derive tasks/derive.json --verify results/derived-conditions.json
python -B orproof.py derive tasks/derive.json --target 4/3 --out my-proof.json
python -B orproof.py derive tasks/derive.json --target 4/3 --verify my-proof.json
```

第一条命令复核[随项目提供的证书](../results/derived-conditions.json)。后两条针对显式目标，输出文件必须尚不存在。任务身份包含目标，默认的最小化任务与显式指定 $4/3$ 的任务有不同身份。

每行按系数之和不大于零表示，键 `1` 表示常数项。复核时从任务重新构造前提，检查分支覆盖和非负乘子，核对所得直线并重算区间。修改乘子、前提、区间或任务会导致检查失败。`scope=local_derivation` 只确认这些局部推导。循环是否始终建立上述前提、实现与模板是否等价仍需单独证明。

## 3. 让反例参与候选筛选

```powershell
$r = python -B orproof.py synthesize tasks/derive.json --program-out my-program.json | ConvertFrom-Json
$r.search.feedback.data
$r.search.feedback.counterexample
$r.search.candidates | Select-Object regression, score, status
python -B orproof.py check models/two_machines.orp my-program.json --data models/five_jobs.json
```

当 $t=1$ 不在充分区间内时，系统先尝试维持输入顺序。它最多查看训练枚举的前 128 项，对非空输入检查所有允许动作。示例中，作业 $[1,1,2]$ 的前两次选择为 $[0,1]$，此时两台机器的负载均为 1，最后一件放到任何一台都会超过 $8/3$。

`search.feedback` 保存试验程序、输入和可重放的动作。搜索器先重放失败，再用原输入对每个新候选重新检查所有动作。只有通过者才进入训练评分。预算内没找到反例时不会产生证明。留出输入只在策略冻结后使用。

示例在 340 个训练输入中选出优先提前最大作业、再选轻载机器的策略。相对原顺序轻载基线，5,120 个留出输入中有 42 个改善、5,068 个持平、10 个退步。追加 `--nonworse` 后，只在基线超出目标时重排，11 个改善、5,109 个持平、零退步。这些数据用于回归检查，不能外推到未知输入分布。

## 4. 修改算法后重验哪些目标

以下命令使用安装了 [Z3 依赖](../requirements-smt.txt)的环境。当前程序放在前面，`--compare` 指定旧版。

```powershell
$r = ..\.venv\Scripts\python.exe -B orproof.py check models/two_machines.orp algorithms/place-unguarded.json --data models/unit-pair.json --smt --compare algorithms/place.json | ConvertFrom-Json
$r.induction.incremental.reused.Count
$r.induction.incremental.rechecked.Count
$r.failed.id
```

删除守卫后，旧版 39 个目标中复用 14 个，重验 25 个。若只把选轻载改成选重载，仅两条评分表达式的检查失效。命令行在同一进程内先证明旧版。连续编辑的 Agent 可保留 [InductionSession](../orproof_core/smt.py)，逐次调用 `session.check(program)`。

仅在模型、输入、状态类型与向量长度、目标名称、前提和结论都一致时复用上一版的有效结论。反模型、超时和未决目标会重验。命令行始终重新检查当前程序的可达路径。SMT 给出的反模型可能不可达，不能直接用作运行反例。

## 5. 当前边界与验收

0.4 的自动推导只支持上述双机模板。手工修改导出的任意 0.3 循环后，请使用 `check` 检查实例。现有推导证书不能直接认证修改后的程序。[旧任务](../tasks/schedule.json)仍支持显式条件。任意规模的循环归纳和实现细化保持开放。

[0.4 验收测试](../test_v04.py)涵盖修改守卫、伪造证书、隔离留出集、重放反例和多轮编辑。标准库环境会跳过依赖 Z3 的测试。

```powershell
python -B -m unittest
..\.venv\Scripts\python.exe -B -m unittest
```
