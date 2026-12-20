# ORProof 从已证候选中选择算法

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P5-03 的训练比较、冻结选型、单轮留出评价、停止原因与独立重放。

## 1. 两个候选都满足保证时如何选择

[双机契约](../../../examples/analysis/b01.json)要求所有合法选择都满足 $3C\le4B$。[扫描补丁](../../../examples/synthesis/scan.patch.json)改变作业处理顺序。[第二份补丁](../../../examples/synthesis/constant.patch.json)把合法机器之间的评分改为常量。解释器按升序扫描机器，评分相同时保留先遇到的机器。两种评分在此例中得到相同的默认选择，常量评分省去了对机器编号的读取。

[评价协议](../../../examples/synthesis/evaluation.json)明确先比较完工时间，再比较读取次数。初始程序和两个初始阈值为 1 的版本都被真实反例排除。剩余两个版本的阈值均为 $2/3$，各自通过了参数证书和程序族上界核验。

### 1.1 训练和留出结果

Table 1-1-1. 先按输入取最差合法路径，再在输入之间等权平均。

| 比较对象 | 数据 | 平均完工时间 | 平均读取次数 | 结果 |
| --- | --- | --- | --- | --- |
| 按机器编号评分 | 训练集 | $2$ | $347/3$ | 已证，未入选 |
| 常量评分 | 训练集 | $2$ | $338/3$ | 已证，入选 |
| 常量评分 | 留出集 | $17/3$ | $670/3$ | 评价完整 |

两个版本在训练集上的平均读取次数相差 3。该指标统计解释器事件，不能据此断言实际运行时间缩短。只有入选者使用[留出输入](../../../examples/synthesis/holdout.json)，因此不能据这组留出结果比较两者。示例数据公开，只演示协议和重放，不能作为独立发现或未见任务的证据。

## 2. 运行和重放

在项目根目录执行以下命令。`freeze` 不读取留出文件。`evaluate` 从已保存的训练前缀重建证明和选型，核对留出清单后只评价被冻结的版本。`run` 可在一次调用中完成这两步。

```powershell
$round = [guid]::NewGuid().ToString()
python -B -m frontends.select freeze --round $round
python -B -m frontends.select evaluate --round $round
python -B -m frontends.select replay --round $round --full
python -B -m frontends.select replay --round $round --emit-program
```

`replay` 重新核对同一批训练和留出记录。它只读取已归档的留出值，不接受新的评价结果。`--emit-program` 只在唯一入选、留出评价完整且重放成功时输出程序。多候选结果可在完整报告的 `freeze.programs` 中查看。训练筛选与单独的候选证明仍可使用[程序合成入口](synthesis.md)。

### 2.1 自定义协议

宿主用 `python -B -m frontends.select manifest` 在实验前生成任务与两组输入的编号。`--data` 可重复传入单个训练输入文件。`--held-out` 指定一个 JSON 数组文件。将编号按顺序填入协议，用 `--policy` 指定协议，用 `--patch` 按声明顺序指定补丁。任意一组内部重复、两组重叠、替换输入或改变顺序都会被拒绝。

`limits` 分别给出候选总数、每个输入的路径数、单次执行燃料和出口核验及推导限额。候选预算耗尽时，已经完成证明的版本仍可比较。未处理的版本留在 `freeze.remaining`。路径覆盖不全或执行状态未知的版本不进入训练排名。

每个指标单独取最差合法路径。最大化目标取最小值，最小化目标和成本取最大值。随后在输入之间取有理数平均值。指标可选 `objective` 及计算模型已声明的 `steps`、`reads`、`writes` 和 `comparisons`。

1. `lexicographic` 按 `metrics` 顺序比较，全部相等时按版本编号升序决定。
2. `pareto` 保留所有非支配版本，同分版本均保留。
3. `all` 要求指标列表为空，返回所有合格版本及各自证据。

## 3. 检查结论的适用范围

[选型逻辑](../../../core/synthesis/evaluation.py)只接收宿主核验器重新构造的证据。当前[调度入口](../../../frontends/select.py)检查 Lean 证明的程序、任务、契约、动作范围及计算模型。如果证明了更强的上界，还要检查它蕴含原要求。`freeze.proofs` 给出核验记录，`freeze.checkpoint` 保留补丁来源、训练路径、真实失败和推导证书。

`queue_exhausted` 指已提交的队列处理完毕。`candidate_budget` 指预算用尽。`no_proved_candidate` 表示本次没有取得合格版本。某条推导路径的 `no_sufficient_parameter` 只说明该组充分条件未找到合适参数。上述状态均不能证明整个算法类无解。

[宿主轮次记录](../../../core/synthesis/rounds.py)默认位于 `.tools/selection.sqlite`，也可通过 `--db` 指定。轮次名绑定协议、输入清单、任务、补丁、解释器和核验规则。宿主在运行前登记，冻结后才打开留出输入，开始执行前原子标记该轮已使用。执行中断时保留 `evaluating`，避免当作未评价的轮次重试。评价不完整会返回 `incomplete`，出现具体反例会返回 `inconsistent`。两种情况都保留原选择，禁止自动改选。

宿主负责保护数据库和留出数据。协议约束同一数据库中的同一轮次，无法阻止持有文件管理权限的人另建数据库或将公开数据带入下一轮。真实盲测需要独立的数据保管和访问控制。Lean 核验程序族数学保证，Python 执行器的一般细化和运行成本对应仍开放。

```powershell
python -B -m unittest tests.test_selection
```
