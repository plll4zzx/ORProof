# 双机调度与作业车间

> 写作日期：2026-12-20
>
> 范围：由反例修订算法、核对性能界，以及在公开实例上重放启发式结果。

以下命令从仓库根目录运行。环境和工具链见[命令指南](../guides/commands.md)。

## 1. 在原契约下重放违例

双机离线调度的基准 $B$ 是最长工时与半总工时向上取整的较大值。空输入取零。[任务](../../examples/analysis/b01.json)要求每条合法执行的最大完工时间 $C$ 满足 $3C\le4B$。先比较两份程序在同一输入上的所有允许动作。

```powershell
$task = @("examples/two_machines.json", "examples/analysis/b01.json", "examples/analysis/offline.json")
$flags = @("--dialect", "orproof.program.text.v1", "--data", "examples/analysis/bad_order.json", "--explore")
python -B -m frontends.program @task examples/program/greedy.orp @flags
python -B -m frontends.program @task examples/program/move_first.orp @flags
```

第一条程序在 `[1,1,2]` 上得到 $C=3,B=2$，这是预期反例，退出码为 1。第二条把首个超过阈值的大作业提前。比较动作和出口，确认任务与数据没有变化。

## 2. 从保证反推阈值并核对紧性

```powershell
python -B -m frontends.investigate
python -B -m frontends.analysis examples/two_machines.json examples/analysis/b01.json examples/analysis/offline.json --data legacy/models/three_jobs.json --class-lower
```

令 $t$ 为相对 $B$ 的阈值。小作业分支需要 $1+t/2\le4/3$，恢复首件负载条件后，另一分支可用 $2-t\le4/3$。两者给出 $t=2/3$。再看 `[2,2,2]`，任意分配都使一台机器至少承担 4，基准为 3。该下界与已证程序上界共同给出相对指定基准的紧性。若改为相对最优值，此实例比值为 1。详见[算法分析](../theory/algorithm-analysis.md)与[研究过程档案](../legacy/p5/investigation.md)。

## 3. 区分程序族定理和公开实例

```powershell
python -B -m tests.p7.jsp_replay
python -B -m tests.p7.jsp_audit
```

在与[当前冻结说明](../legacy/README.md#10-文档路径与验收基线迁移)一致的干净副本中运行。第一条独立复算 52 次执行，第二条核对版本选择和留出结果。两者涉及作业车间的有限样本。不能把双机调度定理移用到该问题。见[公开作业车间记录](../legacy/p7-public/benchmarks.md)。
