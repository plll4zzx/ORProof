# 双机调度与作业车间

> 写作日期：2026-12-22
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

## 4. 原版双机程序的扫描证明

**问题。** [MoveFirst](../../examples/program/move_first.orp) 中真正执行的初始化和扫描，能否满足[调度定理](../../formal/ORProof/Allocation.lean)对第一件作业的要求？[程序证明](../../library/p7/ScheduleStart.lean)使用原程序的定型指令。给定任意自然数 $n$ 和非负整数工时向量 $p$，只有前 $n$ 项进入输入单元。空向量直接返回空排程。非空时按以下步骤核对。

1. 从实际初态分配计划和负载向量，初始化循环变量，计算并写入 $B=\max(\max_j p_j,\lceil\sum_j p_j/2\rceil)$。求和与最大值共用[逐项归纳](../../library/p7/StackAggregates.lean)。
2. 每次检查下标、循环断言和下降量。若 $2B<3p_k$，按旧状态同时写入选中的下标和循环终点。否则将下标加一。
3. 用实际指令片段实现抽象扫描的每一步，复用 `Allocation.scanSound`。到达分配循环时，选中的 $j$ 满足 $j<n$，并且所有作业都不超过阈值，或 $2B<3p_j$。

**等号为什么重要。** 输入 $[1,2,3]$ 时 $B=3$。第二件作业恰在阈值上，原版继续扫描，选中第三件。若把严格不等号改成含等号的不等号，就会选中第二件。此时仍有第三件超过阈值，第二件却不满足严格条件，已有定理不能用于这个选择。

```sh
python -B -m unittest -v tests.test_stack_aggregates tests.test_p7_schedule_start tests.test_move_first
```

[定理测试](../../tests/test_p7_schedule_start.py)以空实例读取过程表，在定理中对长度和工时重新作全称量化。它核对程序键、定理陈述和依赖，逐一修改除数、阈值和并行写入，要求原证明失效。[完整执行树对照](../../tests/test_stack_aggregates.py)另核对六组给定输入的所有动作与成本。删掉一个非首选分支仍保留首选结果时也必须拒绝。

**剩余范围。** 任意长度的栈机证明到分配循环入口为止。还需证明每轮的作业下标、最轻负载过程、全部允许动作、并行回写和最终输出都与抽象调度对应，才能将相对指定基准的 $4/3$ 性能保证用于整个定型程序。文本解析、宿主控制流提取和解释器对应单独复核。
