# 双机调度、作业车间与班次衔接

> 写作日期：2026-12-22
>
> 范围：由反例修订算法、核对性能界，在公开实例上重放启发式结果，以及用同一组引理检查班次衔接。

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

**本节范围。** 扫描定理只给出分配循环的入口条件。以下把它与实际分配、返回和原契约相连。

## 5. 任意长度下的分配和保证

[任务清单](../../examples/p7/schedule/task.json)绑定[原问题](../../examples/two_machines.json)、[原契约](../../examples/analysis/b01.json)、[程序](../../examples/program/move_first.orp)、输入与分析。令 $n$ 为作业数，$p$ 为任意非负整数工时向量，$m$ 为排程。令 $B$ 为第 4 节的下界，$C(p,m)$ 为两台机器负载的较大值。

**结论。** 对每个 $n,p$，定型程序能启动，所有合法选择都在有限深度内返回，且至少有一条完整执行。每条执行的返回向量都对应一个二元排程 $m$，满足

$$
0\le B,\qquad
\forall y\in\{0,1\}^n,\quad 0\le B\le C(p,y),\qquad
3C(p,m)\le 4B.
$$

因此空输入和全零输入返回的费用均为零。工时重复、恰在阈值上和两机负载相等都允许。证明分三步。

1. [分配循环](../../library/p7/SchedulePlacement.lean)把选中作业移到首位，将它之前的作业顺移一位，其余位置不变。正反下标映射和负载记账共同保证每项只计一次。每次按实际过程表进入 `Least` 并返回。并列时两个动作都允许，首选编号较小的机器。并行更新从同一个旧状态读取计划、负载与工时。
2. [容量推导](../../formal/ORProof/Allocation.lean)用已分配工时和当前作业不超过 $2B$，以及首次放置、当前作业不超过阈值或某台机器已承载大作业等条件，推出新负载的三倍不超过 $4B$。负载单调性保证大作业带来的下界保持。归纳结束后按原作业下标还原负载。
3. [契约证明](../../library/p7/ScheduleRatio.lean)在每个分量满足 $0\le m_i\le1$ 后，证明原目标中的有符号 $1-m_i$ 与自然数减法相同。对每个竞争解也要作此核对。最终定理 `ORProof.ScheduleStack.sourceRatio` 的类型由原问题与契约生成。

按[命令指南](../guides/commands.md#26514-核对含选择的程序族)重建证明和重放报告。[对照测试](../../tests/test_p7_schedule_placement.py)改动了重排、过程返回、并列动作、计划下标和工时下标。删掉并列时的第二个动作，样例仍选择 $[0,1,1]$。旧证明在动作集合对应处失效。这说明旧证明不能原样复用，修改后是否仍满足近似界需要另证。

源文解析、定型和控制流提取仍受信。Python 解释器的全输入对应、算法类成员资格和通用成本上界均须另验。

## 6. 能接上的班次是否都被考虑了

[衔接任务](../../examples/p7/connection/task.json)允许选择一对班次，也允许不选。前段结束时刻不晚于后段开始时刻就可以衔接。两段收益相加，放弃收益为零。[原问题](../../examples/p7/connection/problem.json)用两个二元向量表示选择，要求两边选中的数量相同且至多为一。

[程序](../../examples/p7/connection/connection.orp)先按前后班次生成兼容表，再扫描表选取总收益最高的正收益组合。命中标记 3 时，程序断言前段已经结束。两次扫描的下标不同，列数由后段班次数决定。证明使用与[背包恢复](knapsack.md#143-为什么恢复时不会扣成负数)相同的标记引理。收益不增加时保留旧选择，所有组合都无利可图时返回两个零向量。

[样例](../../examples/p7/connection/trips.json)有 3 个前段和 2 个后段。第二个前段在时刻 12 结束，第二个后段恰在时刻 12 开始。两段合计收益 $8+6=14$。如果把写入条件从 `<=` 改为 `<`，最好的剩余组合只有 $3+9=12$。两版都能证明标记为真的组合可行。遗漏一个同刻衔接组合仍会使最优性失败。

[运行和重放](../guides/commands.md#26518-检查跨循环的标记读取)时查看实例证明及 29 条局部义务。[回归测试](../../tests/test_p7_connection.py)还按班次对直接枚举，检查空输入、放弃、并列和同刻衔接。实例核验使用现有的有限决策入口，样例有 32 份二元赋值。这份任务的结论只针对给定实例。

### 6.1 程序族的最优性

[程序族任务](../../examples/p7/connection/family-task.json)保留问题、程序和样例，换用对所有合法输入要求最优的契约。Lean 从[建表](../../library/p7/ConnectionTable.lean)、[扫描](../../library/p7/ConnectionScan.lean)一直推到[返回两个向量](../../library/p7/ConnectionExit.lean)。`ORProof.Connection.sourceOptimal` 证明定型栈程序对任意班次数都能终止，有唯一通过检查的执行报告，返回的方案可行，收益不低于原问题的任何可行解。两边任一为空、收益为负或存在并列都包括在内。

[同一证明包](../../library/p7/ConnectionFamily.json)支持收益相等时保留旧组合或改选新组合。两版各有唯一执行，不要求两版返回同一个最优解。[对照测试](../../tests/test_p7_connection_family.py)给出三种在样例上仍返回 14 的错误修改。

| 修改 | 换输入后的结果 | 最先需要重证的步骤 |
| --- | --- | --- |
| 收益多出至少 2 才更新 | 唯一可选组合收益为 1，程序却放弃 | 新旧收益比较 |
| 内层下降量改为 `2 - b` | 后段有 3 班时违反下降条件 | 循环继续和退出 |
| 把所选后段固定写到下标 1 | 后段只有 1 班时越界 | 两个向量的同步写入 |

见[两次扫描的证明](../language/proofs.md#2218-两次扫描怎样证明最优性)和[重放步骤](../guides/commands.md#26519-核对班次衔接的程序族)。此处仍信任源文解析和控制流提取。任意输入下 Python 解释器与定型栈语义的对应另验。

### 6.2 同样大小的输入会执行多少步

令 $n$ 为前段班次数，$m$ 为后段班次数，$E$ 为定型栈报告中的指令事件数。[成本目标](../../library/p7/ConnectionGoal.lean)先于证明库载入。[程序证明](../../library/p7/ConnectionExit.lean)给出

$$
n(8+6m)+12 \le E \le n(8+11m)+13.
$$

两次扫描每行各有 4 步进入和退出。第一遍每格 3 至 4 步，第二遍每格 3 至 7 步。此外，初始化和切换共 6 步，两遍各做一次最终判断，生成向量、检查是否选中和返回共 4 步。选中时再用 1 步同步写入两个向量。因此没有前段时仍有 12 步。没有后段时还要逐行进出。

**两行三列。** 两个前段都在时刻 1 结束，三个后段都在时刻 0 开始，全表不兼容，执行 64 步。把两个结束时刻都改成 0，前段收益设为 $[0,3]$，后段收益设为 $[1,2,3]$，每次都更新，执行 95 步。这两组输入分别达到上下界。

[对照测试](../../tests/test_p7_connection_family.py)把目标和证明中上界的常数同时从 13 改成 12。两份声明仍匹配，只有步数定理失效。这里的步数衡量指令事件数，一次填充向量和一次标量赋值各算一步。读取、写入、比较次数与实际运行时间需要分别核对。
