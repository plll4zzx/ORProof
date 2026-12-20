# ORProof 程序计量与背包动态规划

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P2-04 的解释器计量、输入编码与 B02 背包对照。对应[详细设计第 7.2 和 9.4 节](../../detailed-design.md)。

## 1. 同一契约下比较三种算法

[递归程序](../../../examples/program/knapsack.orp)、[动态规划](../../../examples/program/knapsack_dp.orp)与[整数盒分支搜索](../../../examples/program/boxes.orp)共用背包模型、数据和最优性契约。五件物品、容量 10 的输入上，三者都得到价值 15。分支搜索用覆盖证书核验实例最优性，其余两个程序的出口使用独立枚举检查。

### 1.1 运行对照

在项目根目录运行以下脚本。`--profile` 包装单条执行记录，另列解释器和出口核验的墙钟时间。报告可交给 `--replay`，核验器只使用内部的执行记录，重新计算各项确定性计数。

```powershell
$task = @("examples/knapsack.json", "examples/contracts/decision.json", "examples/program/pack_analysis.json")
$options = @("--data", "examples/items.json", "--dialect", "orproof.program.text.v1", "--profile")
foreach ($name in "knapsack", "knapsack_dp", "boxes") {
    $r = python -B -m frontends.program @task "examples/program/$name.orp" @options | ConvertFrom-Json
    $e = $r.execution
    [pscustomobject]@{
        program = $name
        value = $e.exit.objective
        bits = $e.cost.input.bits
        updates = $e.cost.phases.compute.vector_updates
        steps = $e.counts.steps
        solver_calls = $e.counts.solver_calls
        run_ns = $r.wall_ns.execute
        check_ns = $r.wall_ns.check_exit
    }
}
```

### 1.2 数值规模和输入长度

[计量器](../../../core/program/cost.py)按问题声明顺序计算参数载荷长度。向量长度由类型及已编码的参数确定。自然数 $x$ 采用 $x+1$ 的 Elias gamma 编码，长度为 $2\lfloor\log_2(x+1)\rfloor+1$ 位。另一种模式采用一元编码，长度为 $x+1$ 位。整数额外计一位符号，有理数按最简分子和正分母分别计量，布尔量占一位。模型与程序源码未计入输入载荷。

Table 1-2-1. 固定一件物品，改变容量 $W$。中间两列只列容量字段。

| 容量 | 二进制编码位数 | 一元编码位数 | 表更新次数 |
| ---: | ---: | ---: | ---: |
| 3 | 5 | 4 | 4 |
| 15 | 9 | 16 | 16 |
| 255 | 17 | 256 | 256 |
| 1023 | 21 | 1024 | 1024 |

对 $n$ 件物品和整数容量 $W$，该程序分配 $(n+1)(W+1)$ 个表项，在计算阶段写入 $n(W+1)$ 个表项。五件物品例子的完整输入占 71 位，表中有 66 个位置，填表写入 55 次。恢复选中物品又写入 3 次。容量以二进制表示时，按容量数值计的更新次数不能直接推出输入位长的多项式时间界。

## 2. 怎样避免重复取用物品

程序按行存表。第 $i+1$ 行只读取第 $i$ 行的状态。对能装下的物品，比较跳过它和使用它一次两种结果。回溯从最后一行开始，每步回退一行，只有价值严格增加时才将该物品记入解。最后检查总重量及恢复价值与终表值的一致性。

把读取的上一行错误地换为当前行，按容量升序填表，就可能重复取用同一件物品。容量 4、重量 2、价值 3 的单物品例子会得到错误表值 6，恢复后只能得到价值 3。[破坏性测试](../../../tests/test_cost.py)要求报告 `E_ASSERT`，阻止提交这个出口。

## 3. 计数和证明的边界

- `phase` 标记预处理、训练、查询、本地计算、后处理和内部验证。未标记时默认计入本地计算。辅助过程沿用调用方阶段。阶段由源码指定，所有阶段都参与总预算检查。
- `counts` 列出基本块、读取、写入、比较、索引赋值、外部求解器调用及区域工作量。`region_work` 采用区域核验器的内部单位，含区间项展开和区域遍历。三个背包程序都没有调用外部求解器，故调用次数为零。外部调用计费见[在线决策指南](online.md)。
- `cost` 提供按阶段、循环和语句的计数。`peak_frames` 是最大调用深度，`peak_local_vector_cells` 是同时保留的局部向量槽位总长度峰值。它不含输入、存储对象开销、临时复制、搜索树和证书，不能用于估计进程峰值内存。
- `wall_ns` 记录本次执行和出口核验耗时，不含进程启动、文件解析及编译。机器负载会影响结果。内部 `verify` 阶段属于算法程序，宿主独立核验另计。
- `orproof.program-execution.v3` 在 v2 的确定性计量之外绑定[解释器版本与默认策略](../p3/refinement.md)。旧程序的 `orproof.execution.v1` 和 v2 记录仅按旧字段重放。当前结果保留 `complexity=open`，动态规划的族定理、递推式证明和外部服务计费仍待实现。
