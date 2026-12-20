# 背包的两种精确算法

> 写作日期：2026-12-20
>
> 范围：从候选点核价到动态规划和完整搜索的最优性核验。

以下命令从仓库根目录运行。环境和工具链见[命令指南](../guides/commands.md)。

## 1. 检查决策和原始目标

[输入](../../examples/items.json)有五件物品，容量 10。候选 `[1,1,0,1,0]` 使用重量 $2+3+5=10$，价值 $3+4+8=15$。第一条命令核对点，第二条按独立契约核对最优出口。

```powershell
python -B -m frontends examples/knapsack.json --dialect orproof.problem.v1 --data examples/items.json --point examples/pack.point.json
python -B -m frontends.contract examples/knapsack.json examples/contracts/decision.json --data examples/items.json --exit examples/contracts/pack.exit.json
```

## 2. 保留契约，换一种求解方法

```powershell
python -B -m library.knapsack | ConvertFrom-Json | Select-Object status,table_exit,search_exit
```

预期 `optima_checked`。动态规划检查表项递推和回溯，分支搜索检查区域覆盖、界和剪枝。两者最优值均为 15。即使费用相等，也应独立检查各自的决策。表格更新次数和区域转移次数不能直接相除得出加速倍数。

对容量 $W$、物品数 $n$，表格更新次数为 $n(W+1)$，这里的 $W$ 表示数值。输入按二进制编码时，不能据此宣称关于输入位长的多项式时间。详见[计量记录](../legacy/p2/cost-and-dp.md)与[证明重放](../legacy/p4/knapsack-proof.md)。

## 3. 核对嵌套循环与回溯记录

[表格任务](../../examples/tasks/pack-table.json)与[递归任务](../../examples/tasks/pack.json)共用问题、数据、契约、分析和引理库。程序与可编辑位置各自绑定。先核对局部义务，再按第 2 节的方法检查执行表格与分支搜索。

```powershell
$task = "examples/tasks/pack-table.json"
$file = Join-Path $env:TEMP ("orp-table-" + [guid]::NewGuid().ToString() + ".json")
$result = python -B -X utf8 -m frontends.task run $task --prove --report $file | ConvertFrom-Json
if ($LASTEXITCODE) { throw "Table verification failed" }
$result.proof.local.goals | Where-Object status -eq "open" | Select-Object path,kind
python -B -X utf8 -m frontends.task replay $task --prove --report $file --expect $result.digest
```

本例三处循环分别遍历物品、容量和回溯行。26 条局部义务中 24 条可自动证明。回溯时的容量保持和最后的价值断言仍需要表格递推及选取规则。实例最优值为 15。实例成立不关闭这两条通用义务。

第 2 节的专用表格核验另从执行记录提取 `backtrack.usage`，按行号从小到大记录为 `[10,8,5,5,0,0]`。程序从行 5 走到行 0，因此实际累计重量依次为 0、0、5、5、8、10。`trace_checked` 表示该序列及最终选择满足 Lean 的回溯关系。若只核对候选向量，`backtrack.status` 保持 `open`。[反例](../../tests/test_knapsack_proof.py)中程序返回正确向量却漏记已用重量，核验器拒绝该表格回执。
