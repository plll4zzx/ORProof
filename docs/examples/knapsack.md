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
