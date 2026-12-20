# ORProof 背包动态规划与分支搜索核验

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P4-02 的 0-1 背包库定理、实际表格核验、分支搜索对照和实例证据重放。

## 1. 两种算法共用最优性契约

[模型](../../../examples/knapsack.json)允许非负整数重量、整数价值和非负整数容量。每件物品只能取一次。[表格程序](../../../examples/program/knapsack_dp.orp)和[分支搜索程序](../../../examples/program/boxes.orp)共享同一个绑定实例的[决策契约](../../../examples/contracts/decision.json)，并使用同一[计算模型](../../../examples/program/pack_analysis.json)。

在项目根目录使用[指定的 Lean 工具链](../../../formal/lean-toolchain)运行以下命令。首次执行保存两份程序记录，重放时重新执行、比对记录并重建证明。

```powershell
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m library.knapsack
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $r = python -B -m library.knapsack --replay $file | ConvertFrom-Json
    $r.status
    $r.table_exit, $r.search_exit | Format-Table coverage, conclusion, objective
    $r.cost | Format-List
} finally {
    Remove-Item -LiteralPath $file
}
```

对[五件物品](../../../examples/items.json)应得到 `optima_checked`，两个出口都报告最优值 15。`same_point` 单独记录两份指派是否相同。有多个最优解时，两种方法可以返回不同的指派。

Table 1-1-1. 两种证明使用的证据

| 出口 | 数学证据 | 该实例的工作量 |
| --- | --- | --- |
| `table_exit` | Lean 检查每个表项、回溯选择以及该决策相对所有可行指派的最优性 | 66 个表格单元，其中 55 个为递推更新 |
| `search_exit` | Python 重新核验[整数盒覆盖、区域界与剪枝](../p2/box-search.md) | 49 次区域转移 |

这两个计数的单位不同。容量 $W$ 的数值决定表宽，$n(W+1)$ 次递推更新不能说明运行时间对二进制输入长度为多项式。该输入按当前编码计 71 位。

## 2. 数学证明与程序的连接

### 2.1 任意规模的递推与回溯

令 $D(i,c)$ 表示前 $i$ 件物品在容量 $c$ 下的最大价值，物品下标从 0 开始。初始行 $D(0,c)=0$。若 $w_i>c$，则 $D(i+1,c)=D(i,c)$。否则

$$
D(i+1,c)=\max\{D(i,c),D(i,c-w_i)+v_i\}.
$$

[Lean 库](../../../formal/ORProof/Knapsack.lean)中的 `Rows` 仅要求表在 $0\le i\le n$ 和 $0\le c\le W$ 内满足递推。`splitLast` 将可行指派分为跳过和取用两类。两类的前缀都只需物品数和剩余容量即可使用归纳假设。`upper` 据此证明表项上界。`witness` 证明回溯得到合法的二元指派，价值恰好等于表项。`solve` 对递归定义的表给出任意规模最优性定理。

回溯时，只有当前行严格改善上一行才取用物品。价值相等时跳过。重量为零时容量保持不变，物品编号仍然严格下降。

### 2.2 实际运行的表格

[比较入口](../../../library/knapsack.py)先核对问题类型、容量约束、目标表达式和方向。它从重新执行的轨迹读取表格初始化和按行写入的位置与值。后端重建三项具体定理。

1. `rowsOK` 核验第一行和每一个递推单元，包括最终回溯没有访问的单元。
2. `recoveryOK` 检查每个输出分量与指定的平局规则一致。
3. `solutionOK` 证明输出满足原容量与二元约束、价值等于最终表项，并支配该输入的任意可行指派。

通用执行记录中的 `certificate.table.exit` 保留独立穷举检查的原始状态。对非空物品集，穷举预算为 1 时通常得到 `enumeration_limit`。比较入口使用额外的 Lean 证明签发 `table_exit`，不修改原始状态。任一方法无法完成核验时不会报告两种方法一致。

## 3. 反例与可信依赖

容量 4、单件重量 2、价值 3 时，若在升序扫描中把 `previous - w[i]` 改成 `previous + stride - w[i]`，容量 4 的单元会读到同一行容量 2 的结果。该单元写入 6，正确值为 3。报告会保留执行断言失败及首个错误单元。Lean 也会拒绝错误表格。

```powershell
python -B -m unittest tests.test_knapsack_proof tests.test_cost
```

[测试](../../../tests/test_knapsack_proof.py)覆盖空集、零重量、负价值、并列最优解、篡改轨迹、变更目标和 Lean 不可用。输入翻译和 Python 执行记录仍受信任。Lean 的任意规模定理适用于数学递推及回溯。对给定 `.orp` 源码目前核验具体运行，尚未证明任意输入上的实现细化。
