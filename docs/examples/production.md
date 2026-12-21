# 生产排程与费用流重构

> 写作日期：2026-12-20
>
> 范围：在合成订单上核对交付规则、模型变换、修复授权和目标次序。

以下命令从仓库根目录运行。环境和工具链见[命令指南](../guides/commands.md)。

## 1. 识别总产能检查遗漏的条件

三笔订单各需两件，至少两件必须在第一班完成。`late` 场景第一班只能生产一件，第二班可生产五件。虽然总数为六，原任务仍不可行。检查哪一条约束在松弛表示中消失。

```powershell
python -B -m frontends.production examples/production/task.json --case late
python -B -m frontends.production examples/production/task.json --case repair2
```

**从违例追到原文。** 按[条款核对命令](../guides/commands.md#24-排程模型对照和知识检索)重放 `late`。松弛模型的 `missing_hard` 列出 BR03。原模型的 `/constraints/10` 指向订单 H 在第二班额外产能上的分配，返回点把 1 件安排在该位置。若更换场景，即使条款相同也要重新绑定快照。基本场景的松弛解恰好可行，仍须保留交期规则缺失的记录。

## 2. 在授权的修复任务中比较方案

`repair2` 允许两班都购买额外产能。先最小化费用，再在同费方案中最小化变动。应核对最低费用 14、变动 2、两班各补一件。不能用修复任务的可行解覆盖原任务的不可行结论。

```powershell
python -B -m frontends.knowledge --task examples/production/task.json --case repair2 --group H B C --verify
python -B -m frontends.cooperate --case repair2 --reference absolute --tolerance 0/1
```

比较整数分配与费用流时，检查锁定量、交期、解码后的决策及两个目标。费用相同仍可能对应不同排程。见[规则和枚举对照](../legacy/p5/production-case.md)、[重构证据](../legacy/p5/reformulation.md)与[协同求解](../legacy/p5/portfolio.md)。合成结果不能代替业务授权、线上回放或发布。

## 3. 两个情景是否能共用同一份排程

沿用 [B14 输入](../../examples/production/task.json)的需求、交期、锁定和零采购条件。A、B、C 的两班正常产能分别为 $(3,3)$、$(2,4)$、$(3,4)$。[投影器](../../library/allocation/fixed.py)令三笔订单的第一班数量分别为 $h,b,c$，每项介于 0 到 2。第二班取补数，两个采购列恒为零。令 $q=h+b+c$，则产能要求为 $6-u_2\le q\le u_1$。交期和锁定分别保留 $h\ge 2$ 和 $h\ge 1$ 两条规则。只请求可行性，BR06 的字典序最优性未纳入本次证明。

[运行命令](../guides/commands.md#240-固定决策与语义对应)分别核对原模型每个情景的 1000 种交货分配，以及简化模型的 27 个点。A 与 B 共同要求 $q\ge 3$ 且 $q\le 2$，因此没有公共解。B 与 C 共同允许 $(h,b,c)=(2,0,0)$，对应 H 在第一班、B 和 C 在第二班全部完成。

Lean 证明范围是简化后的固定任务。原模型到简化任务的对应使用 Python 穷举，不能据此批准采购或上线。快照变化须独立核验。[决策安全](../theory/decision-safety.md#32-在-b14-上区分事前承诺和事后重排)给出逐情景的独立复核方式。

## 4. 按事件重放一次产能变化

**产能变化后，旧解的费用证明仍留在历史中，当前采用资格需要重新判断。** 按[事件命令](../guides/commands.md#248-重放生产决策事件)运行。下面的时间相对 06 时 00 分，以秒计。完整事件见[输入文件](../../examples/production/events.json)。

Table 4-1-1. 合成事件的关键检查。

| 到达时间 | 事件编号 | 应观察到的结果 |
| --- | --- | --- |
| 1805 | `early` | 采购方案尚不可见 |
| 1820、1821 | `A` | 正常采用一次，同编号重试不重复采用 |
| 1831 | `keep` | 新请求超时，已批准的当前计划仍可续用 |
| 1840 至 1850 | `reserve`、`made`、`updated` | 锁定 C 的一件，H 的重复完成确认只计一件，保留原最优下界 |
| 2101、2103 | `old`、`stop` | 第一班产能下降，旧解违反 BR02，停止采用并转人工 |
| 2110 | `earlier` | 迟到信息修订区间 $[1950,2050)$，复核 `inFlight`。当前场景仍是 `loss2` |
| 2111、2112 | `original`、`secondOnly` | 直接求解和仅加购第二班均不可行 |
| 2113 | `weaker` | 只比较费用会漏掉变动目标，宿主拒绝 |
| 2120 至 2124 | `new`、`pending`、`C` | 修复费用 14，变动 2。采购批准前停发，两项批准后模拟采用 |
| 2140、2141 | `tooLate`、`keepRepair` | 新候选已超时，仅能续用原来批准的同一任务方案 |
| 2152、2400 | `manual`、`expired` | 撤销采购批准后不能回退，快照过期后不得采用 |

审批记录直接引用对应 `plan` 结果的 `digest`。修改输入后，先运行到该候选再核对审批。旧批准不能自动沿用。`proof.scope` 限于合成采用条件。真实身份验证、实际执行时限与业务系统回执仍需另行验收。
