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

## 2. 在授权的修复任务中比较方案

`repair2` 允许两班都购买额外产能。先最小化费用，再在同费方案中最小化变动。应核对最低费用 14、变动 2、两班各补一件。不能用修复任务的可行解覆盖原任务的不可行结论。

```powershell
python -B -m frontends.knowledge --task examples/production/task.json --case repair2 --group H B C --verify
python -B -m frontends.cooperate --case repair2 --reference absolute --tolerance 0/1
```

比较整数分配与费用流时，检查锁定量、交期、解码后的决策及两个目标。费用相同仍可能对应不同排程。见[规则和枚举对照](../legacy/p5/production-case.md)、[重构证据](../legacy/p5/reformulation.md)与[协同求解](../legacy/p5/portfolio.md)。合成结果不能代替业务授权、线上回放或发布。
