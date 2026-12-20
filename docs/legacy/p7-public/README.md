# 公开基准阶段的设计与验收归档

> 写作日期：2026-12-20
>
> 范围：2026-12-20 调整语言研发优先级前的工作区文档。

## 1. 这份档案可以回答什么

这里保存调整前的设计、台账和四份公开实验报告。旧版计划第 6 节记录当时为什么先做调度重放和选址选型。现行决策以[顶层设计](../../architecture.md)、[详细设计](../../detailed-design.md)和[开发计划](../../implementation-plan.md)为准。阶段归档不代表 P7-04 或生产验收已经通过。随后完成的[版本回归](../README.md#7-原整数模型和证据合并的回归)与[跨网络评价](../README.md#8-公开选址实验的收尾记录)单独登记。

### 1.1 设计依据

[需求](requirements.md)保留原有问题范围。[架构](architecture.md)和[详细设计](detailed-design.md)保留旧分工与证据接口。[工作包计划](implementation-plan.md)与[当时台账](development-status.md)一起阅读，便于区分计划和已有证据。

### 1.2 如何复用实验

Table 1-2-1. 用旧实验检验语言能力。

| 记录 | 以后重放什么 | 不能据此推断什么 |
| --- | --- | --- |
| [顶点覆盖](p7.md) | 固定保证，替换证明路径，核对前提 | 精确搜索在所有规模都正确 |
| [作业车间](benchmarks.md) | 同一轨迹更换下界、预算和程序的差别 | 开发集重测代表新问题表现 |
| [容量选址](facility.md) | 原解恢复、单位、下界回传和区域覆盖 | 证明目标必然忠实于输入文件 |
| [固定预算选型](facility-selection.md) | 两次启动的开销、证据合并与失败留存 | 两种策略在其他网络上必然优劣相同 |

## 2. 版本边界

这九份文件来自同一次工作区整理，含未提交内容。原有相互引用指向本目录，其他相对路径已按新位置调整。代码和专项指南的链接用于定位，所指内容可能继续变化。复现实验应使用报告指定的冻结摘要、输入和工具链。命令的工作目录仍为项目根目录。

文档分目录后，涉及移动目标的链接和下列摘要已同步更新。历史试验及其证据文件保持原样。

Table 2-1-1. 归档副本的 SHA-256，按 UTF-8 和 LF 换行计算，包含归档提示与修正后的链接。

| 文档 | 摘要 |
| --- | --- |
| [requirements](requirements.md) | `c2177e2f2c8a830de1fea1d81193a7cd7435480ea9abff61fed75048ac588628` |
| [architecture](architecture.md) | `16a673abc7e1c753b9917e2ff10f4b8083d304440099848f2fb46e4fd0e575a5` |
| [detailed-design](detailed-design.md) | `e732cc7ce5b1106fb5a6f0fe679f0498f236ff84f5e93320ba5c07d641cada6d` |
| [implementation-plan](implementation-plan.md) | `c671cc60910bafd931906ae26086803866f5e4a2d38c3cb5e326f84507ca0ac7` |
| [development-status](development-status.md) | `d4465e3d0cd2cae6b1efc5dc8f2e85b760dd856c93b1087f06e8853bd788fb9b` |
| [p7](p7.md) | `f977994b76d7e95a01e7f557422bd4830c47019e95ab41a769cc84d23a30631a` |
| [benchmarks](benchmarks.md) | `9aacaac492566068da8efa86a5c9735dcfaa705ab7808d797cfb86ef8f3393d7` |
| [facility](facility.md) | `ba4ab9615ccb92a4cf84015797a4189b49821fc9dc7524777860a7bd2ca5b9d3` |
| [facility-selection](facility-selection.md) | `78bd1698bb7a47efa484aa3ee151116425d906e952b3c83a0c8b9e7824e939de` |
