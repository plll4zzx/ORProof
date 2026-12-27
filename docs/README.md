# ORProof 文档总览

> 写作日期：2026-12-27
>
> 范围：现行设计、语言规范、使用方法、历史证据，以及研究者和 Agent 的维护规则。

## 1. 从哪一份文档开始

[English quick start](guides/quickstart.md) · [中文入门](guides/compose.md) · [项目进度交接](guides/handoff.md)

继续开发请读[用多类难题检验通用能力](implementation-plan.md#117-用多类难题检验通用能力)和[三项自主研究实验与并行开发计划](implementation-plan.md#116-三项自主研究实验与并行开发计划)。交付条件见[升级方案](implementation-plan.md#115-稀疏证明算法研究与执行核验升级方案)。既有基线见 [M4.17 原文证明与求解联合计划](implementation-plan.md#114-m417-原文证明与求解联合计划)。通用程序、模型变换与独立未见题的评价方法见 [M4.16 三阶段实施方案](implementation-plan.md#1132-m416-三阶段实施方案)。

研究定位见[自主研究的成功判据](requirements.md#18-agent-自主研究的成功判据)。外部对照见[LLM4MIP 八题](implementation-plan.md#1139-八个公开实例的分组复核)和[实验 E1 至 E8](implementation-plan.md#11310-实验顺序与结论边界)。

要用自己的算法复核原保证，请看[通用组件与自动核验](guides/compose.md)。首次试用请看[预览版快速体验](guides/preview.md)。只需 Python 3.11 即可运行三个算法并找到反例，配置 Lean 后可以进一步核对全输入保证。

**[工程整理 R1 至 R8](development-status.md#18-工程整理与兼容性复核)已有定向验收记录。** [目录职责](guides/maintenance.md)说明新实现、研究实验、测试和旧版复核的位置。程序从[统一入口](guides/agent.md#1720-统一检查执行和证明)开始。先看[最新状态](development-status.md#11-里程碑进度)，再看[验收条件](implementation-plan.md#11-怎样阅读计划)。M5 暂缓，M4.7 和 M4.8 的独立验收仍待办。

[研究与基础设施分工](architecture.md#15-研究决策和基础设施的边界)与[失败归因](detailed-design.md#13-失败归因和对照输入)适用于全部实验。历史版命令及结果按[阶段档案](legacy/README.md)复核。

M1 至 M5 表示用户能力的交付顺序。R、Q 和 S 分别追踪功能、质量和安全需求，P、F0 和 I1 用于定位工作包，B 用于定位验收问题。旧工作包的案例可复用，里程碑按独立退出条件判定。

**交付时**，用[九层验收矩阵](implementation-plan.md#52-九层验收矩阵)和[五份验收清单](implementation-plan.md#53-五个里程碑的必交成果)逐项核对。每层最低目标为 80%，单项缺证据不能靠平均分补足。另按[安全需求](requirements.md#8-安全需求)和[安全验收条件](implementation-plan.md#55-安全验收与阻断条件)逐项核对[安全台账](development-status.md#5-安全需求台账)，适用安全项须 100% 通过。

了解非线性、凸、随机、在线、多目标优化、动态规划与大规模分解，先查[目前支持到哪一步](development-status.md#13-七类扩展的现状)，再查[各自的验收任务](implementation-plan.md#67-七类扩展怎样进入路线)。

Table 1-1-1. 根目录的六份长期文档。

| 文件 | 回答的问题 | 什么时候更新 |
| --- | --- | --- |
| 本总览 | 去哪查、冲突怎样处理 | 文档职责或目录变化 |
| [需求规格](requirements.md) | 使用者需要什么，哪些行为不得接受 | 经确认的需求或验收条件变化 |
| [顶层设计](architecture.md) | 数学基础、对象关系和可信边界是什么 | 基础假设或架构决策变化 |
| [详细设计](detailed-design.md) | 如何表示、执行、核验和搜索 | 语义、接口、失效关系变化 |
| [开发计划](implementation-plan.md) | 先做什么，怎样验收 | 依赖、顺序或退出条件变化 |
| [开发状态](development-status.md) | 当前实现了什么，有何证据 | 每次交付、复验或发现缺口 |

## 2. 按任务取用资料

### 2.1 理论与语言

[算法分析](theory/algorithm-analysis.md)解释比较对象与紧性。[研究方法](theory/research-methods.md)解释如何选择推导路径。[决策安全](theory/decision-safety.md)用两个案例区分情景覆盖、证据失效与采用条件。[相关工作](theory/related-work.md)记录外部研究依据。

按[数学项与类型](language/mathematics.md)、[问题与变换](language/modeling.md)、[程序与动作](language/algorithms.md)、[契约与保证](language/guarantees.md)、[证明义务](language/proofs.md)查规则。构造算法时可以从契约出发，先找未解目标，再查看哪些建模或程序操作可以生成所需证据。

### 2.2 运行与复现

首次使用读[命令指南](guides/commands.md)。接入客户端读 [Agent 协议](guides/agent.md)。接入求解器读[数值恢复与重验](guides/backend.md)。

Table 2-2-1. 选一个案例贯通建模、算法和核验。

| 想验证的能力 | 入口 | 主要边界 |
| --- | --- | --- |
| 固定契约，更换精确算法 | [背包](examples/knapsack.md) | 点的费用与全域最优性 |
| 从反例改程序并推导阈值 | [调度](examples/scheduling.md) | 给定基准、可见信息与量词 |
| 保证相同，证明路线不同 | [顶点覆盖](examples/vertex-cover.md) | 撤销最优性证据的影响 |
| 合并解与界 | [容量选址](examples/facility-location.md) | 局部界、全域界和预算 |
| 检查启发式算法 | [旅行商局部搜索](examples/local-search.md) | 邻域查尽与提前停止 |
| 保留业务规则和决策身份 | [生产排程](examples/production.md) | 原任务、授权修复与实际发布 |

## 3. 文档权威性与冲突处理

**先区分需要什么、设计了什么、已经证明了什么。** 不按文件时间或相同术语判断优先级。

1. 目标和验收以经确认的需求及冻结任务为准。计划决定实施顺序，无权放宽契约、修改预算或改变比较基准。
2. 基础语义与可信边界查顶层设计。语言规则查 `language/`，内部表示和模块接口查详细设计。若规则矛盾，记录冲突条款、最小反例和受影响的结论，在澄清前不签发依赖冲突的更强结论。
3. 判断当前可用性时，从开发状态定位同一版本的代码、测试和回执。数学结论只覆盖核验过的目标、假设与输入域。实现偏离规范时登记缺口，保留原要求。
4. `theory/` 提供论证，`guides/` 和 `examples/` 解释用法。[阶段档案](legacy/README.md)只解释当时的版本。旧实验、示例命令和论文结论均不能覆盖现行规则。

## 4. 每次开发完成时

- 优先修改已有的对应规范、使用指南或案例，同时更新开发状态中的证据和剩余缺口。没有语义或接口变化时无需重复抄写设计。
- 根目录固定六份文件。普通任务不按日期、工作包或实验轮次新建 Markdown。新的长期主题只有在现有章节无法承载时才单独建页，并从本页建立入口。
- 保留一次原始证据，在其他文档用相对链接引用。旧设计被替换或阶段结束时再归档，记录适用版本、失效原因和现行入口。不要覆盖历史报告来取得新版本通过。
- 按[维护与核验清单](implementation-plan.md#51-交付时如何维护文档)检查映射、测试、相对链接和锚点。变更验收摘要需逐条审阅。原有追踪命令覆盖 R、Q，另运行[安全台账核对](development-status.md#52-核对安全台账)。
