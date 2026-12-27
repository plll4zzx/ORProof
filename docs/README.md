# ORProof 文档总览

> 写作日期：2026-12-27
>
> 范围：现行设计、语言规范、使用方法、历史证据，以及研究者和 Agent 的维护规则。

**分支分工。** `develop` 保存开发方案、设计、验收台账、交接材料与中文指南。[主分支](https://github.com/plll4zzx/ORProof/tree/main)保留中英文 README、配图和面向使用者的英文资料。开发文档在本分支更新。复核前先按[分支与清单](guides/handoff.md#12-当前分支与历史标签)选择对应版本。

## 1. 从哪一份文档开始

[English quick start](guides/quickstart.md) · [中文入门](guides/compose.md) · [项目进度交接](guides/handoff.md)

**继续开发。** 从[五条研发线](implementation-plan.md#118-五条研发线的实施与验收)选择任务，按[通用能力缺口台账](development-status.md#174-通用能力缺口台账)查已有证据。当前先复现类型错误与数学反例，再处理稀疏投影和原始模型的对应。各工作包的[验收条件](implementation-plan.md#1186-交付顺序与退出条件)单独列出。

Table 1-1-1. 按读者目标选择入口。

| 想做什么 | 从这里开始 | 接下来核对 |
| --- | --- | --- |
| 运行示例或替换算法 | [快速体验](guides/preview.md) | [组件与自动核验](guides/compose.md) |
| 恢复开发环境 | [换机指南](guides/commands.md#11-在新电脑恢复工作区) | [当前工程基线](legacy/README.md#1-按阶段查阅)与[目录职责](guides/maintenance.md) |
| 理解研究定位 | [自主研究成功判据](requirements.md#18-agent-自主研究的成功判据) | [系统分工](architecture.md#15-研究决策和基础设施的边界)与[失败归因](detailed-design.md#13-失败归因和对照输入) |
| 核验程序和数学结论 | [统一命令](guides/agent.md#1720-统一检查执行和证明) | [局部核验与向量重放](guides/agent.md#17620-对齐局部问题并重放向量赋值) |
| 查当前结果与限制 | [最新研究证据](development-status.md#173-整向量重放与局部问题对齐) | [里程碑进度](development-status.md#11-里程碑进度)与[历史档案](legacy/README.md) |
| 设计对照实验 | [公开八题](implementation-plan.md#1139-八个公开实例的分组复核)与[实验 E1 至 E8](implementation-plan.md#11310-实验顺序与结论边界) | [多轮反馈对照](implementation-plan.md#1184-多轮自主修订与反馈对照)与[独立验收](implementation-plan.md#1185-公开研究对照与独立验收) |

M1 至 M5 表示用户能力的交付顺序。R、Q 和 S 分别追踪功能、质量和安全需求，P、F0 和 I1 用于定位工作包，B 用于定位验收问题。旧工作包的案例可复用，里程碑按独立退出条件判定。

**交付时**，用[九层验收矩阵](implementation-plan.md#52-九层验收矩阵)和[五份验收清单](implementation-plan.md#53-五个里程碑的必交成果)逐项核对。每层最低目标为 80%，单项缺证据不能靠平均分补足。另按[安全需求](requirements.md#8-安全需求)和[安全验收条件](implementation-plan.md#55-安全验收与阻断条件)逐项核对[安全台账](development-status.md#5-安全需求台账)，适用安全项须 100% 通过。

了解非线性、凸、随机、在线、多目标优化、动态规划与大规模分解，先查[目前支持到哪一步](development-status.md#13-七类扩展的现状)，再查[各自的验收任务](implementation-plan.md#67-七类扩展怎样进入路线)。

Table 1-1-2. 根目录的六份长期文档。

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
