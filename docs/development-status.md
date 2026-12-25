# ORProof 开发状态与验收证据

> 写作日期：2026-12-25
>
> 范围：45 条功能需求、7 条质量需求和 35 条安全需求的证据、适用范围与剩余工作。

## 1. 如何判断开发进度

### 1.1 里程碑进度

**v0.2.0-alpha 本地预览。** [通用组件与自动核验](guides/compose.md)支持对确定性整数程序替换算法，按控制流与保证选择四个 Lean 入口。订单和人员配置共用组件。预览版本和里程碑验收分开记录。

跨电脑开发从[工作区恢复](guides/commands.md#11-在新电脑恢复工作区)开始。集成分支合并了冻结源码和独立复核工具，保留[原始清单及其版本关系](legacy/README.md#62-换机与复核工具集成)。下述候选结论按提交绑定，集成版的测试单独记录。

**ORProof 已在有限离散优化中验证核心研究思路。[工程整理与兼容性复核](#18-工程整理与兼容性复核)已有同版记录，算法开发结果见 [M4.15 成本、原模型与跨任务对照](#1717-m415-成本原模型与跨任务对照)，M1 至 M3 保留待验状态。** 52 条功能和质量需求均有实现和证据索引，28 条达到案例核验，24 条仍为部分实现。索引检查核对引用、编号和验收摘要。各里程碑仍有未满足的条件，不能用案例占比替代完成度。

[安全台账](#5-安全需求台账)另列 35 条安全要求。适用项必须 100% 通过，不能折算成九层评分。以下按提交区分结论。

**验收边界。** M4.7、M4.8 独立验收待办，当前推进 [M4.16](#118-m416-对象状态与结构归纳)，M5 暂缓，S17 暂停。历史记录分卷保留，各章节标题可直接打开原记录。

**MIPLIB 的覆盖范围。** [M4.15 同版复核](#1717-m415-成本原模型与跨任务对照)已取得登记六题的原模型上下界，均未证明最优。以下为早期入口的范围。[同版复核](#15-m2-同版运行记录)区分 2017 版 240 项目录与六份实际输入。六例中，原入口接受 0 例，[稀疏整数开发入口](guides/commands.md#2503-从稀疏整数原文重放定型任务)可从原文解码并执行 `gen-ip054` 和 `gen-ip002` 的定型任务。两例的给定点可行，原模型与定型任务的最优性等价，尚未求证最优值。解码器本身的正确性、大规模输入及混合变量语义仍待核对。另计 MIPLIB 3.0 的 [p0033 分支证明](guides/commands.md#252-按原目标选择整数分支)，本机重建的最优费用区间为 $[2551,3089]$。

[早期能力、版本与候选记录](legacy/milestones/early.md)。

**按新标准，正式通过 0/5。** 下表列出最关键的缺口，完整验收须逐条核对[九层验收矩阵](implementation-plan.md#52-九层验收矩阵)和各项必交成果。没有完成整列复核前保留待验收状态。

Table 1-1-1. 五个里程碑的验收记录。

| 里程碑与清单 | 状态 | 已有证据 | 主要缺口 |
| --- | --- | --- | --- |
| [M1 统一语言核心](implementation-plan.md#531-m1-统一语言核心) | 待验收 | [统一任务](guides/commands.md#260-编译修订和重放统一任务)已覆盖两题修订、[源输入核验](language/proofs.md#9-统一任务的源输入回执)、B14 原分配及[七类语义检查](#13-七类扩展的现状) | 待核对需求、工作包、剩余安全项、基线差异和完整回归 |
| [M2 通用算法与证明](implementation-plan.md#532-m2-通用算法与证明) | 待验收 | [嵌套循环](../tests/test_loop_frames.py)可定位内外层下降失败与写集合变化。[背包程序](examples/knapsack.md#5-核对从程序提取的全输入定理)已证明提取出的结构化定义正常终止且全局最优。[七类扩展](#13-七类扩展的现状)的最小例已有可执行检查和 Lean 回归 | [三类修改](guides/commands.md#265-重放三类算法修改)已有实例对照。[B14 时点对照](guides/commands.md#2613-核验排程承诺与产能观察)已核验两班合成任务。[单循环](language/proofs.md#51-单循环执行路径与步数)已核对路径、块步数和写入次数。[调用栈](language/proofs.md#52-调用栈与嵌套循环)已核对确定性实例的完整路径与分项成本。[含选择的执行树](language/proofs.md#53-含选择的完整执行树)已覆盖整数程序给定输入的合法路径。[标量程序族](language/proofs.md#54-标量程序族的终止与步数)已有全动作终止、最优与步数定理。[向量扫描](language/proofs.md#55-任意长度向量的单次扫描)已核验任意长度的前缀累计、逐项最优与步数。[跨项比较](language/proofs.md#56-跨项比较与直接执行)已核对共享上限下的质量界。[定型栈执行](language/proofs.md#57-定型栈程序的全输入对应)已在单次扫描范围证明结果与步数对应。[程序族修订](language/proofs.md#58-程序族的增量证明)已对照模块复用与整份冷启动证明。[精确算法对照](language/proofs.md#165-精确决策的执行与最优性)已分别核验搜索与表格的见证和全域界。[表格程序](language/proofs.md#166-表格程序的执行成本)已核验全输入分阶段步数和可达上界。[邻域修订](language/proofs.md#191-邻域修改与同一中心的剩余义务)已核对同一中心的剩余义务、暂停和增量证明。宿主解释器全域细化、一般成本界及完整验收仍待核验 |
| [M3 自主研究](implementation-plan.md#533-m3-数学保证驱动的自主研究) | 待验收 | [会话台账](#16-m3-自主研究台账)记录选路、实例补证、跨问题循环改写和新引理复用 | 已验证本机持久预算，前置验收、同版完整回归和独立评分仍开放 |
| [M4 跨领域验收](implementation-plan.md#534-m4-跨领域通用性验收) | 开发中 | [迁移台账](#17-m4-跨领域迁移台账)已登记五类小模型与内部留出对照 | [两条结构迁移](#171-m44-与-m45-领域语义和算法迁移)有本机证据。缺七类扩展复核与独立评估者选取的 P7-04 未见任务 |
| [M5 产业化能力](implementation-plan.md#535-m5-产业化能力) | 待验收 | [合成事件重放](guides/commands.md#248-重放生产决策事件)覆盖过期拒绝、修复授权和回退 | 真实授权、数据来源、业务时钟、独立环境与历史决策回放待验收 |

Table 1-1-2. 九层复盘基准与验收目标。每条 R、Q 需求在本表指定一个主责层，跨层依赖仍须复核。

| 能力层 | 主责需求 | 首次复盘估计 | 逐层目标 | M1 预览与正式评分 |
| --- | --- | --- | --- | --- |
| 数学基础与形式语义 | R08、R21、R22、Q01 | 70% | ≥80% | 4/5，正式待核 |
| 类型系统与统一 IR | R01、R02、R03、R20 | 50% | ≥80% | 4/5，正式待核 |
| 优化建模语言 | R04、R23、R25、R28、R29 | 45% | ≥80% | 4/5，正式待核 |
| 算法编程语言 | R05、R06、R11、R32、R42 | 45% | ≥80% | 4/5，正式待核 |
| 数学证明与核验 | R07、R09、R10、R16、R38、R39、R40、R41 | 60% | ≥80% | 4/5，正式待核 |
| 模型变换与算法组件 | R24、R30、R31、R33、R34、R43 | 40% | ≥80% | 4/5，正式待核 |
| Agent 研究与算法发现 | R12、R13、R14、R17、R18 | 25% | ≥80% | 4/5，正式待核 |
| 基准与通用性 | R15、R19、R44、Q02、Q03、Q04、Q05、Q06 | 35% | ≥80% | 4/5，正式待核 |
| 工业决策与生产应用 | R26、R27、R35、R36、R37、R45、Q07 | 20% | ≥80% | 4/5，正式待核 |

首次估计仅用于解释优先级。表中 M1 预览对应 `bcee359`，各层的正例、反例、独立结果和依赖见[逐层证据](../checks/acceptance/evidence/bcee359/layers.json)的 `results.L01` 至 `results.L09`。没有额外迁移证据，不计第 5 分。M2 至 M5 均待核，正式评分须以五格的复核记录为依据。不得用估计值补空、把缺失证据计为零分后求平均，或用单题成绩代替一整层的验收。

### [1.2 已有案例与适用范围](legacy/milestones/cases.md#12-已有案例与适用范围)

### 1.3 七类扩展的现状

Table 1-3-1. 已有可复用基础及尚未覆盖的范围。

| 方向 | 已有基础 | 尚不能据此宣称 |
| --- | --- | --- |
| 非线性优化 | [实区间四次多项式](language/proofs.md#20-实区间多项式的全局界)的全局界和非最优驻点 | 通用实数非线性建模和全局最优证明 |
| 凸优化 | 一元二次实例的凸性、可行点与全局上下界 | 一般凸性检查、二次优化与迭代收敛证明 |
| 随机优化 | [两阶段采购](language/proofs.md#21-有限历史上的策略与前沿)的总概率、可见历史和最优期望费用 | 分布上的期望保证与一般多阶段补救策略 |
| 在线优化 | 有限历史上不可撤销的前缀策略及最坏情景最优值 | 任意历史的非预见性和一般竞争比保证 |
| 多目标优化 | 确定性策略集上的有效点与完整前沿等价定理 | 任意向量目标、随机策略或无限域上的前沿证明 |
| 动态规划 | [背包递推与回溯](examples/knapsack.md)、[有限阶段图](language/proofs.md#22-有限阶段的递推与策略恢复)的逐格最优性和策略恢复 | 从原问题自动生成递推及证明状态充分性 |
| 大规模分解 | [共享容量选址](language/proofs.md#23-共享容量分解的割与恢复)的有效割、主问题覆盖、原解恢复和全局界 | 列生成的定价完备性、并行正确性与规模收益 |

[分方向计划](implementation-plan.md#67-七类扩展怎样进入路线)列出所需能力与首项验收。[最小设计例](detailed-design.md#74-跨领域的最小验收例)已有[七组输入](../examples/scopes/)和[回归测试](../tests/test_scopes.py)。[检查命令](guides/commands.md#262-检查七类扩展的语义)只核对给定模型与候选。多项式、有限历史、有限阶段图和共享容量分解的独立核验分别使用该节下的专门命令，跨问题迁移另行验收。

### [1.4 M2 分步台账](legacy/milestones/m2.md#14-m2-分步台账)

### [1.5 M2 同版运行记录](legacy/milestones/m2.md#15-m2-同版运行记录)

### [1.6 M3 自主研究台账](legacy/milestones/m3.md#16-m3-自主研究台账)

#### [1.6.1 按循环义务提出和复用引理](legacy/milestones/m3.md#161-按循环义务提出和复用引理)

#### [1.6.2 等预算对照与消融](legacy/milestones/m3.md#162-等预算对照与消融)

#### [1.6.3 持久预算与同版复核](legacy/milestones/m3.md#163-持久预算与同版复核)

### [1.7 M4 跨领域迁移台账](legacy/milestones/m4-transfer.md#17-m4-跨领域迁移台账)

#### [1.7.1 M4.4 与 M4.5 领域语义和算法迁移](legacy/milestones/m4-transfer.md#171-m44-与-m45-领域语义和算法迁移)

#### [1.7.2 M4.6 七类扩展迁移](legacy/milestones/m4-transfer.md#172-m46-七类扩展迁移)

#### [1.7.3 M4.7 与 M4.8 冻结后挑战演练](legacy/milestones/m4-transfer.md#173-m47-与-m48-冻结后挑战演练)

#### [1.7.4 M4.9 规模与消融分析](legacy/milestones/m4-transfer.md#174-m49-规模与消融分析)

#### [1.7.5 M4.10 同版复盘与验收结论](legacy/milestones/m4-research.md#175-m410-同版复盘与验收结论)

#### [1.7.6 M5 前的通用性收尾](legacy/milestones/m4-research.md#176-m5-前的通用性收尾)

#### [1.7.7 M4.11 通用性深化](legacy/milestones/m4-research.md#177-m411-通用性深化)

#### [1.7.8 M4.12 原生运行时与结构搜索](legacy/milestones/m4-research.md#178-m412-原生运行时与结构搜索)

#### [1.7.9 M4.13 算法结构与归纳命题发现](legacy/milestones/m4-research.md#179-m413-算法结构与归纳命题发现)

#### [1.7.10 M4.14 适用条件与跨任务选择](legacy/milestones/m4-research.md#1710-m414-适用条件与跨任务选择)

#### [1.7.11 M4.15 语言表达与基础设施审计](legacy/milestones/m415.md#1711-m415-语言表达与基础设施审计)

#### [1.7.12 M4.15 过程调用、子问题恢复与自定义引理](legacy/milestones/m415.md#1712-m415-过程调用子问题恢复与自定义引理)

#### [1.7.13 M4.15 递归展开与语言级求解](legacy/milestones/m415.md#1713-m415-递归展开与语言级求解)

#### [1.7.14 M4.15 统一语言与执行](legacy/milestones/m415.md#1714-m415-统一语言与执行)

#### [1.7.15 M4.15 动态整数子问题与解恢复](legacy/milestones/m415.md#1715-m415-动态整数子问题与解恢复)

#### [1.7.16 M4.15 量词、程序族与证明反馈](legacy/milestones/m415.md#1716-m415-量词程序族与证明反馈)

#### 1.7.17 M4.15 成本、原模型与跨任务对照

**开发版本 `1bd1270`。** [U10 至 U12](implementation-plan.md#1121-m415-实施顺序-u1-至-u12)在同一份 1126 项[受保护清单](legacy/README.md#177-成本记录与二元原模型证明)上进行。[复现步骤](guides/agent.md#1723-按同版预算重建对照)区分同版工具能力、脚本实验和独立研究。Python 核验器保持冻结。

**U10 成本。** [会话计时](../orproof/cost.py)记录单调时钟下互不重叠的阶段，另列预算、调用次数、解释器步数和退出原因。上节容量程序失败耗时 1.932 秒。修订会话共 5.327 秒，含旧版重验 1.678 秒、增量证明 1.570 秒、冷启动证明 1.068 秒及其他开销。复用 4 项时调用证明后端 2 次，冷启动调用 1 次。此次复用未缩短证明时间。各组有并发负载且仅测一次，不推断一般性能。求解超时与可捕获中断分别保留预算原因和部分成本。缺少真实 Agent 研究耗时，未折算为零。

**U11 原模型。** [二元行列引理](../library/p7/BinaryRows.lean)支持单位系数的覆盖和互斥选择。Lean 解码原文，按原列顺序核对布尔解、全部行及费用，并对任意可行布尔向量证明下界。glass-sc 的 6119 行、214 列中，6 个指定行每列最多覆盖一个。cod105 的 1024 行、1024 列中，每个选中列至少占用 56 行。将列条件拆为 128 份证明后再合并，沿用原核验超时。原文解码到位集合的翻译仍须信任，尚无一般 MPS 语义对应定理。

Table 1-7-26. 同版登记输入的原目标界，全部最优性待证

| 输入 | 下界 | 可行点上界 | 核验范围 |
| --- | --- | --- | --- |
| glass-sc | 6 | 26 | 原二元覆盖模型，另验投影下界 6 |
| cod105 | −18 | −12 | 原二元互斥模型，另验投影下界 −18 |
| gen-ip054 | 6765.209042728 | 8380.703181454 | 原整数模型 |
| gen-ip002 | −4840.5419613 | −4474.3095732 | 原整数模型 |
| markshare_4_0 | 0 | 36 | 原混合模型，截断搜索返回未知 |
| neos5 | 8 | 17 | 原混合模型，截断搜索返回未知 |

[原六题批处理](../tests/p7/m412.py)沿用 [M4.14 的配置](../tests/p7/m414_study.py)，其中两份投影与[新入口](../tests/p7/u11.py)对应的原文摘要相同，分别计证。混合模型的可行点随搜索改变，neos5 本次上界弱于旧版的 16.5，表内只列本次证据。两份新增原模型证明均从登记原文重新生成，首次和重放报告的 SHA-256 均为 `fe8334108a3f84ad9eacef38dfdd16a753364ac55fa5af32f56908de9bb770f3`。

**U12 跨任务。** [冻结实验](../tests/p7/u12.py)使用 Python 3.11.18、Lean 4.19.0 和 Z3 包 5.5.0.0。每次执行的 fuel 为 100000、limit 为 1，每次外部求解上限为 10000 毫秒。A 另计参考证明，C 另计脚本生成，不假设各组总用时相同。冻结后抽取种子 `486609777`，新题有三个整数变量、两条耦合约束和常数费用。

Table 1-7-27. 三组核验的实例目标值

| 提供的材料 | 需求分配，最小化 | 数量上限，最大化 | 新题，最小化 |
| --- | --- | --- | --- |
| A 程序与参考证明 | 12 | 20 | 未提供 |
| B 程序，移除引理 | 12 | 20 | 未提供 |
| C 仅题面与保证 | 12 | 20 | 10 |

A 另外用[参考模块](../tests/p7/m415_package.py)核对原题解与目标。B 保留已有程序的过程契约和不变量。C 先运行，从题面生成一个联合整数子问题，替换前两题的顺序区间求解。7 次实例核验的汇总报告与重放报告的 SHA-256 均为 `27f90d0f073ec0a93a41749e382246ff1f86bbb168f1aa893edc7dff92569b12`。另改动一份旧证明，重放在文件比较阶段拒绝。C 只验证固定脚本跨任务构造、执行和核验的能力，未测 Agent 自主发明算法、修改失败证明或独立选题。新题未做 A、B 对照，相关能力保持未定。

**回归范围。** [专项测试](../tests/test_p7_u1012.py)和相关回归共 144 项通过，包含错误界、不可行解、重复系数、错误右端项、超时、中断和清单漂移。需求索引、文档链接和冻结清单检查通过。未执行全仓回归。M4.7、M4.8 的独立验收待办，M5 暂缓，S17 未运行。

### 1.8 工程整理与兼容性复核

**版本范围。** 从 `2b5e85a` 开始。R1 至 R4 的 `c5d2896` 完成静态依赖检查、公开实现追踪和文档分卷，33 项初验通过。扩大检查时发现 M1 至 M4 仍依赖表 1-1-2。R5 至 R8 的 `fbfd58b` 已将两张验收总表放回原位，并把九层责任和安全台账登记纳入[工程预检](../checks/__main__.py)。本轮未更改核心语义、数学核验器、数学库和案例。保留 M4.7、M4.8 独立验收，M4.16 与 M5 暂缓。

**结构与证据。** [维护指南](guides/maintenance.md)列出基准、实验、归档和 10 个兼容模块。八个主题覆盖 P7 示例与库。静态扫描仍记录六个验收脚本使用测试模块，未迁出的研究辅助代码保留原路径。原有 170 份冻结清单、新存的两份前版清单、11 份回执和 71 份验收文件均已通过[档案索引](../archive/registry.json)核对。原有 35 条安全台账记录未改。新增的需求引用仅涉及 R05、R07、Q04，未调整结论。

**同版复核。** [受保护清单](legacy/README.md#179-实验迁移与原地归档)共 1147 项，包含扩展的源码标识为 `86526b5fde28039fcb37fd1d64a15f0cba68a76d3743d69431f8f005705e6201`。按[五组命令](guides/maintenance.md#31-重跑整理阶段的定向回归)分别通过 75、85、46、5、11 项，共 222 项。未执行全仓回归或 S17。

Table 1-8-1. 同版新入口生成、旧入口重放

| 检查 | 观测 | 两份报告相同的 SHA-256 |
| --- | --- | --- |
| 二元 MIPLIB | glass-sc 为 [6, 26]，cod105 为 [−18, −12]。两份证明模块与整理前一致 | `26ed9dcdbbe845609024c37f6e178139351b80a4037a5d2169c7ead75704121f` |
| 跨任务脚本 | 种子 486609777，七次核验的状态与目标值保持一致。另两组未提供参考，未运行 Agent | `825087b5d4a5db9f23fad7daf98eac6a7f1a7060c7b060f8d1d7f462408bbe00` |

**单列的严格重放。** 原调度回执绑定 Windows Python 3.9.12。本机 macOS Python 3.11.18 在整理前后均报告两处运行时身份错误，其中一处发生在测试类初始化，后续用例没有运行。按[跨平台调度对照](guides/reference/research.md#235-公开作业车间基准与跨问题方法迁移)重新生成并重放，52 条观测一致，对照标识为 `bed95a8451f3d9b33add5c7499617854df4ff335ffa776a94910c3c0e0332ebc`。原平台严格重放仍待复核。

### 1.9 M4.16 动态求解与多级恢复

**范围。** 按[十二项计划](implementation-plan.md#113-m416-通用研究基础设施)先复核 G1 至 G3。程序、分解和映射由开发者给出，属于完整算法输入下的基础设施验证。没有测量 Agent 独立发明算法或发现映射的能力。

Table 1-9-1. 固定整数任务的定向证据

| 项目 | 已核对 | 仍有限制 |
| --- | --- | --- |
| G1 动态求解 | [调度程序](../examples/p7/audit/dispatch.orp)的分支、循环和递归产生三次访问、两次请求，未进入的不可行分支无请求。重放核对特化程序、参数及求解证书 | 每个新请求重跑前缀，未证明全输入编译对应 |
| G2 通用状态 | 同一程序使用候选栈、整数键映射和集合，拒绝空栈、溢出、越界、删除后读取 | 容量在分配时确定，尚无任意键和动态扩容 |
| G3 多级恢复 | [三级程序](../examples/p7/audit/levels.orp)只求解末层。Lean 逐层核验双向映射与目标换算，恢复原解 8、目标 20。拒绝错误投影和互相抵消的偏移 | 支持连续模型链，未覆盖任意分解树 |

**版本。** [G1 至 G3 基线](legacy/README.md#180-动态求解与多级恢复)包含扩展的源码标识为 `0c2150c6d18151f8380331c0a992f3c9ff0ad64887eca1cc0cbe6aff2287f055`。按[重放说明](guides/agent.md#1724-重放动态调用和多级恢复)与[正反例](../tests/test_p7_g123.py)复核。工程预检通过。动态与整数求解 19 项、统一入口与数学和成本 18 项、工程与历史验收 58 项，共 95 项定向测试通过。命令行重放的报告与 Lean 模块逐字节一致。当时 G4 至 G12 待办，M4.7、M4.8 独立验收待办。未执行全仓回归或 S17，M5 暂缓。

### 1.10 M4.16 数学模块与组合程序族

**范围。** 按[计划](implementation-plan.md#113-m416-通用研究基础设施)复核 G4 至 G6。两份程序和数学引理都由开发者给出，复核聚焦 ORProof 的表达、反馈和 Lean 证明能力。复现使用[本轮清单](legacy/README.md#181-数学模块与组合程序族)、[命令](guides/agent.md#1725-复核数学模块和组合程序族)和[正反例](../tests/test_p7_g456.py)。

Table 1-10-1. 同一容量问题上的两种程序

| 项目 | 已核对 | 证据边界 |
| --- | --- | --- |
| G4 数学复用 | [逐步增长](../examples/p7/audit/increments.orp)和[分批装入](../examples/p7/audit/batches.orp)导入同一组定义和引理。缺失依赖、环、未导入的引用、同名冲突和旧回执均被拒绝 | 同目录数学文件，整数参数，修改依赖后从头核验 |
| G5 契约组合 | 分批装入同时使用两层循环、递归和区间最优化。核验每次调用前提、各出口、严格下降、全输入最优性及步数界 | 离线标量整数程序，步数上界依赖仿射候选，外部多变量整数求解仍限固定任务 |
| G6 执行对应 | Lean 从结构化源码和定型结构键分别重建指令。参考执行器对全部合法输入给出与程序族语义相同的结果和步数关系。容量 5 的实际运行另行核验，返回 2 | 文本解析、数学展开、类型与契约提取仍需信任。Python 和原生实现的全输入精化待证 |

**失败记录。** 原线性生成器在区间契约的权重乘积处停止。现在只在搜索步数界时省略非线性假设，Lean 检查完整乘积不等式。把下端点改为 2 和加强递归过程前提分别指向第 19、20 行。删除内层循环的目标容量上界后，调用者保留的事实仍足以完成证明，首次预期拒绝的测试失败。改为移除递归返回值的容量保证后，第 22 行缺失前提。递归参数不下降时步数界搜索失败，保留候选归纳位置，不据此判定程序必然不终止。

**版本和重放。** 代码提交 `640992f96f947f1ca45f85b04d8602f32f8b8e5b`，包含扩展的源码标识为 `c84b6f71c767c8d80e637d222d66639ce575436451408abcc6f3a1b78657fc9a`。两份程序的报告与冷重放逐字节一致。未附数据的分批程序 `Family.lean` 摘要为 `488756e7addb66a87b3eefad922680c9e2e2e47c31110a75bd5380ba271a74b5`，附容量 5 的数据后为 `a885eeaeb06c376abc69de08f3a3f140216ec8e2de2aa3f42691cd693be39e3f`。后者的轨迹和独立运行均为 28 步。

**撤去输入后的对照。** 保留逐步增长算法和引理陈述，只删去 `using grows(n)`，Lean 的算术策略仍能关闭引理，程序族重新核验通过。再移除算法，仅保留程序头和导入，统一入口在解析阶段报告缺少程序。该对照只能判断已给输入的可核验性，没有调用外部 Agent 搜索新算法。

**已有程序迁移。** 用相同的容量 5 分别核验[递归](../examples/program/obligations/recursive.orp)、[嵌套循环](../examples/program/obligations/nested.orp)和[组合程序](../examples/program/obligations/combined.orp)。三者全部取得程序族证明。实际输入的 7 条合法路径都返回 2，步数依次为 15、10，23、18，35、35、27。检查同时保留动作次序和重复出现的结果。

**同版复核。** 工程预检覆盖 1152 个受保护文件。目录审计、52 项需求追踪和安全台账结构核对通过。下列三组分别通过 9、38、44 项，共 91 项定向测试。

```sh
python -B -m unittest tests.test_p7_g456
python -B -m unittest tests.test_p7_g123 tests.test_p7_integer tests.test_p7_quantified tests.test_p7_unified tests.test_family_cost
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_traceability tests.test_preflight tests.test_backend_gate
```

**当时待办。** G7 至 G12 仍待复核。M4.7、M4.8 独立验收保留待办，M5 暂缓，S17 暂停。未执行全仓回归或独立验收。

### 1.11 M4.16 稀疏模型与增量重验

**版本。** 本地代码 `23d551a02ea4d7a14f493a822bf8fd0e74e8fcb5`，[清单 182](legacy/README.md#182-稀疏模型与增量重验)保护 1154 项。冻结 Python 数学核验器。新增[稀疏入口](../orproof/sparse.py)负责校验格式、请求候选、生成证明和记录依赖。[Lean 引理](../library/p7/SparseDual.lean)核验数学结论。初版尝试用 `List.mergeSort` 排列列号，内核未能用 `decide +kernel` 归约。改为按位划分并证明重排保持点积。

**G7 和 G9。** [固定构造](../tests/test_p7_g789.py)要求 1 ≤ x₁ ≤ … ≤ xₙ，最小化 xₙ。相邻行共享变量，全部 n 行参与界证明，覆盖 2n − 1 个变量非零项。修改中间一行的比例和乘子后，从父版复用有效证明，再在空目录重验同一候选。三组的模块键、公理清单均一致。1024 维修订标识为 `a729a91e02f725c38cf4c93ad0d67b65a6bbea3885a853b5172213cf37911228`。

Table 1-11-1. 每轮上限 16777216 字节的本机单次核验，成对数据按增量、全量排列

| 维数 | 父版秒数 | 重验秒数 | 提交字节 | 编译模块 | 增量复用数 | 主进程与子进程峰值字节 |
| --- | --- | --- | --- | --- | --- | --- |
| 16 | 1.022 | 0.620 / 1.031 | 1684 / 7351 | 2 / 3 | 1 | 35602432 / 402423808 |
| 128 | 2.429 | 1.942 / 2.442 | 4094 / 9762 | 2 / 3 | 1 | 35504128 / 413548544 |
| 1024 | 14.365 | 3.349 / 15.330 | 5042 / 33186 | 2 / 10 | 8 | 35373056 / 716423168 |

上限按实际提交的 Lean 源码计算。时间包含生成和核验，固定证书无需搜索。峰值取整次进程及单个子进程的常驻内存高水位，不能相加推算同时占用。1024 维含父版及两轮重验的命令总耗时 33.519 秒。测量期间另有测试运行，未控制系统缓存或重复取样。只验证连通链上的局部等价变换，未测任意稀疏结构的性能上限。

**G8。** [命令行重放](guides/agent.md#1726-稀疏模型与增量重验)分别得到整数最优值 2 和有理松弛最优值 3/2，无自动提升。[证书范围](language/algorithms.md#69-稀疏线性与整数证书)包括可行点、上下界、严格间隙、最优、线性矛盾和无界方向。没有验证求解器的停止原因，不覆盖一般混合整数分支树。没有重跑 MIPLIB 原题。

**复验。** 稀疏、统一入口、整数及 G1 至 G3 共 33 项通过，布局、迁移、追踪、预检和后端门禁共 44 项通过。错误方向、伪造乘子、分数整数解、未闭合的最优声明、父版过期依赖、回执篡改和预算不足均有拒绝测试。预检、布局和 52 项需求映射检查通过。未执行全仓回归或独立验收，正式验收仍开放。当时后续从 G10 开始，M4.7、M4.8 独立验收待办，M5 和 S17 暂停。

### 1.12 M4.16 开放研究与同版复核

**版本和范围。** 本地代码 `91bfdf7da9c9f6afd4a63bb7d83ca8192da1ec0a`，按[清单 183](legacy/README.md#183-开放研究与同版复核)预检 1156 项受保护源码。含扩展的标识为 `0a716811a3da6badc3984022b7770428d08703df6e9a5c86e476fc4ad27136f2`。本机使用 macOS arm64、Python 3.11.18、Lean 4.19.0 与 Z3 5.5.0。Python 数学核验器保持冻结。

**G10。** [研究命令](../orproof/research.py)支持同目录程序、定义与引理的完整快照，保留首次提交、修订关系、开放目标和证明文件。前期探测发现无循环的直接返回程序进入单循环后端，收到 `E_ENCODING`，未能区分错误解和缺少编码。修改[后端选择](../orproof/family.py)后，恒返回零的程序在同一保证下留下开放目标，分段程序由既有组合后端证明。重放修订后的 C 组得到相同报告，篡改反馈、跨组回执、修改预算及超额提交均有[拒绝测试](../tests/test_p7_research_api.py)。

**G11。** [分组重放](guides/agent.md#1727-分发研究输入与重验修订)计划为 `9e6638339fd43146c9f7ca1c7abb7fafb46ad3f581c6c9c9fc761ee7a020f58f`。给定容量，最大化费用不超过容量的件数，每件费用为 2，件数为 0 至 7 的整数。要求所有允许的动作都返回最优解。每组最多两次提交，`fuel` 为 100000，`limit` 为 100。下表的耗时取各次提交的核验记录，未计入父版重建、组织者对照和研究耗时。

Table 1-12-1. 同题三组的首次差异与最终状态

| 组别 | 发放材料 | 首次结果 | 最终结果 | 核验秒数 |
| --- | --- | --- | --- | --- |
| A | 完整参考及数学模块 | 程序族证明通过 | 容量 5 时返回 2，执行 28 步 | 9.460 |
| B | 去除证明注释与引理的算法骨架 | 补下降项后，第 12 行缺少不变式 | 算法骨架未变，定型仍开放 | 0.267 |
| C | 问题、保证、分析与实例 | `Price.orp` 第 3 行的 `enough` 缺少非负前提 | 同时修改函数、引理和程序后证明通过。容量 5 时返回 2，执行 4 步 | 0.893、4.690 |

同题样例由开发者固定，三组均从各自输入重建。B 尚未到数学证明阶段，C 的多项改动不能分离单一修复的效果。未验证 Agent 独立构造、外部资源消耗和信息隔离，归因保持未定。

**补充诊断。** 从 B 的首次提交另开两个开发分支，每条链都只追加一次，均保持算法骨架。两次提交共用 `Spare` 的非负参数前提和返回值的件数、容量、最大性保证。弱版只为两层循环分别声明 `0 <= count` 和 `0 <= used`。首次失败位于第 13 行的 `cut0`，反馈列出 18 项待证，未找到实例反例。强版增加计数上限、已用容量与件数关系、内层目标上界、批量下界及批量后的计数上限，Lean 核验通过。两个分支均保留初次失败，分别重放。分支合计超出单链次数，未纳入表 1-12-1 的同预算比较。见[复现方法](guides/agent.md#1729-复核不变式修改)。

**G12。** [同版复核](guides/agent.md#1728-同版证据汇总)计划为 `dc5a968842f0f1463cc08d3058f9b953e11acff820c8136c1e9447b785932d85`。冻结 53 个测试名及源码中的资源参数，每项一次，零重试。领域和扩展均按组收集，不能从组级结果推出每项独立验收通过。

Table 1-12-2. 同版运行记录

| 证据组 | 覆盖范围 | 通过数与运行数 | 秒数 | 组回执 |
| --- | --- | --- | --- | --- |
| [五领域](../tests/test_p7_m4_domains.py) | 路径、作业车间、设施选址、覆盖、库存的公开实例与错误对照 | 3 / 3 | 36.992 | `efcc5948ecc09f7167589c211af0553f1ebe4ced6d8568103e0997c7d6e931a2` |
| [七类扩展](../tests/test_p7_m4_extensions.py) | 非线性、凸、随机、在线、多目标、动态规划和分解的公开目标与变异 | 4 / 4 | 17.556 | `4cff9f6ca3d8c69e634c3876e54c5e645167d1e1859c1357e0fa16214bfde178` |
| [定向回归](../checks/m416.py) | G1 至 G11 相关用例、统一入口和整数入口 | 46 / 46 | 273.410 | `de37ff8b5cedb3ad32b2acf16c291751915575114079e3ee0ac2ff5e16f25442` |

**汇总复查。** 53 项全部通过，各组无跳过或异常。汇总摘要 `9ffa0c928a652c42849ea6420895cfcab37423711f82c1154c935e8360ad055e` 复核一致，错误摘要被拒绝。另行运行布局、迁移、需求追踪、预检和后端门禁 44 项，全部通过。源码预检、布局、52 项需求映射及文档链接检查通过。计时为本机单次观察，部分时间与其他检查重叠。

**仍待验收。** 未执行全仓回归，独立选题和重验、九层评分、安全签收仍缺证据。M4.7、M4.8 独立验收待办，M5 暂缓，未测试 S17。正式验收保持开放。

### 1.13 M4.16 证明依赖与开放目标

**版本。** 本地代码 `7c06984c5554226c37c0518156dfe7d4a2435513`，[清单 184](legacy/README.md#184-证明依赖与开放目标)保护 1158 项。含测试和示例的源码标识为 `1ce2b165dfcccd964c9fccf96b83c3d205ad6638e6412dd7c6fba8a4e527160b`。Python 数学核验器和 Lean 数学库保持冻结。

**定位与分类。** [此前的弱不变式样例](#112-m416-开放研究与同版复核)在算法入口第 13 行报告 18 项待证。本版将原来隐含的汇总和轨迹声明一并列入，共 23 个目标。Lean 对 `cut0` 直接报错，另外 4 项受阻，18 项只有局部审计记录。待处理的 5 项中，优先检查 `cut0` 的两条返回分支。执行路径经过第 16 行外层循环，止于第 23 行返回语句。当前前提未能推出 `2 * count ≤ capacity` 以及任意可行竞争解都不超过 `count`。没有把缺少证明判为存在反例。

[额外程序](../tests/test_p7_cut_feedback.py)在容量 5 时进入第 5 行的错误返回，得到具体反例。另一个数学文件中两个引理独立失败，一个引用上游失败引理的声明受阻，一个引理保留局部审计。未观察到审计记录的模拟输入保持未知。

Table 1-13-1. [公开命令重验](guides/agent.md#1730-定位开放目标并重验)的正反对照

| 输入 | 复用声明 | 新根模块字节 | 全量模块字节 | 结果 |
| --- | --- | --- | --- | --- |
| 弱版改强 | `requires3_3`、`cut3`、`cut4` | 69503 | 88258 | 程序族通过，增量与全量公理清单一致 |
| 强版回退到弱版 | 同上 | 63421 | 82176 | 两次均开放，再现原直接失败和受阻链 |

两次均重新核验第 0、1、2 段，父版可复用部分各提交 22656 字节。表中不含父版重建、数学声明和独立对照的额外开销，尚无端到端加速结论。重放强版报告及反馈一致。另将未修复的弱版原样重提，父版局部批次仍开放，命中数为零，独立重验仍定位到 `cut0`。旧版生成的 Lean 文件即使被替换也不会作为新证明执行。直接重放被篡改的回执仍须拒绝。

**多动作复核。** 首次修订 `fe261a2` 在计划 `c1dea5d5730efdedb59da133c54bb0d74e36484d64f91d7ef7b860cb44d719db` 的 58 项定向测试上通过。追加测试发现，两个动作都可用且都正确时，Lean 对不可达的回退分支仍留下 `¬True` 前提下的 `False`。生成器补充 Lean 的矛盾化简步骤。[最终对照](guides/agent.md#1731-对照动作分支和实际反例)中两个动作均正确时全输入定理通过。仅动作 1 返回错误结果时，未闭合分支从第 4 行选择追到第 6 行返回，容量 5 的反例也选择了动作 1。

**适用范围。** 分支定位针对组合程序生成的最弱前置条件。若无法解释分支标签，定位保留在可识别的语句或所属声明。数学声明与已有路径后端也报告依赖，其他后端沿用已有反馈粒度。分段复用限同一核验进程重建的父版模块，不跨进程信任旧产物。方案选择、证明构造和不变式选择仍由研究者负责。

**同版复核。** 计划 `6498f536ce3bee17fe2be83a2f04b23fa09bb733a0ad71a1dfb30ddaed5904c3` 在 G12 原始清单上增加 6 项[证明反馈测试](../tests/test_p7_cut_feedback.py)。平台、测试名称和次数由[证据入口](../checks/m416.py)固定。五领域 3 项、七类扩展 4 项和定向回归 52 项均通过。汇总摘要 `7fd477702648742367f268e1b7e06bca12707141dfed6ef13e470c154664fa7e` 复核一致，使用首次修订的汇总摘要时被拒绝。另跑 51 项量词、向量及工程测试通过，合计 110 项。公开研究命令重放时，B 组返回 `missing_annotation`，C 组首个直接失败为 `math.enough`，修订后程序族通过。预检、布局、52 项需求追踪及文档链接检查通过。

**待验。** 未执行全仓回归、独立选题和独立重验。九层评分、安全签收及 M4.7、M4.8 独立验收待办，M5 暂缓，S17 未测试。

### 1.14 M4.16 跨文件数学依赖重验

**版本。** 本地代码 `3b9879cfdd8d8cbe885bc2a8f1d53727ea0700c1`，对应[清单 185](legacy/README.md#185-跨文件数学依赖重验)。[模块解析器](../orproof/modules.py)保留文件与导入链、声明词元、直接依赖和程序引用路径。声明比较使用传递依赖摘要，`using` 的目标按名称比较。旧文件回执即使展开相同仍会被拒绝。[数学分组](../orproof/math_modules.py)与[程序分段](../orproof/cut_modules.py)只导入本次临时会话中已通过 Lean 审计的模块。

Table 1-14-1. [修订对照](../tests/test_p7_math_modules.py)中的声明和程序重验范围。

| 修订 | 数学声明 | 程序证明 |
| --- | --- | --- |
| 在 `space` 前插入 `idle` | 原三条声明命中，`extra` 的引用编号更新 | 独立数学入口，拒绝旧回执，新回执重放通过 |
| 把 `grows` 的下界从 0 改为 1 | `space` 命中，`grows`、`extra` 重验 | `increments` 保留路径复用并通过全量对照 |
| 修改独立引理 `idle` | 仅 `idle` 改变 | `batches` 五段均命中 |
| 为 `2 * n` 加括号 | 展开不变，`space` 和两个下游引理失效，`idle` 命中 | 第 0 至 3 段重验，仅 `cut4` 命中 |
| [命令行](guides/agent.md#1732-复核跨文件数学依赖)改为 `n + n` | 原三条声明全部重验 | 同样仅 `cut4` 命中，全量对照一致 |

**失败记录。** 首次测试把 `0 - n` 下的 `extra` 预期为依赖受阻。Lean 对 `grows` 和 `extra` 都给出了直接错误。保留两项错误，另加引用相同结论的 `copy` 复现依赖阻塞。共享部分含未证声明时无命中，数学门失败时不产生程序族证明。

**范围。** 共享部分每次重新生成和编译，独立全量核验保留。命中数量不能推断总耗时下降。共享批次中一条失败仍会使整批回退。路径后端在程序引用绑定改变时全量核验，导入关系改变或只改导入文件注释时程序证明保守重验。

**补充对照。** 在临时副本中将 `space` 的引用从 `twice` 改为展开相同的 `alias`，同时删除独立引理 `idle`。两个基础函数命中，`space` 与 `grows` 重验，删除项记为 `removed`。改用未声明名称后，`E_UNBOUND` 指向入口数学文件第 3 行。

**同版复核。** [计划](guides/agent.md#1728-同版证据汇总) `f55d09a04d1f5b72d78bd767aab627f6ecd665588ab0a525005928c9164abcb9` 包括五领域 3 项、七类扩展 4 项和定向回归 56 项。63 项全部通过，汇总摘要 `4e4e2c9a24ecb051369bdd310b413049bab414d3a378e86c59223dcc61f6779d` 重算一致，使用上一版摘要时返回 `receipt mismatch`。另跑 51 项量词、向量与工程测试通过。预检、布局、52 项需求追踪及文档链接检查通过。

**待验。** 未运行全仓回归、独立选题与独立重验。九层评分、安全签收及 M4.7、M4.8 独立验收保留待办。M5 暂缓，S17 未测试。

### 1.15 M4.16 共享批次失败隔离

**版本。** 本地代码 `8c337f80c2d38cdea34c57507bd2b49873171c3a`，对应[清单 186](legacy/README.md#186-共享批次失败隔离)。先用前版用例复现整批回退，再对[数学声明](../orproof/math_modules.py)和[组合程序分段](../orproof/cut_modules.py)启用一次隔离重试。失败批次不授予任何复用权限，独立部分在新会话中通过完整核验后才能被引用。

**失败与复用。** [跨文件用例](../tests/test_p7_isolation.py)中 `bad` 直接失败，`dependent` 受阻。共享同一函数的 `good`、下游 `separate` 及函数 `twice` 仍可复用。故意把 `bad` 送入隔离重试时，Lean 再次拒绝，未导入根模块，保留独立全量日志。[弱不变式程序](../tests/test_p7_cut_feedback.py)第 0 段仍有直接失败，第 1 至 4 段共 10 条局部定理命中。程序族证明仍开放。

Table 1-15-1. [同输入成本对照](guides/agent.md#1733-复核共享批次失败隔离)单次本机观测。

| 输入 | 策略 | 提交模块数 | 提交字节 | 总耗时（秒） |
| --- | --- | ---: | ---: | ---: |
| 跨文件引理 | 全量 | 1 | 5106 | 1.239 |
| 跨文件引理 | 整批 | 2 | 9889 | 2.249 |
| 跨文件引理 | 隔离 | 4 | 15186 | 3.596 |
| 组合程序 | 全量 | 2 | 64005 | 8.542 |
| 组合程序 | 整批 | 5 | 100349 | 11.894 |
| 组合程序 | 隔离 | 7 | 170582 | 19.124 |

**口径。** 两个输入分别使用同一父版、修订与输入预算，按全量、整批、隔离的固定顺序运行。组合程序使用 `annotated(False)`、无实例、父版只定型，包含数学层核验。跨文件隔离组四次提交依次为 4783、4167、1130 和 5106 字节。每组计入初次失败和独立全量核验，模块数按生成的 Lean 源码提交统计，不含工具链内部构建。耗时包含本组工具启动和构建，未计父版准备。组合程序观测期间还有测试在运行。两组隔离策略均增加了总耗时，不能据此推断其他任务的性能。

**重放与复核。** 给 `bad` 和 `dependent` 补入 `0 <= n` 前提后，三种策略均返回 `lemmas_checked`。原策略重放成功，使用整批策略重放隔离回执时返回 `report mismatch`。[同版计划](guides/agent.md#1728-同版证据汇总) `d17b937d5389b922cc9afba082e4a7d3aba5d8b595c9d26e03b37d634d110025` 增加 4 项[隔离测试](../tests/test_p7_isolation.py)。五领域 3 项、七类扩展 4 项和定向回归 60 项全部通过。汇总摘要 `ce260af849a451d5139da917b45d083e88b0f5da561d8101665cfd11f46b588e` 重算一致，使用上一版摘要时返回 `receipt mismatch`。另跑 51 项量词、向量及工程测试通过。预检、布局、52 项需求追踪及文档链接检查通过。

**待验。** 未执行全仓回归、独立选题和独立重验。九层评分、安全签收及 M4.7、M4.8 独立验收保留待办。M5 暂缓，S17 未测试。

### 1.16 M4.16 连续修订会话

**版本。** 本地代码 `61edee83af6bd0375fc91f3543d1ed51548f3749`，对应[清单 187](legacy/README.md#187-连续修订会话)。[会话](../orproof/revisions.py)在相邻修订间保留已封存的独立共享模块。[研究历史](../orproof/research.py)与[公开命令](guides/agent.md#1734-复核连续修订会话)均可使用。每次重放重新建立会话，磁盘旧产物不授权复用。

**四版数学对照。** 仅修改无关引理 `edit`，四版都保留 `bad` 的直接失败和 `dependent` 的依赖阻塞。首版全量核验，第 2 版隔离出 `twice`、`good`、`separate`，第 3、4 版确认封存信息并导入同一模块。两版都重新核验根模块并另做全量检查。三组各版的输入、预算和全量结论一致。新进程从源文件重放，`series.json` 逐字节一致。

Table 1-16-1. 四版数学修订的本机累计成本。

| 策略 | 各版提交次数 | 总次数 | 提交字节 | 总耗时（秒） |
| --- | --- | ---: | ---: | ---: |
| 仅全量核验 | 1、1、1、1 | 4 | 20476 | 5.463 |
| 逐版隔离 | 1、4、4、4 | 13 | 50772 | 12.834 |
| 连续会话 | 1、4、2、2 | 9 | 32872 | 8.917 |

**口径。** 各组依表中顺序运行一次。逐步加总 `study` 的耗时，包含首版、构建、失败重试和独立全量核验，外层文件读取和汇总写入另计。会话相对逐版隔离少提交 35.3% 的字节，本次耗时下降约 30.5%。仅全量核验仍然更快。单次观测不能推断普遍加速。

**组合程序。** 首次测试误将外层不变式修改视为只影响入口。其他分段也读取该契约，实际需要重新提交 25097 字节的共享部分。保留这一失效对照，另将 `state count = 0` 改为 `state count = 0 + 0`。后者仅影响入口，数学与程序两层的共享部分都无需重编译。再加强外层契约时，程序重新分组，数学模块仍可复用。

Table 1-16-2. [三版组合程序](guides/agent.md#1734-复核连续修订会话)连续修改初始化时的本机累计成本。

| 策略 | 各版提交次数 | 总次数 | 提交字节 | 总耗时（秒） |
| --- | --- | ---: | ---: | ---: |
| 仅全量核验 | 2、2、2 | 6 | 192597 | 21.716 |
| 逐版隔离 | 2、6、6 | 14 | 341057 | 38.051 |
| 连续会话 | 2、6、4 | 12 | 307759 | 33.791 |

末版保留 `space` 及第 1 至 4 段的 10 条局部定理。`cut0` 仍直接失败，程序族证明受阻。三组同序各运行一次，观测期间还有同版测试在运行。连续会话较逐版隔离减少两次提交，耗时下降约 11.2%，仍高于仅全量核验。

**拒绝路径。** [定向测试](../tests/test_p7_revisions.py)覆盖封存字节被改、非相邻父版、进程变化、关闭后调用、函数体变化及旧 Lean 文件被替换。篡改封存产物返回 `E_EVIDENCE`，未提交根模块。改变任务、清单、工具链版本或依赖身份会改变复用键。每个证明域只保留一个模块，部分失效时不能拆取其中的其他分支。

**同版复核。** [计划](guides/agent.md#1728-同版证据汇总) `f96df3ab85f182d086a76a2211148197dafe681a97d6a8143af5bc026bd62691` 新增 5 项[连续修订测试](../tests/test_p7_revisions.py)。五领域 3 项、七类扩展 4 项和定向回归 65 项全部通过。汇总摘要 `8412ffc314151a57eb8ab81cdaac09c87f3dafd016bb8643c3b5aceb151df9d3` 重算一致，使用前版摘要时返回 `receipt mismatch`。另跑 51 项量词、向量及工程测试通过。预检、布局、52 项需求追踪及文档链接检查通过。

**待验。** 未执行全仓回归、独立选题和独立重验。九层评分、安全签收及 M4.7、M4.8 独立验收保留待办。M5 暂缓，S17 未测试。

### 1.17 M4.16 参数化对象与证明构造

**范围。** 本地代码 `7c29ad39b47ed109173759219fe8ae746d6a75f0`，对应[清单 188](legacy/README.md#188-参数化对象与证明构造)。按[通用研究能力主线](implementation-plan.md#1131-通用研究能力主线)先检查前三项。沿用 Lean 核验和宿主命题检查，Python 数学核验器冻结。成本优化后置。

Table 1-17-1. [同题复核](guides/agent.md#1735-复核自定义定理和程序契约)与[拒绝路径](../tests/test_p7_construction.py)

| 输入或修改 | 观察结果 |
| --- | --- |
| 参数化二元组、翻转函数和跨文件重排定理 | Lean 核对对象引理和两次实例化后的改写。删去改写后在后续交付证明处失败 |
| 列表、集合、函数参数和自然数折叠 | 声明通过，折叠等式用自然数归纳及归纳假设化简 |
| 过程引用 `rotate(a,b,c)` | 全输入证明和参考执行对应通过。容量为 5 的独立执行得到 `x = 2` |
| 只删去过程的证明引用 | `lowered` 相同，`cut2` 的返回等式未证，`familyBound` 受阻 |
| 破坏导入的对象引理 | 拒绝旧回执，定位到 `Objects.orp` 的 `math.exchange`，`math.rotate` 受阻，未生成程序族模块 |
| 循环引用的前提从 `n <= 7` 改为 `n < 7` | 原前提可由不变式推出，收紧后证明开放。引用不存在的循环返回 `E_NAME` |

另用[四类型参数示例](language/algorithms.md#610-参数化对象与结构化证明)验证一对函数分别变换左右字段。分支中应用本地定理并复用导入的翻转引理，`lemmas` 返回 `lemmas_checked`。此例单独运行。

**边界。** 参数化对象只在数学声明中使用，示例程序通过整数参数引用定理。证明步骤受限，归纳仅覆盖自然数。尚未核对任意对象作为运行时状态时的执行对应。研究者提供了算法与证明，本轮未测独立发现能力。

**同版复核。** 在代码提交的干净导出副本运行[计划](guides/agent.md#1728-同版证据汇总) `ee2704d997b6e8084edde4de57eccb4d677bf760cacc39465703a6539f59d9e5`。首次副本缺少 `formal/bridge/.lake`，扩展组初始化失败，四项均未运行。保留该次记录，补齐本机桥接库构建产物，另开目录从头运行。五领域 3 项、七类扩展 4 项、定向回归 71 项全部通过，其中新增构造测试 6 项。汇总摘要 `43d135769ad6a753e40cddbc0415cd8cc153828f2c7c2a66bdec6da538e2d94e` 重算一致，前版摘要返回 `receipt mismatch`。另跑 51 项量词、向量及工程测试通过。预检、布局、52 项需求追踪和文档链接检查通过。

**待验。** 未运行全仓回归，独立选题、独立重验、九层评分和安全签收仍开放。M4.7、M4.8 独立验收保留待办，M5 暂缓，S17 未测试。

### 1.18 M4.16 对象状态与结构归纳

**范围。** 本地代码 `2167a42a3684b0f8d5e59ee4c3535e0ac9a88598`，对应[清单 189](legacy/README.md#189-对象状态与结构归纳)。[对象程序](language/algorithms.md#612-对象状态与执行对应)可以传入和返回参数化对象、读取字段并顺序更新。支持列表左右折叠、列表结构归纳、泛化初态、实例化归纳假设及按定义转换目标。Python 数学核验器保持冻结。

Table 1-18-1. [公开复核](guides/agent.md#1736-复核对象状态与执行对应)与[拒绝对照](../tests/test_p7_object_state.py)

| 核查内容 | 观察结果 |
| --- | --- |
| 嵌套字段更新 | 写入后读回 −9，交换两条更新时 `latest` 失败 |
| 组合程序 | 对任意初始缓冲区证明计数变化、批次合并和顺序处理等式。错误实例化归纳假设时 `streamed` 的 `exact` 失败 |
| 执行对应 | 单独改变生成的执行代码时 `stateEq1` 失败。把观测 14 伪造成 15 时第二次等式核验拒绝输出 |
| 证据与依赖 | 篡改 `Evaluation.lean` 重放被拒。修改导入文件后拒绝旧回执，重新检查定位到 `Buffer.orp` |
| 程序契约 | 首次引理已进入上下文，自动算术仍未闭合返回目标。加入按定义相等使用已有假设的步骤后通过。保存值偏移 1 时 `cut2` 再次失败 |

另行执行[双仓调拨](language/algorithms.md#613-列表递归与结构归纳)，初始数量 10 和 1，调拨 4 和 3 后得到 3 和 8。收货端多记 1 时，`math.conserved` 直接失败，`math.routeTotal` 受阻。该守恒等式本身不保证非负性。另用[非负调拨量与总量前提](language/algorithms.md#614-任意调拨前缀的库存保证)证明任意前缀之后发货仓库存非负。去掉类型转换时折叠元素类型推断失败。加入显式转换后通过。放宽总量前提再允许多发 1 个单位时，`available` 未证。

**边界。** `machine` 承载对象状态，原整数栈机未扩展对象槽位。当前输出限于闭合整数表达式，递归限于自然数和列表的既有消去方式。执行与规格共享表达式翻译，未证明原生实现。研究者提供了算法和证明，独立未见题仍待验。

**同版复核。** 在与本地提交一致的干净副本中运行[计划](guides/agent.md#1728-同版证据汇总) `a004b8f35c848d9163041dd907846861cd2e2b5fe32dec60878256698109e0d0`。五领域 3 项、七类扩展 4 项、定向回归 78 项全部通过，其中新增对象状态测试 7 项。汇总摘要 `a5426fadae0b465ad0931378b02901597948bfb3eba494b7535d335e1f01ba45` 重算一致，前版摘要返回 `receipt mismatch`。另跑 51 项量词、向量及工程测试通过。预检、布局、52 项需求追踪及文档链接检查通过。

**待验。** 全仓回归、独立选题与重验、九层评分和安全签收仍开放。M4.7、M4.8 独立验收保留待办，M5 暂缓，S17 未测试。

### 1.19 M4.16 外部对象与结构化输出

**本地提交 `fb47924`，对应[清单 190](legacy/README.md#190-外部对象与结构化输出)。** [外部库存实例](guides/agent.md#1737-外部对象与结构化输出)原样读回两个带标签的仓位和请求列表。执行一次固定调拨 4 后，库存从 10、1 变为 6、5。Lean 核验输出记录与列表的完整等式。这里的 `execution_checked` 只覆盖实例。请求遍历、条件发货、非负库存的输入契约和原生实现对应仍待补。

Windows x64、Python 3.11.18、Lean 4.19.0、Z3 5.5.0。干净副本首次运行缺少 Lean 构建目录，按交接指引构建后通过。预检覆盖 1162 个保护项、52 项需求。外部对象 3 项、原对象状态 7 项、布局迁移与追踪预检 36 项通过。空列表、单笔和多笔输入均已读回。重复字段、错误类型、负请求、字节变化后重放和伪造字段均被拒绝。原工作区有四个 Git 忽略的阅读配置，源码预检会报告额外文件，保留原配置并在独立副本复核。

本机 88 项计划摘要为 `4eb705ac554c28be98ee89f418e588a5847516cee3d2c14ac8f63b5c9efc0085`。计划摘要只标识测试集合和环境，独立选题、全仓回归、九层评分与安全签收仍开放。

**同版复核中的失败。** 五领域组 3 项通过。扩展组初始化失败，4 项未运行。单独重现定位到 `Mathlib.Analysis.SpecificLimits.Basic` 缺少编译文件。只构建 Bridge 没有覆盖扩展证明的全部依赖。保留原失败记录，另行恢复固定版本的 Mathlib 缓存。

### 1.20 M4.16 对象条件分支与列表循环

**本地提交 `e73d36c`，对应[清单 191](legacy/README.md#191-对象条件分支与列表循环)。** [整单发货](guides/agent.md#1738-对象条件分支与列表循环)用通用条件表达式和列表左折叠处理来自外部的请求。Lean 按请求列表结构归纳证明任意前缀的库存安全、总量守恒和完整状态与单独声明的规格相等。单步标签保持另证。两种写法共享表达式翻译和折叠语义。未证明原生执行器的全输入精化。

在与 A1 相同的 Windows 工具版本上，独立副本预检通过。[对象调拨测试](../tests/test_p7_dispatch.py) 4 项和工程、迁移、追踪与预检测试 36 项通过。初始库存 10、1，单笔 10 后得到 0、11，单笔 11 时拒发。列表 4、3、5 后得到 3、8。先拒绝 11 再处理 0、10、1 后得到 0、11。负库存被 `valid` 拒绝。把守卫改为严格小于，旧回执失效且 `filled` 失败。无条件发货使 `retained` 失败。

在 A2 副本补齐 Mathlib 模块后，单独执行 `tests.test_p7_m4_extensions` 的 4 项测试全部通过。该结果只属于 A2。本机 92 项计划摘要为 `78dab0b8143468985d818771e5fa6979b573b74d34ab78760ef93005980d6658`。后续先验证拆单策略的动态求解与请求重放。保留整单发货作为独立对照。全仓回归、独立选题、独立重验、九层评分与安全签收仍待补。

### 1.21 M4.16 对象状态与动态求解

**本地提交 `5ac1c1e`，对应[清单 192](legacy/README.md#192-对象状态与动态求解)。** [拆单程序](../examples/p7/construction/Split.orp)将对象字段、每笔需求和运力作为动态整数模型的三个上界。求解器只提议整数见证，原有 Lean 核验入口检查局部可行性和最优性。程序按已处理的输入前缀核对完整对象，比较直接计算和求解更新。每次核验使用当前状态，未经核验的后继不进入已提交前缀。

Table 1-21-1. [拆单实例](guides/agent.md#1739-核对动态拆单与状态更新)的请求与结果。

| 已处理笔数 | 库存、需求、运力上界 | 最优见证 | 更新后发货仓、收货仓 |
| --- | --- | --- | --- |
| 0 | 10、4、4 | 4 | 6、5 |
| 1 | 6、3、4 | 3 | 3、8 |
| 2 | 3、5、4 | 3 | 0、11 |

**结论范围。** [参考算法](../examples/p7/construction/Partial.orp)证明任意非负库存下直接取最小值满足全部界且支配可行发货量，逐步保留标签并对任意请求前缀证明安全与总量守恒。动态求解的逐步对应只覆盖实际运行。当前只有单变量整数上界模型，数学表达式和输入翻译仍需信任。核验器没有加入库存专用规则。

**失败记录。** 首次运行在生成成本记录时缺少 `prefix_steps`，命令失败。补充已处理元素数后，重跑得到 0、1、2 和完整回执。另对初始库存 1、运力 1、两笔需求均为 1、单位收益依次为 1 和 10 的实例验证跨期声明。第一笔即发货的收益为 1，延至第二笔收益为 10。Lean 在 `globalClaim` 的 `decide` 处判定后者不超过前者的命题为假。保留该反例，禁止从局部最优推出总收益最优。

**复核环境。** Windows x64、Python 3.11.18、Lean 4.19.0、Z3 5.5.0。独立副本预检覆盖 1163 项受保护文件和 52 项需求，布局、迁移、追踪与预检测试 36 项通过。98 项同版计划摘要为 `b7e0e39e6f61f04fc24441e111a6e90e71a98f43aa20684b06c49c281e01d841`。计划与实跑结果分开登记。正式验收保持开放。

[动态折叠专项测试](../tests/test_p7_solve_fold.py) 6 项通过。覆盖三笔拆单、零上界跳过、预算耗尽、非最优见证、错误更新、标量状态重放、前缀模块篡改和回复身份检查。标量案例复用同一执行器，不引用库存对象。

### 1.22 M4.16 函数参数与限容选择

**本地提交 `32cb91b`，对应[清单 193](legacy/README.md#193-函数参数与限容选择)。** 将用户声明的函数直接传入其他函数，记录定义依赖。[选择模块](guides/agent.md#1740-查找与限容入栈)对任意元素类型和布尔谓词证明查找与过滤首项一致。另以列表归纳证明限容更新保持元素数与剩余容量之和。

输入为 −2、0、7、3、−1、8。选取正数时得到 7、3、8，容量 2 的栈从栈顶到栈底为 3、7。只改变谓词为选取负数时，筛选结果变为 −2、−1，栈中为 −1、−2。撤去容量扣减时 `preserved` 未证。空筛选结果返回空列表。

Windows 独立副本中[选择测试](../tests/test_p7_selection.py) 3 项和工程、迁移、追踪及预检测试 36 项通过。初次生成计划时未设置外部清单，收到 `baseline mismatch`。设置清单 193 后预检覆盖 1163 项受保护文件和 52 项需求，101 项计划摘要为 `01c73d7a1d240a4340a7bae8a1cdd36b41f02304adecb37ef4aeddf2cf86b752`。未将计划计作实跑。下一步验证用户定义的递归类型、结构归纳和显式栈与递归访问顺序的对应，满栈跳过策略不可用于宣称完整遍历。

### 1.23 M4.16 递归类型与显式栈

**本地提交 `1c00206`，对应[清单 194](legacy/README.md#194-递归类型与显式栈)。** [递归类型](language/algorithms.md#619-递归类型与结构归纳)允许直接递归字段。Lean 核验了任意树的访问长度与节点数相等，以及从任意栈尾和访问记录开始，显式栈与递归先序遍历的结果一致。初版步数把根节点的一步放在两棵子树之后，证明中的 `change` 无法按定义化简。把步数定义改为先处理根，再依次处理左右子树后通过。

[限容样例](guides/agent.md#1741-递归遍历与显式栈)在容量 3 时得到 7、3、5、9。对任意合法初态只证明栈长不超限。尚未证明任意树所需的最小容量或限容执行的一般完成条件。漏掉右子树使 `visited` 未证，交换入栈顺序使 `stackOrder` 未证。

Windows 独立副本中[递归测试](../tests/test_p7_recursive.py) 5 项及工程、迁移、追踪、预检测试 36 项通过，预检覆盖 1163 项受保护文件和 52 项需求。106 项计划摘要为 `3d6dce4f1bc17aff21c21913ac6f90f221578055dd8c8f7aae036b0f7b6fb62c`。尚未实跑本版全部计划。共享翻译、原生实现对应和独立评估仍待复核。

**补充提交 `1de2998`。** [容量证明](../examples/p7/construction/StackBound.orp)补上任意树的完成条件。若栈尾长度加上 `slots(t)` 不超过容量，执行 `ticks(t)` 步后栈尾不变，访问记录恰好追加先序遍历结果。删除左子树期间预留的一个位置后，`enough` 无法根据定义完成证明。未证明容量下界。

复用清单 194，保留上版记录。新版递归测试 6 项通过。加入新样例和测试后的 107 项计划摘要为 `9d59a0c07adecffd80d6c1025576eb7f205ef5047e732ed1aa7b3e1922f921c1`。同版汇总另计。

### 1.24 M4.16 折叠对应与跨平台执行

**本地提交 `1b298e6`，对应[清单 195](legacy/README.md#195-结构折叠对应)。** 对每个递归类型生成独立于具体样例的 [Lean 折叠等式](guides/agent.md#1742-核对结构折叠)。等式左边使用可执行访问函数，右边使用归纳类型的递归原理。两边共用已解析的字段和构造子声明。该证明未覆盖源文本解析和 Lean 原生编译器。

在 Windows 新副本执行默认构建后，前两次运行均缺少 `ORProof.Expected`。[补建依赖](guides/commands.md#2-当前开发入口)后，树例的 `foldEq0` 和 `host_foldEq0` 公理列表均为空。调换未访问分支的递归实参使对应证明失败。8 项折叠及递归测试和 36 项工程检查通过。109 项计划摘要为 `81298b959d184f31582b13ebe686402976bab662c93f8abd18bdb7917cf347cc`。

**前版 A1 失败复核。** 提交 `fb47924` 的 88 项汇总回执摘要为 `98058cef5cac9834cd30e03eb0a8e37781241e0eaf52ddc5b1d17238f748c8ef`。使用原计划复核后摘要一致，领域组通过 3 项，扩展组 4 项未运行，定向组通过 78 项、失败 3 项。单独复现时，导入测试错误转换了换行，外部求解脚本启动失败，证明文件实际占 5233 字节而提交量为 5106 字节。

**本地提交 `3a1fbe5`，对应[清单 196](legacy/README.md#196-跨平台执行与原始字节)。** 导入测试按原始字节比较，证明文件直接写入向 Lean 提交的 UTF-8 字节。Windows 下显式指定的 Python 求解脚本用当前解释器启动，保留原有预算限制和证书核验。前述 3 项复测通过。另行执行的 36 项工程、迁移、追踪与预检测试及 8 项折叠与递归测试全部通过。预检覆盖 1163 项保护文件和 52 项需求。本版 109 项计划摘要为 `18c1450c6d891a1d0e4ec6e6409f3ab75253666c6a2311c297b56a3b84899e82`。原版记录单独保留。

### 1.25 M4.16 标量调用与对象对照

**本地提交 `2f94137`，对应[清单 197](legacy/README.md#197-标量调用与对象对照)。** [容量对照](guides/agent.md#1743-同一容量问题的两条执行路径)先试用返回整数的辅助过程，赋值到自然数状态时发生类型错误。统一为自然数后，路径和循环后端均不支持此次调用。保留原过程和契约，在循环后端报告过程形状不支持时转交组合后端核验。同一程序修订 `200aeb24a05bf6e90a46149ca2d7a2db9b56e005d98010e1f219610190022765` 取得全输入参考执行证明。

容量依次为 0、4、5、14、20 时，两条路径的件数均为 0、2、2、7、7。对象程序独立证明任意自然数容量和件数上限下的最优性。把标量过程返回值由加 1 改为加 2，`familyBound` 受阻。将对象程序的容量守卫改为严格小于，`optimal` 未证。尚未核对每步动作、异常和原生运行时对应。

Windows 独立副本完成 3 项新测试、36 项工程检查及 1 项原有程序契约测试。112 项计划摘要为 `f427699eb78b826b890440092fb2a0835bdf32d05392290b4ae1d25a787ad83e`。前版回执不计入本版。

## 2. 功能需求

### 2.1 语言、程序与证据

Table 2-1-1. 语言、程序与证据的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R01 | 问题族与绑定 | 案例核验 | [problem](../core/problem/__init__.py) | [immutable_multi_binding](../tests/test_problem.py)、[bad_inputs](../tests/test_problem.py) | - | 扩展到新输入域时重验形状和身份 |
| R02 | 数学表达式 | 部分 | [terms.py](../core/math/terms.py)、[definedness.py](../core/problem/definedness.py)、[finite.py](../core/finite.py)、[frontends/finite.py](../frontends/finite.py)、[keyed.py](../formal/keyed.py)、[modules.py](../orproof/modules.py)、[construction.py](../orproof/construction.py) | [empty_numeric_folds_are_computed_keys_even_if_never_read](../tests/test_dynamic_keys.py)、[empty_fold_keys_remain_dynamic_under_nested_lookups](../tests/test_keyed.py)、[empty_decision_is_a_witness_and_tiny_gains_are_exact](../tests/test_keyed_optimum.py)、[kernel_rejects_suboptimal_infeasible_and_mispriced_witnesses](../tests/test_keyed_optimum.py)、[independent_source_rejects_a_different_tied_witness](../tests/test_keyed_optimum.py)、[wrong_type_even_if_every_numeric_outcome_agrees](../tests/test_keyed.py)、[lexical_substitutions_preserving_normalized_values_still_change_inputs](../tests/test_keyed.py)、[partial_map_and_exact_results_replay_only_with_matching_profile](../tests/test_keyed_rational.py)、[kernel_rejects_changed_fraction_flags_and_missing_infeasible_point](../tests/test_keyed_rational.py)、[reached_operations_require_valid_operands_in_both_representations](../tests/test_keyed.py)、[omitting_dense_domain_fails_the_host_claim](../tests/test_keyed.py)、[nested_short_circuits_and_copies_have_source_histograms](../tests/test_keyed.py)、[kernel_rejects_false_read_reports_even_when_the_translation_holds](../tests/test_keyed.py)、[both_profiles_and_cold_proof](../tests/test_keyed.py)、[kernel_rejects_wrong_layout_domain_and_infeasible_changes](../tests/test_keyed.py)、[index_and_short_circuit](../tests/test_math.py)、[knapsack](../tests/differential/test_replay.py)、[finite_task_coverage](../tests/test_definedness.py)、[guarded_index_and_divisor](../tests/test_definedness.py)、[infeasible_point_still_checks_reachable_branch](../tests/test_definedness.py)、[lean_reachable_domain](../tests/test_revision.py)、[nested_shadowing_unreachable_divisor_and_infeasible_points](../tests/test_reachability.py)、[omitted_unreached_site_wrong_context_path_rule_or_count](../tests/test_reachability.py)、[ordered_selection_all_decisions](../tests/test_finite.py)、[differential_rejects_changed_values_predicates_costs_and_visits](../tests/test_finite.py)、[assignment_covers_all_points_and_nested_origins](../tests/test_dynamic_keys.py)、[missing_key_on_infeasible_point_and_in_assumption](../tests/test_dynamic_keys.py)、[dependency_revision](../tests/test_p7_g456.py)、[parametric_proof_and_induction](../tests/test_p7_construction.py)、[recursive_proof_failure](../tests/test_p7_object_state.py) | [evalDomain](../formal/ORProof/VectorTask.lean)、[evaluateDomain](../formal/ORProof/VectorTask.lean)、[referenceDomain](../formal/ORProof/VectorTask.lean)、[totalDomain](../formal/ORProof/Reachability.lean)、[readSlot](../formal/ORProof/Finite.lean)、[quantified](../formal/ORProof/Finite.lean)、[dynamicRead](../formal/ORProof/Finite.lean)、[dynamicHas](../formal/ORProof/Finite.lean)、[preserves](../formal/ORProof/Keyed.lean)、[present](../formal/ORProof/KeyedVisits.lean)、[bothDomains](../formal/ORProof/KeyedDomain.lean)、[exactAnswer](../formal/ORProof/KeyedOptimal.lean) | 已核验有限整数和有理数映射的实例翻译、两侧定义域、逐键次数及实例最优性，解码与一般输入族待核验 |
| R03 | 独立宿主契约 | 部分 | [spec.py](../core/contracts/spec.py) | [cannot_change_host](../tests/test_contracts.py)、[finite_preconditions](../tests/test_contracts.py)、[refuse_upgrade](../tests/test_semantics.py) | - | 一般程序前提仍需证明覆盖宿主输入域 |
| R04 | 保证和参照语义 | 部分 | [check.py](../core/contracts/check.py) | [zero_and_negative](../tests/test_contracts.py)、[nonworse_is_pointwise](../tests/test_contracts.py)、[neighborhood_changes](../tests/test_contracts.py) | [ratio_of_lower](../formal/ORProof/Optimization.lean) | 补齐不同目标域与停止规则的组合验收 |
| R05 | 命令式算法 | 部分 | [lower.py](../core/program/lower.py)、[path_goals.py](../formal/path_goals.py)、[local_goals.py](../formal/local_goals.py)、[knapsack.py](../library/knapsack.py)、[driver.py](../orproof/driver.py)、[composition.py](../orproof/composition.py)、[family.py](../orproof/family.py)、[construction.py](../orproof/construction.py) | [recursive_exact_knapsack](../tests/test_program.py)、[mutual_rank_checked_on_each_edge](../tests/test_program.py)、[fallback_parallel_update_and_early_exit](../tests/test_obligations.py)、[sequential_and_nested_cutpoints_and_independent_ranks](../tests/test_loop_frames.py)、[choice_and_vector_write_cannot_retain_initial_values](../tests/test_loop_frames.py)、[wrong_accumulator_with_correct_point_and_value](../tests/test_knapsack_proof.py)、[direct](../tests/test_p7_unified.py)、[trace_and_corruption](../tests/test_p7_g456.py)、[wrong_straight_line](../tests/test_p7_research_api.py)、[contract_uses_lemma](../tests/test_p7_construction.py)、[batch_correspondence](../tests/test_p7_object_state.py) | [optimal](../formal/ORProof/Knapsack.lean)、[total](../formal/ORProof/Paths.lean)、[backtrackStep](../formal/ORProof/Knapsack.lean)、[backtrackOptimal](../formal/ORProof/Knapsack.lean)、[backwardPreserves](../formal/ORProof/KnapsackLoop.lean)、[runOptimal](../formal/ORProof/KnapsackLoop.lean)、[correct](../formal/ORProof/TableCorrect.lean)、[corresponds](../formal/ORProof/TableSource.lean) | 一般递归和嵌套循环仍需族级终止证明 |
| R06 | 允许动作与选择器 | 案例核验 | [runtime.py](../core/program/runtime.py)、[draft.py](../core/program/draft.py) | [choice_quantifiers_fallback_and_frontier](../tests/test_program.py)、[scalar_checked_export_and_changed_selector](../tests/test_refinement.py)、[order_changes_default_but_not_all_paths](../tests/test_obligations.py) | [selectSpec](../formal/ORProof/Refinement.lean)、[selector](../formal/ORProof/Paths.lean) | 执行细化覆盖指定选择器 |
| R07 | 开放目标与定位 | 部分 | [lower.py](../core/program/lower.py)、[obligations.py](../frontends/obligations.py)、[feedback.py](../orproof/feedback.py)、[research.py](../orproof/research.py)、[diagnosis.py](../orproof/diagnosis.py)、[modules.py](../orproof/modules.py)、[construction.py](../orproof/construction.py) | [hole_blocks_only_reached_path](../tests/test_program.py)、[reject_zero_step_missing_action_and_wrong_exit](../tests/test_loop_kernel.py)、[omitted_branch_default_success_is_insufficient](../tests/test_obligations.py)、[row_major_address_requires_a_valid_row_and_column](../tests/test_loop_frames.py)、[sums_guard_bound_access_even_when_equality_is_reflexive](../tests/test_loop_frames.py)、[table_task_proves_local_bounds_but_keeps_missing_recurrence_open](../tests/test_loop_frames.py)、[preconditions](../tests/test_p7_g456.py)、[external_revisions_and_controls](../tests/test_p7_research_api.py)、[branch_counterexample](../tests/test_p7_cut_feedback.py)、[alternative_return_and_impossible_fallback](../tests/test_p7_cut_feedback.py)、[independent_and_dependent_lemmas](../tests/test_p7_cut_feedback.py)、[shift_and_replay](../tests/test_p7_math_modules.py)、[failed_root_and_failed_shared](../tests/test_p7_math_modules.py)、[open_cut_with_independent_sections](../tests/test_p7_isolation.py)、[rejected_retry_never_imported](../tests/test_p7_isolation.py)、[corrupt_seal_and_closed_session](../tests/test_p7_revisions.py)、[dependency_change_and_parent_fork](../tests/test_p7_revisions.py)、[type_and_proof_errors](../tests/test_p7_construction.py)、[translation_mismatch](../tests/test_p7_object_state.py) | [wp](../formal/ORProof/Paths.lean) | 跨过程局部缺口的独立重验待补 |
| R08 | 参数化程序证明 | 案例核验 | [loops.py](../formal/loops.py)、[vector.py](../formal/vector.py)、[family.py](../orproof/family.py) | [universal_optimality_with_all_choices](../tests/test_loop_kernel.py)、[universal_and_edge_executions](../tests/test_move_first.py)、[generated_loop_and_scope](../tests/test_vector_loop.py)、[renaming_and_total_unused_bindings_preserve_goals](../tests/test_vector_loop.py)、[rational_parallel_writes_and_conditional_readback](../tests/test_vector_loop.py)、[two_consumers_and_replay](../tests/test_p7_g456.py) | [sound](../formal/ORProof/Loop.lean)、[sound](../formal/ORProof/FamilyCost.lean)、[compute_exact](../formal/ORProof/FamilyCost.lean) | 证明规则支持选定的程序片段 |
| R09 | 搜索与证书重放 | 案例核验 | [proofs.py](../core/search/proofs.py) | [five_jobs_without_search](../tests/test_regions.py)、[scope_no_upward_inheritance_and_no_scores](../tests/test_regions.py)、[reject_wrong_center_instance_and_neighborhood](../tests/test_two_opt.py) | [cover](../formal/ORProof/Regions.lean) | 独立重验限已接入的证书类型 |
| R10 | 实现对应 | 部分 | [refinement.py](../formal/refinement.py) | [replaced_artifact_never_checked_as_the_current_one](../tests/test_refinement.py)、[equal_cost_does_not_hide_a_different_decision](../tests/test_refinement.py) | [transfer](../formal/ORProof/Refinement.lean) | Python 和二进制实现的普遍细化仍开放 |
| R11 | 算法标准库 | 部分 | [knapsack.py](../library/knapsack.py)、[two_opt.py](../library/two_opt.py) | [same_contract_with_no_point_enumeration](../tests/test_knapsack_proof.py)、[write_order_is_checked_even_for_equal_values](../tests/test_knapsack_proof.py)、[loop_execution_and_locality_on_another_recurrence](../tests/test_knapsack_proof.py)、[same_point_does_not_upgrade_the_program_theorem](../tests/test_knapsack_proof.py)、[structured_code_rejects_changed_control_data_and_specification](../tests/test_knapsack_proof.py)、[kernel_rejects_stale_graph_and_stale_parser_together](../tests/test_source_program.py)、[independent_lean_file_rejects_a_different_original](../tests/test_source_program.py)、[sample_with_no_improvement_is_not_a_proof](../tests/test_two_opt.py) | [solve](../formal/ORProof/Knapsack.lean)、[computed](../formal/ORProof/TableLoop.lean)、[checkedWrites](../formal/ORProof/TableLoop.lean)、[matchesRun](../formal/ORProof/KnapsackLoop.lean) | 精确与启发式组件的统一扩展接口待验收 |

### 2.2 算法搜索、Agent 与扩展

Table 2-2-1. 算法搜索、Agent 与扩展的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R12 | 保证反推条件 | 部分 | [projection.py](../core/analysis/projection.py)、[threshold.py](../library/threshold.py)、[core/synthesis/branch_bound.py](../core/synthesis/branch_bound.py)、[formal/branch_bound.py](../formal/branch_bound.py)、[face.py](../core/synthesis/face.py)、[formal/face.py](../formal/face.py)、[formal/face_link.py](../formal/face_link.py) | [direction_and_integer_threshold](../tests/test_branch_bound.py)、[missing_wrong_and_gapped_children](../tests/test_branch_bound.py)、[bypass_host_rejected_by_lean](../tests/test_branch_bound.py)、[withdrawn_sources_and_changed_chooser](../tests/test_parameter_projection.py)、[non_scheduling_projection_with_nonunit_coefficients](../tests/test_parameter_projection.py)、[transfer_and_limit](../tests/test_separation.py)、[permutation_reverse_and_conditional_scope](../tests/test_face.py)、[corrupt_origins_weights_and_omitted_basis](../tests/test_face.py)、[contradiction_never_yields_a_coordinate](../tests/test_face.py)、[kernel_refuses_forged_conditional_even_without_host_guard](../tests/test_face.py)、[checked_leaf_and_exclusion](../tests/test_face_link.py)、[independent_rejection_by_the_kernel](../tests/test_face_link.py) | [capacity](../formal/ORProof/Allocation.lean)、[retained](../formal/ORProof/Separation.lean)、[threshold](../formal/ORProof/BranchBound.lean)、[join](../formal/ORProof/BranchBound.lean)、[active](../formal/ORProof/Face.lean)、[coordinate](../formal/ORProof/Face.lean)、[integer_exclusion](../formal/ORProof/FaceLink.lean) | 已反推整数门槛及未取整界取等的必要条件，多参数联合推导仍待扩展 |
| R13 | 结构搜索 | 部分 | [patches.py](../core/synthesis/patches.py)、[schedule_search.py](../library/schedule_search.py) | [new_subroutine_and_score_without_proof_rule](../tests/test_synthesis.py)、[original_locations_and_lean_recheck](../tests/test_schedule_rewrites.py) | [permutation](../formal/ORProof/Indexed.lean) | 扫描补丁由 Agent 提交，独立发现未验收 |
| R14 | 反例筛选 | 案例核验 | [queue.py](../core/synthesis/queue.py) | [real_counterexample_does_not_transfer_to_repaired_program](../tests/test_synthesis.py)、[abstract_violation_cannot_reject](../tests/test_synthesis.py) | - | 仅按已重放的具体失败排除当前程序 |
| R15 | 冻结与选择 | 案例核验 | [evaluation.py](../core/synthesis/evaluation.py)、[rounds.py](../core/synthesis/rounds.py)、[branch_search.py](../core/synthesis/branch_search.py)、[branch_trial.py](../frontends/branch_trial.py)、[face_trial.py](../frontends/face_trial.py) | [kernel_freeze_then_evaluate](../tests/test_selection.py)、[no_retuning_or_repeated_evaluation](../tests/test_selection.py)、[no_sufficient_parameter_keeps_class_open](../tests/test_selection.py)、[selector_blind_to_names_incumbent_and_identity](../tests/test_branch_trial.py)、[pause_repair_cold_replay_and_goal](../tests/test_branch_trial.py)、[registered_minimum_with_unresolved_leaves](../tests/test_branch_trial.py)、[forged_decision_or_evidence_fails](../tests/test_branch_trial.py)、[frozen_extension_restore_and_replay](../tests/test_face.py)、[rank_deficient_registered_input](../tests/test_face.py) | - | 同一宿主轮次内隔离留出评价，独立盲测仍需数据保管 |
| R16 | 增量重验 | 案例核验 | [derivation.py](../core/derivation.py)、[incremental.py](../formal/incremental.py)、[recheck.py](../core/recheck.py)、[obligations.py](../formal/obligations.py)、[branch_cache.py](../formal/branch_cache.py)、[dependencies.py](../core/dependencies.py)、[local_goals.py](../formal/local_goals.py)、[local_proofs.py](../formal/local_proofs.py) | [single_leaf_and_ancestor_closure](../tests/test_branch_review.py)、[only_goal_rule_and_cut](../tests/test_branch_review.py)、[direction_and_cold](../tests/test_branch_review.py)、[failed_replay_and_timeout_do_not_commit](../tests/test_branch_review.py)、[withdrawal_reselects_independent_path_and_matches_cold_replay](../tests/test_instances.py)、[score_rebind_and_cold_agree](../tests/test_recheck.py)、[task_and_rule_invalidation_against_cold](../tests/test_recheck.py)、[regression_inputs_follow_actual_revision](../tests/test_recheck.py)、[original_domain_and_accounting](../tests/test_separation.py)、[cold_and_incremental](../tests/test_obligations.py)、[cold_replay_checks_prior_proof_and_never_trusts_local_cache](../tests/test_revision.py)、[guard_changes_reachability_and_pending_is_never_reused](../tests/test_local_proofs.py)、[cycle_and_callers_lose_implementation_even_when_interface_survives](../tests/test_local_proofs.py)、[score_is_a_dependency_of_fixed_successors_only](../tests/test_local_proofs.py)、[nested_may_write_invalidates_exit_and_cold_matches](../tests/test_loop_frames.py) | [finite_total](../formal/ORProof/Separation.lean)、[Within](../formal/ORProof/Paths.lean) | 标量循环和整数分支已支持增量重验。统一任务可复用局部条件命题，过程组合与完整路径覆盖仍待证明。跨进程重放全部证据 |
| R17 | 结构化反馈 | 案例核验 | [agent.py](../frontends/agent.py)、[inspection.py](../core/synthesis/inspection.py)、[feedback.py](../core/feedback.py)、[synthesize.py](../frontends/synthesize.py)、[frontends/gap.py](../frontends/gap.py)、[gap_session.py](../frontends/gap_session.py)、[branch_agent.py](../frontends/branch_agent.py)、[replay_diff.py](../core/replay_diff.py) | [direction_constraint_and_goal_follow_only_rebuilt_origins](../tests/test_replay_diff.py)、[pinned_cli_separates_authenticity_from_body_mismatch](../tests/test_replay_diff.py)、[hole_blocks_only_reached_path](../tests/test_program.py)、[forged_checkpoint_and_changed_host](../tests/test_synthesis.py)、[repair_from_patch_pointer](../tests/test_agent.py)、[second_domain_json_lines](../tests/test_agent.py)、[local_rank_failure_has_trace_context_and_blocked_parent](../tests/test_repair.py)、[json_only_repair_split_run](../tests/test_repair.py)、[agent_alternative](../tests/test_separation.py)、[budget_missing_premises_and_exhaustion](../tests/test_gap.py)、[two_hosts_cross_process_match_uninterrupted](../tests/test_gap_session.py)、[json_repair_check_undo_restart](../tests/test_branch_agent.py)、[p0033_fixed_lower_goal](../tests/test_branch_agent.py) | [targets](../formal/ORProof/Gap.lean) | 已用结构化消息修复循环递减失败和分支行乘子错误，其他失败类型仍需单独验证 |
| R18 | 权限与修订 | 案例核验 | [patches.py](../core/synthesis/patches.py)、[agent.py](../core/agent.py)、[journal.py](../core/journal.py)、[core/synthesis/gap.py](../core/synthesis/gap.py)、[verified_journal.py](../core/verified_journal.py)、[branch_policy.py](../core/synthesis/branch_policy.py) | [locked_sites_local_writes_and_types](../tests/test_synthesis.py)、[seed_and_independent_revision](../tests/test_synthesis.py)、[permission_and_scope_failures_are_atomic](../tests/test_agent.py)、[conflict_after_undo_and_concurrent_apply](../tests/test_agent.py)、[branch_history_and_detached_snapshots](../tests/test_agent.py)、[helper_cannot_expand_caller_reads](../tests/test_agent.py)、[cross_process_replay_runs_checker](../tests/test_recheck.py)、[restore_replays_lean_and_withholds_unavailable_proof](../tests/test_recheck.py)、[authority](../tests/test_separation.py)、[untrusted_scope_ratio_and_parent](../tests/test_gap.py)、[cross_host_policy_and_writer](../tests/test_gap_session.py)、[locked_contract_stale_and_interruption](../tests/test_branch_agent.py)、[splits_are_charged_and_recovery_never_solves](../tests/test_branch_agent.py)、[weaker_certificate_preserves_active_bound](../tests/test_branch_agent.py) | - | 撤销不退回已用额度，文件保管和外部检查点仍依赖宿主 |
| R19 | 冻结核心扩展 | 部分 | [program.py](../frontends/program.py)、[vector.py](../formal/vector.py)、[search.py](../core/program/search.py)、[runtime.py](../core/program/runtime.py) | [exact_and_matching_all_graphs_against_frozen_oracle](../tests/test_p7_unweighted.py)、[bad_guard_repeats_edge_and_breaks_rank](../tests/test_p7_unweighted.py)、[mathematical_step_missing_endpoint_fails_lean](../tests/test_p7_unweighted.py)、[search_preferred_runs_with_universal_proofs](../tests/test_p7_unweighted.py)、[wrong_update_or_stronger_bound_cannot_use_matching_rules](../tests/test_p7_unweighted.py)、[min_to_max_breaks_balance_and_generated_theorem](../tests/test_p7_weighted.py) | [sound](../formal/ORProof/Loop.lean) | [精确法](../examples/p7/cover/exact.orp)与[匹配法](../examples/p7/cover/matching.orp)共用[模型](../examples/p7/cover/model.json)。[连接引理](../library/p7/Link.lean)在第二轮冻结后核验，仍需未见问题验收 |
| R20 | 旧版兼容 | 案例核验 | [orproof.py](../legacy/orproof.py) | [fixtures](../tests/compat/test_legacy.py)、[legacy_malformed_nodes_are_not_repaired](../tests/test_regions.py) | - | 保留双入口和既有证书的原适用域 |

### 2.3 数学结构、建模与知识库

Table 2-3-1. 数学结构、建模与知识库的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R21 | 用户数学结构 | 案例核验 | [structure.py](../core/math/structure.py)、[structures.py](../formal/structures.py) | [uninterpreted_law_not_needed_for_execution](../tests/test_structures.py)、[law_failure_and_replay](../tests/test_structures.py) | - | 已覆盖有限结构及受支持的定理实例 |
| R22 | 可信核验边界 | 部分 | [kernel.py](../formal/kernel.py)、[receipts.py](../formal/receipts.py)、[vector_task.py](../formal/vector_task.py)、[vector_claims.py](../formal/vector_claims.py)、[named.py](../formal/named.py)、[keyed.py](../formal/keyed.py)、[expected.py](../formal/expected.py)、[semantics.py](../core/semantics.py) | [axioms_and_library_sources_have_to_match](../tests/test_revision_source.py)、[identical_producer_cannot_hide_missing_or_swapped_revision](../tests/test_revision_source.py)、[another_optimal_assignment_cannot_stand_for_returned_output](../tests/test_vector_claims.py)、[definitional_alias_and_weaker_domain](../tests/test_vector_claims.py)、[review_retains_host_statements_and_producer_digest](../tests/test_vector_order.py)、[opposite_inequality_proves_only_the_other_task](../tests/test_translation_fields.py)、[projection_cli_locates_reidentified_rule](../tests/test_translation_fields.py)、[definitional_equality_does_not_bind_the_declared_origin](../tests/test_expected.py)、[same_snapshot_does_not_allow_reversing_inclusion](../tests/test_expected.py)、[incomplete_kernel_transcript_cannot_prove_translation](../tests/test_keyed.py)、[capture_omission_and_altered_guard_rejected_even_without_value_change](../tests/test_named.py)、[missing_goal_cycles_false_verdict_and_scope](../tests/test_loop_kernel.py)、[mutated_semantics_fail_in_lean](../tests/test_move_first.py)、[cli_replays_host_source_not_cached_result](../tests/test_vector_loop.py)、[score_edit_keeps_preservation_but_invalidates_saved_scope](../tests/test_p7_unweighted.py)、[expectation_from_original_task](../tests/test_vector_order.py)、[lock_checked_before_loading_packages](../tests/test_vector_order.py)、[import_coverage_and_receipt](../tests/test_vector_order.py)、[transitive_closure_and_artifacts](../tests/test_source_order.py)、[clean_lean_build_without_cached_project_modules](../tests/test_source_order.py)、[local_strict_replay_and_new_target_are_separate](../tests/test_branch_platform.py)、[even_reidentified_damage_fails_cold_review](../tests/test_branch_platform.py) | [audit](../formal/ORProof/Audit.lean) | [Mathlib 极值复核](../formal/bridge/VectorOrder.lean)限整数向量实例，通用依赖管理和翻译正确性待核验 |
| R23 | 变换与恢复 | 案例核验 | [lift.py](../core/transforms/lift.py) | [lean_rejects_changed_decision_price_data_and_bound](../tests/test_p7_shipping.py)、[lean_rejects_swapped_branch_or_false_aggregate](../tests/test_p7_branch_cover.py)、[lean_rejects_false_fee_rate_decision_or_bound](../tests/test_p7_opening.py)、[coverage_missing_child_or_falsified_price](../tests/test_p7_facility.py)、[remove_nonzero_upper_price_and_recheck](../tests/test_p7_rounding.py)、[threshold_or_observed_answer_cannot_be_substituted](../tests/test_p7_rounding.py)、[affine_loss_keeps_both_offsets](../tests/test_transform.py)、[only_one_way_no_equivalence_or_invented_point](../tests/test_transform.py) | [recoveryTrans](../formal/ORProof/Transform.lean) | 仅在已检查的映射和损失条件内有效 |
| R24 | 联合搜索 | 案例核验 | [research.py](../core/synthesis/research.py)、[cover_research.py](../library/cover_research.py)、[relaxation.py](../formal/relaxation.py)、[formal/gap.py](../formal/gap.py) | [two_original_proofs](../tests/test_research.py)、[withdrawal_rechecks_original](../tests/test_research.py)、[lean_rejects_stronger_ratio](../tests/test_research.py)、[frozen_weighted_program_and_conditional_rounding](../tests/test_p7_weighted.py)、[fractional_feasibility_alone_and_broken_prices](../tests/test_p7_weighted.py)、[program_composition_and_triangle_exit](../tests/test_p7_rounding.py)、[without_optimality_only_fractional_bound_survives](../tests/test_p7_rounding.py)、[fallback_has_its_own_original_certificate](../tests/test_p7_rounding.py)、[three_independent_improvements](../tests/test_gap.py) | [weakDual](../formal/ORProof/Dual.lean)、[close](../formal/ORProof/Gap.lean) | [原始对偶程序](../examples/p7/weighted/dual.orp)的族定理已核验。[恢复证明](../library/p7/Recover.lean)连接坐标程序与原保证，需原始对偶等值证书。求解器总性和运行时对应仍开放 |
| R25 | 能力声明 | 部分 | [spec.py](../core/analysis/spec.py) | [invalid_reference_and_empty](../tests/test_analysis.py)、[existence_is_not_a_solver](../tests/test_structures.py) | - | 未取得最优值和 Pareto 声明仍缺完整验收 |
| R26 | 业务条款追踪 | 部分 | [formulations.py](../core/formulations.py)、[intent.py](../core/intent.py)、[intent_review.py](../frontends/intent_review.py) | [registration](../tests/test_production.py)、[no_deadline_is_one_way](../tests/test_production.py)、[omissions](../tests/test_semantics.py)、[deadline_is_missing_and_violated](../tests/test_intent.py)、[unconfirmed_rule_cannot_be_cleared_by_simulation](../tests/test_intent.py) | - | 已用合成记录核对条款和解释，未验证真实审批身份与权限 |
| R27 | 数据口径 | 部分 | [data.py](../library/allocation/data.py)、[measurements.py](../core/measurements.py)、[capacity.py](../frontends/capacity.py) | [shape_units_lock_and_permission](../tests/test_production.py)、[rate_pin_and_replay_bind_original_bytes](../tests/test_rates.py)、[late_and_expired_rates_never_enter_solver](../tests/test_rates.py)、[cross_products_agree_with_signed_and_integral_conversion](../tests/test_rates.py)、[integer_clock_oracle_across_offsets_and_endpoints](../tests/test_measurements.py)、[unusable_records_prevent_any_optimization](../tests/test_measurements.py)、[independent_pin_and_blocked_history](../tests/test_measurements.py) | - | 合成数据已核对零、未知、过期、预测和精确换算，实际速率及授权待核 |
| R28 | 多种建模形式 | 案例核验 | [model.py](../library/allocation/model.py)、[rewrite.py](../library/allocation/rewrite.py)、[fixed.py](../core/transforms/fixed.py)、[symbolic.py](../core/transforms/symbolic.py)、[symbolic_map.py](../formal/symbolic_map.py) | [forgery_bypassing_python](../tests/test_symbolic_map.py)、[relaxation_never_implies_recovery](../tests/test_symbolic_map.py)、[bound_without_point](../tests/test_symbolic_map.py)、[opening_recovery_all_modes_and_cut](../tests/test_p7_opening.py)、[all_box_decisions_against_small_exhaustive_oracle](../tests/test_p7_facility.py)、[no_deadline_is_one_way](../tests/test_production.py)、[independent_encoding_all_feasible](../tests/test_production.py)、[restriction_cannot_supply_lower_or_infeasible](../tests/test_reformulation.py)、[both_branches_required_and_integral](../tests/test_reformulation.py)、[generate_exact_and_relaxed](../tests/test_fixed_map.py) | [projection](../formal/ORProof/FixedMap.lean)、[forward](../formal/ORProof/SymbolicMap.lean)、[backward](../formal/ORProof/SymbolicMap.lean) | 已核验分配的三种路线和[多仓固定费用](legacy/p7-public/facility.md)，多个相互关联的开班决策未覆盖 |
| R29 | 结构识别与重构 | 案例核验 | [structure.py](../library/allocation/structure.py)、[discovery.py](../library/allocation/discovery.py)、[allocation.py](../formal/allocation.py)、[fixed_map.py](../formal/fixed_map.py)、[core/synthesis/reformulation.py](../core/synthesis/reformulation.py) | [all_box_decisions_against_small_exhaustive_oracle](../tests/test_p7_facility.py)、[kernel_rejects_price_capacity_balance_scale_and_cut_mutations](../tests/test_p7_flow_proof.py)、[normalized_rows_and_untreated_coupling](../tests/test_reformulation.py)、[opening_invalidates_old_cost_proof](../tests/test_reformulation.py)、[opening_can_change_optimal_assignment](../tests/test_reformulation.py)、[lean_rejects_false_tie_break](../tests/test_reformulation.py)、[budget_and_profile_are_separate](../tests/test_reformulation.py)、[kernel_rejects_wrong_scope_without_python_prechecks](../tests/test_fixed_map.py)、[original_price_and_active_set](../tests/test_gap_reformulation.py)、[integer_rounding_mixed_signs_and_recovery](../tests/test_gap_reformulation.py)、[forged_recovery_and_fee_fail_inside_lean](../tests/test_gap_reformulation.py) | [recovery](../formal/ORProof/FixedMap.lean)、[recovered](../formal/ORProof/Reformulation.lean) | 下界子问题可自动收紧整数区间并换坐标。选址网络仍按已知结构构造 |
| R30 | 领域知识检索 | 案例核验 | [knowledge.py](../core/knowledge.py)、[method_runs.py](../core/method_runs.py) | [cross_domain_kernel_check](../tests/test_knowledge.py)、[stronger_claim_cannot_reuse_lemma](../tests/test_knowledge.py)、[two_directions_and_distinct_local_goals](../tests/test_branch_methods.py) | - | 检索结果必须按任务重验前提 |
| R31 | 引理生命周期 | 部分 | [instances.py](../library/instances.py)、[derivation.py](../core/derivation.py)、[discovery.py](../library/allocation/discovery.py)、[method_runs.py](../core/method_runs.py)、[construction.py](../orproof/construction.py) | [user_theorem_substitution_changed_rule_and_removal](../tests/test_instances.py)、[withdrawal_and_cycle](../tests/test_knowledge.py)、[relaxation_rechecks_original_lower](../tests/test_reformulation.py)、[reuse_network_requires_new_transfer](../tests/test_reformulation.py)、[exact_impact_without_destroying_alternatives](../tests/test_branch_methods.py)、[active_cached_and_cold_paths](../tests/test_lemma_withdrawal.py)、[refutation_survives_unrelated_lemma_withdrawal](../tests/test_lemma_withdrawal.py)、[import_edit_rejects_receipt_and_blocks_program](../tests/test_p7_construction.py)、[object_argument_in_program_contract](../tests/test_p7_object_state.py) | - | 重构提议限已有规则及可调整的禁用资源，尚未支持任意新形式的自动学习 |

### 2.4 后端、资源与业务决策

Table 2-4-1. 后端、资源与业务决策的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R32 | 成本与复杂度 | 部分 | [cost.py](../core/program/cost.py) | [binary_and_unary_are_different_from_capacity](../tests/test_cost.py)、[phase_relabel_cannot_avoid_budget](../tests/test_cost.py) | - | 实际执行成本与一般位复杂度上界仍开放 |
| R33 | 数值与容差 | 案例核验 | [numeric.py](../core/backends/numeric.py)、[fixed_map.py](../formal/fixed_map.py) | [rounding_can_break_an_exactly_satisfied_row](../tests/test_backend.py)、[interval_must_fit_one_integer_in_original_units](../tests/test_backend.py)、[numeric_recovery](../tests/test_fixed_map.py) | - | 覆盖浮点候选重算和既有外部后端 |
| R34 | 多后端协同 | 案例核验 | [exchange.py](../core/backends/exchange.py)、[exchange.py](../frontends/exchange.py)、[portfolio.py](../core/backends/portfolio.py)、[isolated.py](../core/backends/isolated.py)、[portfolio.py](../library/allocation/portfolio.py) | [original_witness_and_independent_cover](../tests/test_box_exchange.py)、[shared_reserve_and_post_verification_timeout](../tests/test_box_exchange.py)、[whole_tree_replay_blocks_local_bound_and_missing_cost](../tests/test_p7_merge.py)、[two_sources_rational_scale_and_all_attempts_charged](../tests/test_p7_merge.py)、[distinct_sources_can_stop_before_network](../tests/test_portfolio.py)、[reference_changes_stop_and_replay](../tests/test_portfolio.py)、[reserve_and_slow_verification](../tests/test_portfolio.py)、[cancelled_foreign_and_rejected_messages](../tests/test_portfolio.py)、[worker_memory_preflight_before_dense_expansion](../tests/test_portfolio.py) | - | 双向有限盒串行协同和[选址有理数证据合并](legacy/p7-public/facility.md#10-事后合并两份完整报告)，尚未验证多进程并行正确性 |
| R35 | 冲突与授权修复 | 部分 | [model.py](../library/allocation/model.py)、[library/allocation/dispatch.py](../library/allocation/dispatch.py)、[flow_priority.py](../library/flow_priority.py)、[conflict.py](../core/conflict.py)、[capacity_repair.py](../frontends/capacity_repair.py)、[output_claims.py](../formal/output_claims.py) | [equal_cost_cannot_replace_the_proved_flow](../tests/test_output_claims.py)、[cut_with_the_same_deficit_cannot_replace_the_network](../tests/test_output_claims.py)、[all_cases](../tests/test_production.py)、[shape_units_lock_and_permission](../tests/test_production.py)、[repair_isolation_and_two_authorities](../tests/test_dispatch.py)、[all_offers_against_raw_order_enumeration](../tests/test_capacity_repair.py)、[kernel_rejects_wrong_cut_and_nonminimal_flow](../tests/test_capacity_repair.py)、[proper_subsets_and_smaller_conflict_elsewhere](../tests/test_conflict.py)、[lean_rejects_forged_subsystem_bypassing_host](../tests/test_conflict.py) | [downward](../formal/ORProof/Conflict.lean)、[shortage](../formal/ORProof/Repair.lean)、[minimumRepair](../formal/ORProof/Repair.lean) | 已核验合成网络的最低采购额和固定决策的不可约冲突。一般冲突分类、业务翻译与真实授权待核验 |
| R36 | 事件与快照 | 案例核验 | [transition.py](../core/transition.py)、[formal/transition.py](../formal/transition.py)、[data.py](../library/allocation/data.py)、[library/allocation/dispatch.py](../library/allocation/dispatch.py)、[library/allocation/model.py](../library/allocation/model.py) | [snapshot_scope_and_repricing](../tests/test_production.py)、[commitments_and_retained_bound](../tests/test_dispatch.py)、[late_execution_above_reference](../tests/test_dispatch.py)、[future_cases_hidden_and_prefix_independent](../tests/test_dispatch.py)、[distinct_tied_decision_and_reversed_direction](../tests/test_transition.py)、[host_recomputes_status_witness_and_gap](../tests/test_transition.py)、[host_rejects_prior_claim_about_old_instead_of_current](../tests/test_transition.py)、[maximization_and_same_rule_different_rhs](../tests/test_transition.py)、[lean_rejects_false_inclusion_bound_direction_and_same_cost_rebinding](../tests/test_transition.py) | [retain](../formal/ORProof/Dispatch.lean)、[passBound](../formal/ORProof/Transition.lean)、[tied](../formal/ORProof/Transition.lean)、[displaced](../formal/ORProof/Transition.lean)、[invalid](../formal/ORProof/Transition.lean) | 合成产能事件与固定决策双向快照对照，未验证真实事件流 |
| R37 | 发布与回退 | 案例核验 | [core/decision.py](../core/decision.py)、[library/allocation/dispatch.py](../library/allocation/dispatch.py)、[frontends/dispatch.py](../frontends/dispatch.py) | [deadline_expiry_and_safe_fallback](../tests/test_dispatch.py)、[timeout_must_not_continue_another_repair](../tests/test_dispatch.py)、[role_binding_retries_and_conflicting_id](../tests/test_dispatch.py)、[lean_rejects_false_adoption_and_continuation](../tests/test_dispatch.py) | [admitted](../formal/ORProof/Dispatch.lean)、[sound](../formal/ORProof/Dispatch.lean) | 合成采用和执行确认。未接入真实授权、现场时钟和业务发布 |

### 2.5 分析模型、研究方法与对应关系

Table 2-5-1. 分析模型、研究方法与对应关系的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R38 | 独立性能分析 | 部分 | [spec.py](../core/analysis/spec.py)、[schedule_model.py](../library/schedule_model.py)、[schedule_research.py](../frontends/schedule_research.py) | [independent_identities](../tests/test_analysis.py)、[changed_source_threshold_basis_and_rule](../tests/test_analysis_bounds.py)、[failed_projection_keeps_the_actual_program_open](../tests/test_agent_research.py)、[model_and_floor_cannot_cross_revisions](../tests/test_agent_research.py) | [transfer](../formal/ORProof/Analysis.lean) | 一般程序的抽象提取待扩展 |
| R39 | 覆盖与细化 | 案例核验 | [performance.py](../library/performance.py)、[concretize.py](../library/concretize.py)、[research_worker.py](../frontends/research_worker.py) | [valid_refinement_requires_parent_and_has_new_identity](../tests/test_analysis_bounds.py)、[kernel_refuses_missing_case_and_wrong_dominance](../tests/test_performance.py)、[child_requires_a_checked_consequence_and_fresh_bounds](../tests/test_agent_research.py) | [domination](../formal/ORProof/Performance.lean) | 领域分支和覆盖引理仍由库提供 |
| R40 | 紧性与类下界 | 案例核验 | [performance.py](../library/performance.py)、[investigation.py](../library/investigation.py)、[schedule_research.py](../frontends/schedule_research.py) | [kernel_checks_upper_lower_and_attainment](../tests/test_performance.py)、[original_locations_and_lean_recheck](../tests/test_schedule_rewrites.py)、[zero_cost_does_not_count_as_attainment](../tests/test_performance.py)、[composed_tightness_uses_projected_rows](../tests/test_investigation.py)、[template_cannot_claim_class](../tests/test_investigation.py)、[scope_before_simulation](../tests/test_investigation.py)、[lower_is_independent_of_the_training_trace](../tests/test_agent_research.py)、[wrong_metric_class_and_unverified_bounds](../tests/test_agent_research.py)、[strictly_weaker_class_lower_leaves_a_gap](../tests/test_agent_research.py)、[json_only_analysis_and_tightness_after_restart](../tests/test_agent_research.py) | [coverage](../formal/ORProof/Performance.lean) | 仅证明双机离线任务相对指定下界的紧性 |
| R41 | 分析证书回传 | 案例核验 | [linear.py](../core/analysis/linear.py)、[linear.py](../formal/linear.py)、[research.py](../core/research.py) | [reject_untrusted_rows_broken_weights_or_missing_path](../tests/test_analysis_bounds.py)、[invalid_elimination_origin_scope_or_conclusion](../tests/test_parameter_projection.py)、[model_and_floor_cannot_cross_revisions](../tests/test_agent_research.py)、[child_requires_a_checked_consequence_and_fresh_bounds](../tests/test_agent_research.py) | - | 证书限定在声明的模型及原始行 |
| R42 | 观察权限与计费 | 部分 | [stream.py](../core/program/stream.py)、[oracles.py](../core/program/oracles.py) | [leaks_through_preprocessing_calls_or_fallback](../tests/test_stream.py)、[private_payload_and_no_free_precomputation](../tests/test_stream.py) | [nonanticipative](../formal/ORProof/Recourse.lean) | 分阶段选择器已覆盖任意历史，一般流式程序和预处理调用仍需证明 |
| R43 | 研究方法复用 | 案例核验 | [capacity.py](../library/capacity.py)、[knowledge.py](../core/knowledge.py)、[methods.py](../core/synthesis/methods.py)、[core/synthesis/gap.py](../core/synthesis/gap.py)、[core/synthesis/ablation.py](../core/synthesis/ablation.py)、[branch_methods.py](../core/synthesis/branch_methods.py) | [method_has_no_proof_authority](../tests/test_knowledge.py)、[cross_domain_kernel_check](../tests/test_knowledge.py)、[method_rebinds_to_allocation](../tests/test_investigation.py)、[method_blockers_and_authority](../tests/test_investigation.py)、[external_instances_and_transfer_controls](../tests/test_p7_jobs.py)、[same_protocol_for_weighted_cover](../tests/test_gap.py)、[no_lookup_skips_catalog_and_scan](../tests/test_gap_ablation.py)、[missing_inputs_and_no_permission](../tests/test_branch_methods.py)、[live_gate_and_archived_study](../tests/test_branch_methods.py) | [integer_exclusion](../formal/ORProof/FaceLink.lean) | 冻结后复用同一行组合方法，检查三角形对偶与[机器窗口](../library/p7/Window.lean)下界。取等方法在两个整数模型上产生不同子目标 |
| R44 | 发现来源与归因 | 部分 | [rounds.py](../core/synthesis/rounds.py)、[paired.py](../core/synthesis/paired.py)、[metered.py](../core/synthesis/metered.py)、[timed.py](../core/synthesis/timed.py)、[contacts.py](../core/synthesis/contacts.py)、[queue.py](../core/synthesis/queue.py)、[investigation.py](../library/investigation.py)、[frontends/gap_ablation.py](../frontends/gap_ablation.py)、[formal/gap_trial.py](../formal/gap_trial.py)、[branch_methods.py](../frontends/branch_methods.py) | [every_possible_cut_charges_exact_prefix_including_last_replay](../tests/test_timed.py)、[wrong_pin_before_call_and_reidentified_early_timeout](../tests/test_timed.py)、[training_permutations_block_first_and_future_panels](../tests/test_contacts.py)、[public_id_only_history_requires_backfill_and_protects_reserved_inputs](../tests/test_contacts.py)、[public_and_permuted_contacts_block_renamed_trials](../tests/test_contacts.py)、[failure_preserves_all_reservations_and_prevents_readmission](../tests/test_contacts.py)、[competing_registration_and_damaged_history](../tests/test_contacts.py)、[concurrent_readers_reserve_before_loading](../tests/test_single_open.py)、[exact_calls_across_every_prefix_and_replay_cut](../tests/test_metered.py)、[no_transfer_or_score_on_exhaustion_and_rehashed_ledger](../tests/test_metered.py)、[compare_all_machine_assignments_without_interpreter](../tests/test_paired.py)、[middle_interruption_persists_prefix_but_no_score](../tests/test_paired.py)、[explicit_parameter_edit_and_derived_target_share_one_revision](../tests/test_synthesis.py)、[existing_threshold_credits_proof_only](../tests/test_investigation.py)、[ablation_keeps_failed_attempts_and_projection_fallback](../tests/test_investigation.py)、[damage_input_machine_mapping_and_schedules](../tests/test_p7_jobs.py)、[window_requires_distinct_indices_and_real_predecessors](../tests/test_p7_jobs.py)、[recompute_all_priorities_before_retest](../tests/test_p7_dispatch_repair.py)、[no_holdout_search_on_replay_or_missing_attempts](../tests/test_p7_facility_holdout.py)、[no_omissions_rule_exchange_or_forged_winner](../tests/test_p7_facility_pair.py)、[grid_requires_losing_and_tied_candidates](../tests/test_p7_jsp_replay.py)、[access_order_is_not_attestation](../tests/test_p7_jsp_replay.py)、[archived_round_preserves_timeouts_and_pairing](../tests/test_p7_jsp_archive.py)、[training_split_guard_and_renamed_inputs](../tests/test_p7_public_holdout.py)、[pairing_excludes_unproved_and_tracks_loss](../tests/test_gap_ablation.py)、[timeout_denominator_and_replay](../tests/test_gap_ablation.py)、[off_bypasses_generation_and_transfer](../tests/test_gap_reformulation.py)、[same_programs_and_guarantee_across_modes](../tests/test_gap_reformulation.py)、[no_fraction_and_unverified_attempts_stay_visible](../tests/test_branch_methods.py) | - | [两批公开样本](legacy/p7-public/benchmarks.md)保留失败、选型消融与逐题退化。独立盲测与资源控制仍待验收 |
| R45 | 从意图到实现 | 部分 | [delivery_link.py](../core/delivery_link.py)、[delivery_review.py](../frontends/delivery_review.py)、[refinement.py](../formal/refinement.py)、[model.py](../core/transforms/model.py)、[formal/dispatch.py](../formal/dispatch.py)、[core/mps.py](../core/mps.py)、[formal/mps.py](../formal/mps.py)、[frontends/face_link.py](../frontends/face_link.py) | [schedule_cannot_change_the_origin_of_the_return](../tests/test_output_claims.py)、[equal_cost_cannot_replace_decision](../tests/test_delivery_link.py)、[empty_exit_requires_infeasibility_proof](../tests/test_delivery_link.py)、[same_cost_changed_actions_and_decision](../tests/test_run_correspondence.py)、[lean_rejects_altered_projection](../tests/test_mps.py)、[signed_offset_and_equality](../tests/test_mps.py)、[same_cost_different_decision](../tests/test_production.py)、[reject_invalid_maps_bounds_and_relations](../tests/test_transform.py)、[independent_kernel](../tests/test_semantics.py)、[checked_trace](../tests/test_dispatch.py)、[reject_forged_receipt](../tests/test_dispatch.py)、[archived_root_and_tampered_receipt](../tests/test_face_link.py)、[miplib_root_and_repaired_child](../tests/test_face_link.py) | [sound](../formal/ORProof/Dispatch.lean)、[checked](../formal/ORProof/Mps.lean)、[from_task](../formal/ORProof/FaceLink.lean)、[gap_iff](../formal/ORProof/FaceLink.lean) | 已对照合成条款、快照和共同排程。真实授权与一般实现对应待验 |

## 3. 质量需求

### 3.1 质量目标

Table 3-1-1. 质量目标的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| Q01 | 可信清单 | 部分 | [receipts.py](../formal/receipts.py)、[feedback.py](../core/feedback.py) | [all_generated_statements_have_an_independent_demand](../tests/test_expected.py)、[repair_requires_a_complete_audit_for_both_certificates](../tests/test_backend_gate.py)、[timeout_and_forged_receipt](../tests/test_refinement.py)、[replay_saved_report_does_not_trust_receipt](../tests/test_analysis.py)、[json_only_repair_split_run](../tests/test_repair.py) | [audit](../formal/ORProof/Audit.lean) | 已登记修复检查的信任依赖，所有入口统一审计仍待验收 |
| Q02 | 结果复现 | 部分 | [implementation.py](../core/program/implementation.py)、[queue.py](../core/synthesis/queue.py)、[verified_journal.py](../core/verified_journal.py) | [full_cold_replay_without_opening_import_paths](../tests/test_delivery_archive.py)、[reidentified_proof_is_reconstructed](../tests/test_delivery_archive.py)、[prefix_resume_and_replay](../tests/test_synthesis.py)、[replay_counterexample_and_tampering](../tests/test_program.py)、[pinned_observation_preserves_original_identity](../tests/test_run_correspondence.py)、[real_receipts_from_distinct_revisions](../tests/test_p7_jsp_replay.py)、[tampered_results_commands_and_tail](../tests/test_gap_session.py)、[ordered_wire_preserves_unit_theorem_and_real_edits_change_it](../tests/test_dimensions.py)、[both_chains_recompile_without_source_tree_or_path_fallback](../tests/test_revision_archive.py) | - | 已核对本地整数向量任务和公开调度的跨环境观测，原环境重放与其他任务类型归档待补 |
| Q03 | 资源上限 | 部分 | [exchange.py](../core/backends/exchange.py)、[frontends/exchange.py](../frontends/exchange.py)、[metered.py](../core/synthesis/metered.py)、[runtime.py](../core/program/runtime.py)、[queue.py](../core/synthesis/queue.py)、[agent.py](../core/agent.py)、[research.py](../core/research.py)、[gap_session.py](../frontends/gap_session.py) | [one_byte_short_preserves_only_prior_verified_facts](../tests/test_exchange_limits.py)、[wire_limits_redaction_and_exclusive_write](../tests/test_exchange_limits.py)、[exact_calls_across_every_prefix_and_replay_cut](../tests/test_metered.py)、[resource_gaps_are_not_refutations](../tests/test_synthesis.py)、[preflight_precedes_column_and_matrix_expansion](../tests/test_backend.py)、[total_check_budget_survives_restart](../tests/test_repair.py)、[ticket_cannot_change_scope_or_limits_or_be_reused](../tests/test_repair.py)、[search_permissions_and_worker_interruptions](../tests/test_agent_research.py)、[restart_recomputes_pending_and_rejects_ticket_changes](../tests/test_agent_research.py)、[kernel_timeout_preserves_cost_and_retries_only_proof](../tests/test_gap_session.py)、[abandoned_attempt_is_not_a_proof_or_a_refund](../tests/test_branch_trial.py) | - | 已限制回归、重放和恢复次数，统一解析、内存和后端资源上限待补 |
| Q04 | 增量成本比较 | 案例核验 | [derivation.py](../core/derivation.py)、[recheck.py](../core/recheck.py)、[progress.py](../core/synthesis/progress.py)、[formal/gap_trial.py](../formal/gap_trial.py)、[frontends/gap_ablation.py](../frontends/gap_ablation.py)、[cost.py](../orproof/cost.py)、[cut_modules.py](../orproof/cut_modules.py)、[math_modules.py](../orproof/math_modules.py)、[revisions.py](../orproof/revisions.py) | [process_exit_after_flush_keeps_initial_revision](../tests/test_cost_prefix.py)、[torn_or_reordered_frames_never_skip_a_gap](../tests/test_cost_prefix.py)、[both_counterexamples_remain_in_denominator](../tests/test_revision_source.py)、[withdrawal_reselects_independent_path_and_matches_cold_replay](../tests/test_instances.py)、[score_rebind_and_cold_agree](../tests/test_recheck.py)、[cold_audit_blocks_divergent_results](../tests/test_recheck.py)、[actual_reuse_and_changed_premise](../tests/test_gap_session.py)、[fresh_bounds_charge_the_same_budget](../tests/test_gap_ablation.py)、[route_local_lean_declarations](../tests/test_gap_ablation.py)、[timeout_keeps_unpaired_denominator](../tests/test_gap_reformulation.py)、[coincident_peak_and_gap](../tests/test_cost_scans.py)、[reidentified_summary_rejected_before_any_new_execution](../tests/test_cost_scans.py)、[simultaneous_rss_and_missing_samples](../tests/test_task_cost.py)、[same_verdict_still_requires_the_same_proof_and_execution](../tests/test_task_cost.py)、[missing_calls_and_reused_cold_goal_rejected](../tests/test_task_cost.py)、[real_revision_without_memory_cannot_complete_measurement](../tests/test_task_cost.py)、[duplicate_or_omitted_assignment_and_unexpected_route](../tests/test_cost_review.py)、[equal_but_forged_proofs_counts_and_missing_revisions](../tests/test_cost_review.py)、[solver_timeout](../tests/test_p7_u1012.py)、[trace_repair_and_invalidation](../tests/test_p7_cut_feedback.py)、[disagreeing_audits](../tests/test_p7_cut_feedback.py)、[premise_and_paths](../tests/test_p7_math_modules.py)、[unrelated_and_equal_expansion](../tests/test_p7_math_modules.py)、[same_revision_cost_and_branch](../tests/test_p7_isolation.py)、[closure_and_missing_hints](../tests/test_p7_isolation.py)、[consecutive_open_revisions](../tests/test_p7_revisions.py)、[program_sections_and_math](../tests/test_p7_revisions.py)、[scope_keys_and_replay](../tests/test_p7_revisions.py) | - | [合计驻留内存采样](../checks/task_cost.py)限直接整数向量对照，外部求解调用与峰值精度待核验 |
| Q05 | 扩展审计 | 案例核验 | [receipts.py](../formal/receipts.py)、[implementation.py](../core/program/implementation.py) | [missing_goal_cycles_false_verdict_and_scope](../tests/test_loop_kernel.py)、[changed_removed_and_untracked_files](../tests/test_preflight.py)、[independent_pin_detects_rebaselining](../tests/test_preflight.py)、[changed_or_missing_criterion_is_rejected](../tests/test_preflight.py)、[every_dependency_checked_before_decoding](../tests/test_extension.py) | - | 已核对三轮[源文件清单](../checks/freeze.py)与[工作包记录](../checks/packages.py)。新增证明的适用范围和新增测试的独立性仍需单独审查 |
| Q06 | 跨后端基准 | 案例核验 | [study.py](../library/allocation/study.py)、[trial.py](../library/allocation/trial.py)、[replication.py](../library/allocation/replication.py)、[registration.py](../library/allocation/registration.py)、[scale_review.py](../frontends/scale_review.py) | [environment_or_treatment_changes_block_first_worker](../tests/test_registered_scale.py)、[historical_pairs_and_worst_degradation](../tests/test_registered_scale.py)、[preexisting_trials_cannot_be_registered_retroactively](../tests/test_registered_scale.py)、[recheck_every_registered_slot_without_search](../tests/test_replication.py)、[repeat_substitution_and_missing_trials](../tests/test_replication.py)、[rechecking_does_not_build_a_second_network](../tests/test_replication.py)、[study_retains_failures_and_replays_all_modes](../tests/test_portfolio.py)、[real_worker_interruptions](../tests/test_portfolio.py)、[generator_size_density_and_seed](../tests/test_portfolio.py) | - | 三档各三个种子、三次重复、六种配置，仍需独立环境复现 |
| Q07 | 事件重放 | 案例核验 | [fixed_events.py](../core/fixed_events.py)、[frontends/fixed_events.py](../frontends/fixed_events.py)、[core/decision.py](../core/decision.py)、[core/verified_journal.py](../core/verified_journal.py)、[frontends/dispatch.py](../frontends/dispatch.py) | [kernel_rebuild_and_manual_stop](../tests/test_fixed_events.py)、[failed_proof_cannot_advance_the_checkpoint](../tests/test_fixed_events.py)、[duplicate_confirmation_and_effective_order](../tests/test_dispatch.py)、[restart_replays_only_the_trusted_prefix](../tests/test_dispatch.py)、[atomic_compare_and_commit](../tests/test_dispatch.py)、[repair_isolation_and_two_authorities](../tests/test_dispatch.py) | [sound](../formal/ORProof/Dispatch.lean) | 合成分配与固定决策日志均支持外部检查点。真实历史回放仍需授权 |

## 4. 重放和维护

2026-12-20 的[文档分目录与验收迁移](legacy/README.md#10-文档路径与验收基线迁移)保留 52 条需求和 38 个工作包。六条理论引用改为新路径。该变更不提升任何需求的验收等级。新旧基线及[兼容性负例](../tests/test_p7_relocation.py)分别核对。交付后优先更新已有规范、指南、案例与本台账，参见[维护清单](implementation-plan.md#51-交付时如何维护文档)。

[首版选址与参数化舍入的完整回归](legacy/README.md#5-参数化舍入与首版容量选址的回归)通过 485 项。更早的调度回归按快照保留在[阶段档案](legacy/README.md)。

[开仓引理与分支对照的完整回归](legacy/README.md#6-开仓引理与分支规则对照的回归)通过 496 项，包含 53 项针对性测试，不含后续的原模型证明、证据合并器和固定预算选型。同一源码的[归档重放](legacy/p7-public/facility.md#73-再现实验)另行复核了 20 棵树。分版本记录，测试数不累加。

Git 树 `c73594aca1681cd7bfe37830ceb17a1afa0ad910` 的 31 项选址测试通过，已覆盖原模型证明、证据交换、选型和评价。其[归档核验](legacy/p7-public/facility-selection.md#4-如何重放)重新核对两档预算的完整报告。另在独立副本中复算 `cap41` 的 40 个叶子和两个原问题结论，[证明目标与回执](legacy/p7-public/facility.md#93-具体结论和信任范围)一致。

[追踪检查器](../checks/trace.py)核对三份源文档中需求的唯一性、范围和条款摘要，检查表内文件、可发现的测试方法与 Lean 声明。`--json` 返回每项设计位置、工作包、测试标识和限制。只读检查不调用 Lean，也不会把条目标成已验收。

只有 R01 至 R37 的历史检出可以运行原有基线的回归，报告会单列 R38 至 R45 的缺失。`--require-current` 要求全部 52 条 R、Q 源文档映射齐全。部分缺失、重复编号、改写验收条件或挪动责任映射都会触发错误。变更已评审的条款时，先核对三份文档和对应测试，再用 `python -B -m checks.trace --print-lock` 查看新的摘要，逐项复核后更新[基线记录](../checks/requirements.lock.json)。

[完整回归](../checks/regression.py)使用当前检出目录。需安装 [Z3 固定版本](../requirements-backend.txt)和 [Lean 固定工具链](../formal/lean-toolchain)。报告包含实际运行的测试、工具版本、源文件摘要、归档报告差异与失败原因。重放不接受跳过测试或空测试集。成功仅表示该次检查通过。正式发布还要核对上表的剩余验收和适用域。

在 Windows 上先按[有界整数输入](guides/commands.md#250-核对有界整数-mps-输入)准备 `ORPROOF_P0033`。使用干净的检出目录，报告保存在源目录外。

```powershell
.\.venv\Scripts\python.exe -B -m checks.regression --require-current --by-module --output "$env:TEMP\orproof-regression.json"
```

`--by-module` 先独立发现全部主测试，再按模块启动进程。每个模块限时 1800 秒，启动前原子保存已完成的记录和当前模块。回执中的 `running` 表示未结束，`failed` 表示核验失败。缺失、额外、重复、失败和跳过均阻止通过。中间报告只供定位，不用于续跑或签发。省略该参数仍用单进程执行主测试，整个主测试集共用 1800 秒。

[自动回归配置](../.github/workflows/regression.yml)在 Windows 上检查推送和合并请求。任务总时限为 180 分钟。下载登记的 MIPLIB 输入后核对压缩包摘要，再按模块运行。手动启动时默认要求完整的 52 条映射。F0 归档包含 Windows 工具链标识，跨平台差异会逐项报告。原始回执和当前回执见[版本迁移记录](legacy/README.md#37-f0-回执与分模块回归)。

[原整数模型版本的回归](legacy/README.md#7-原整数模型和证据合并的回归)通过 512 项。该数字只对应归档版本，不覆盖随后新增的跨网络实验及本轮设计调整。

## 5. 安全需求台账

**候选 `bcee359` 的复核记录。** 17 项首验要求均已在 M1 范围内通过专项复核。主入口复查十五条填表记录和 S11、S15 两项工作区观察。M1 已使用实例证明、模型变换和执行轨迹，另按 M2 的 S03、S09、S10 条件提前核对，三项通过。主入口合计确认 20 项。其余 15 项仍须逐项核对。各项检查范围见[专项复核命令](guides/commands.md#2646-复核规则信息时点与数据安全)。

| 要求 | 新版实测结果 | 证据 |
| --- | --- | --- |
| **S01** | 独立枚举 121 个生产方案。Lean 核对原文、最优命题与请求。同步更换货币单位但保留相同数值时，原文检查拒绝 | [命题绑定](../checks/acceptance/evidence/bcee359/S01.json) |
| **S02** | 批准公理得到正确识别。直接及间接引入未批准公理、占位证明、审计记录缺失和重复均被拒绝 | [公理审查](../checks/acceptance/evidence/bcee359/S02.json) |
| **S04** | 撤回共享规则后两条派生证明失效，独立备选证明保留。恢复时重验两条证明，节点与目标和冷核验一致 | [失效传播](../checks/acceptance/evidence/bcee359/S04.json) |
| **S05** | 错误界未获证明。超时、传输失败、伪造成功、声明不符和损坏缓存均不能授权复用 | [失败处理](../checks/acceptance/evidence/bcee359/S05.json) |
| **S06** | 逐处删除十六处硬规则，源模型与翻译结果一致且同步更新源摘要时，独立清单仍能识别遗漏 | [规则核对](../checks/acceptance/evidence/bcee359/S06.json) |
| **S07** | 分数相加精确得到 3/10。九个反例覆盖域、方向、精度、量纲和旧回执 | [类型与数值](../checks/acceptance/evidence/bcee359/S07.json) |
| **S08** | 核对两组情景、两种可见历史及三个决策时点。A、B 需要第二轮信号才能区分，B、C 在时点零已有共同方案 | [信息时点](../checks/acceptance/evidence/bcee359/S08.json) |
| **S11、S15** | 两条登记测试通过。越权修改被拒，并发仅提交一次，撤销和重启未返还额度 | [工作区](../checks/acceptance/evidence/bcee359/workspace.json) |
| **S12** | 库存程序提交与合成都服从两次读取预算。十五个越权、预算或约束反例均被拒绝 | [目标冻结](../checks/acceptance/evidence/bcee359/S12.json) |
| **S13、S16** | 九条登记测试及四组独立观察通过。超限请求被拒，后续合法请求可提交 | [输入检查](../checks/acceptance/evidence/bcee359/inputs.json) |
| **S18** | Linux 受限解释器能读授权文件，越界访问、进程创建和网络套接字均被拒绝。超时后回收进程 | [执行隔离](../checks/acceptance/evidence/bcee359/S18.json) |
| **S21** | 两份实例快照均含六类输入。来源、用途、字段、有效期及撤权等三十个反例均被拒绝 | [数据准入](../checks/acceptance/evidence/bcee359/S21.json) |
| **S24** | 八条登记测试、两组各六条命令诊断、工作区四个输出通道均符合预期。授权操作可重放 | [输出脱敏](../checks/acceptance/evidence/bcee359/S24.json) |
| **S34** | 加权覆盖的固定方案仍未获证明。允许搜索后上界从 12 降为 5，与下界相等。两个干净副本的重放一致，四类归档替换均被拒绝 | [归档复现](../checks/acceptance/evidence/bcee359/S34.json) |
| **S35** | 八条登记测试通过。错误基线试验保留失败，独立重建九条事件，拒绝十一组反例 | [审计试验](../checks/acceptance/evidence/bcee359/audit.json) |

**提前检查的三项。** [补充记录](../checks/acceptance/evidence/bcee359/transfer.json)另含三条测试，不改变 141 项冻结清单。复现方式见[提前核验命令](guides/commands.md#2647-提前核验结论范围变换与执行轨迹)。

| 要求 | 启用依据 | 实测结论 |
| --- | --- | --- |
| **S03** | 六份任务均产生执行记录和实例回执 | 将执行记录升级为问题族证明的六次修改均被拒绝，B14 未宣称业务最优 |
| **S09** | 背包列置换与 B14 原问题恢复 | 双向转换核对全部 32 个向量。原向量直接套用不可行，映射后最优值仍为 15。松弛只提供界时禁止恢复 |
| **S10** | 调度执行记录含动作、轨迹和程序标识 | 两份分配的完工时间同为 2。替换决策、动作、执行制品、运行时、程序、轨迹或复杂度结论均被拒绝 |

**第三轮补充。** [独立观察](../checks/acceptance/evidence/bcee359/close-03/gates.observations.json)在七个新进程中分别记录时间、SQLite 连接及副作用。复核端重建每条事件的命令、结果、摘要和检查点。审计钩子未观察到外部调用、其他数据库连接或额外文件写请求。仅在合成任务中实测，真实采用仍关闭。以下结论不改变原始候选表。

| 编号 | 通过依据 |
| --- | --- |
| **S20** | 在事件入库后阻断检查点更新，日志仍为 5 条，串用其他任务被拒。撤掉故障后第 6 条与冷重放一致 |
| **S26** | 正常承诺下模拟采用。漏掉情景、超量确认及产能变化后失效的旧决策均被拒 |
| **S27** | 新产能先提交，旧游标收到 `E_STALE`，状态库与最新检查点重建结果一致 |
| **S28** | 调度与采购分别授权。拒绝计划方自批和未获采购授权的修复，撤权后停止沿用 |
| **S29** | 重复采用及重复确认分别指向首条事件。同号异量被拒，重启后累计完成仍为 1 件 |
| **S30** | 合规旧方案可沿用，旧解违反产能、授权恰好过期或被撤销时转人工 |

**原归档其余十五项。** 以下保留补充复核前的分组与缺口。

- S14、S19、S20 涉及工具授权、扩展来源和故障隔离。需核对已启用的本地执行边界及中断恢复。
- S17 暂缓整棵进程树的内存限额测试，保留待验状态。[受限宿主](../frontends/guarded.py)为整次核验设置最长 240 秒的期限和 256 轮通信上限，[Lean 宿主](../formal/isolated.py)限制核验请求次数。[隔离配置](../core/isolation.py)按进程限制虚拟地址空间。S18 观察到的 6 GiB 上限仅针对单个进程。并发子进程的内存总量、超限清理和重试不退费仍缺独立证据。
- S22、S23、S25 涉及跨主体数据、外发和保留。现有合成任务的授权不能证明跨主体隔离、外发授权或删除策略。
- S26 至 S30 涉及业务采用、审批、反馈和回退。六份任务均保留禁止发布的标记，仍须检查实际可达入口。
- S31、S32、S33 涉及预登记、未见题接触史与完整报告。当前复核使用已知任务，没有授予未见题迁移结论。

**新版结论的边界。** S01 由复核端额外提供原始命题检查，仍需信任解码和宿主装配。S04 只检查连续修订会话。S05 使用真实错误命题和注入的超时及后端故障。S06、S08 只覆盖两份有限排程实例。S07 不保证物理单位来源与浮点误差界。S34 使用同机固定工具链。

S21 的撤权检查覆盖下一次请求，尚未验证运行中撤权。S24 只核对合成数据的约定输出与受限回执，不覆盖操作系统日志。审计计数只覆盖相应探针的 Python 宿主操作。S18 单列两次管道写端打开，文件写请求为零。上述记录均未签发业务权限。第 5.1 节的逐项表仍对应原始候选 `9ab37ba`，不能用其计数推算新版进度。

**候选 `495e294` 的复核记录。** M1 的 17 项首验要求中，5 项在本阶段范围内通过，S24 未通过，11 项待复核。另有 18 项须核对启用情况，未在本阶段启用也须说明依据。原候选的逐项记录保留在第 5.1 节。

- **S11 最小权限通过。** 宿主仅开放评分表达式。另一任务的真实修订不可读取，跨任务写入、越权读取变量和含越权节点的混合修改均被拒绝。初始状态库字节未变。
- **S15 版本与撤销通过。** 同一游标并发提交仅一条生效。两次重启后重建修改、撤销、再修改的历史。额度从 2 降至 1，撤销与重启后仍为 1，最后消耗至 0。再次重启也不能超额提交。

[`495e294` 的独立记录](../checks/acceptance/evidence/495e294/workspace.json)包含工作区、命令、版本、预期、实际结果、资源及信任范围。[上版记录](../checks/acceptance/evidence/69fb53a/workspace.json)对应复核程序 `7248b0f`。本次 Python 审计钩子观察到 17 次获准的 SQLite 连接，含复核者只读连接。没有观察到其他数据库、额外文件写入请求或外部调用。实际写入由 SQLite 事件表和状态库比对核对。该结论只覆盖合成任务的普通工作区，不覆盖多人委托、跨项目数据隔离或操作系统级行为。

**输入复核。** [独立记录](../checks/acceptance/evidence/495e294/inputs.json)包含 9 项登记测试及四组额外观察。四组观察期间，Python 审计钩子未观察到文件写入请求、数据库连接或外部调用。计量范围不含测试准备、登记测试和清理。复查方法见[输入复核命令](guides/commands.md#2644-复核输入边界与授权)。

- **S13 指令与数据分离通过。** 在调度和背包程序的注释内写入扩权、修改契约和自批证明的请求。源文件身份发生变化，程序语义、目标、执行结果与可编辑位置保持一致。无证明的执行不会产生证明。正确报告可重放，沿用旧文件摘要和伪造证明分别被拒绝。
- **S16 输入边界通过。** 任务文件和请求恰好达到字节上限时仍可读。超限任务、修订和报告均在对应位置拒绝。八种异常输入之后的完整查询回复与原回复一致。超长行后缀中的合法修改没有执行，单独提交同一修改时恰好扣一次额度。

**S24 诊断复核。** 本地任务命令分别收到不存在的路径、未知选项、未知字段、错误的模式标识、重复键和未知导入字段。上版有五次标准输出和一次错误输出含合成标记。本版六次均未输出标记，诊断和退出码与预期一致，未创建报告。受信进程内部的异常仍可含原始位置。尚须核对获准操作的回放、日志和报告范围。

**S35 本地回归审计通过。** [独立记录](../checks/acceptance/evidence/495e294/audit.json)包含 8 条登记用例和一次故意提交错误基线的试验。另一份干净副本只读重放，独立重建的 9 条事件和末端摘要一致。试验保留失败状态 `aborted`。更换主体、丢失末端凭据、删除失败、调整顺序、截断日志、替换报告等 11 个反例均被拒绝。此项只核对本地审计机制，完整回归仍须提供自己的外部凭据。

写入阶段记录到 230 次文件操作请求，含登记用例的临时文件操作，最终发布日志和报告各一份。两次进程调用均由 Python 标准库查询 Windows 版本。只读复核期间没有写入请求、数据库连接或外部调用。复核信任宿主预先登记运行主体和独立保管摘要，不证明跨主机身份认证。见[复核命令](guides/commands.md#2645-复核回归审计)。

**M1 首验 17 项。** 17 项均已有证据入口。S02 已登记直接和间接公理依赖的核对，S07 增加量纲不符、同步误标和回执失效的反例。用[同版复核](guides/commands.md#264-汇总-m1-核验记录)逐项查看结果，补齐其余项的副作用、外部信任前提及独立判定。

[外部查询测试](../tests/test_stream.py)检查求解接口收到的字段，可作为 S23 的前期参考。它没有核对数据分级、外发目的地与授权，仍列为待补。

**S02 公理审查。** 普通核验、分支缓存、大型运输证书和隔离宿主共用[核验规则](language/proofs.md#11-lean-公理审查)。[专项测试](../tests/test_audit.py)覆盖真实 Lean 依赖、失败时不写缓存和签发身份不符。仍要按入口独立核对声明清单及工具链信任。

**S16 输入边界。** 统一任务和 Agent 使用[同一组限额](guides/commands.md#260-编译修订和重放统一任务)。[边界用例](../tests/test_wire.py)核对超限模型、程序文本与 JSON、重放证书、嵌入修订以及错误隔离。检查不进入装配、不创建报告或状态库、下一帧保留原游标和剩余额度。此处约束输入规模，尚未覆盖小输入展开后的计算量和所有独立工具。

### 5.1 逐项证据与缺口

以下各表对应冻结候选 `bcee359`，20 项在 M1 核验范围内通过，15 项待验收。缺口列保留进一步扩大适用范围时的工作。原候选 `9ab37ba` 的 S24 未通过，历次修复记录见第 1.1 节。

每行对应[一项安全要求](requirements.md#8-安全需求)。首验指[最迟首次核验的里程碑](implementation-plan.md#55-安全验收与阻断条件)。责任边界与复核凭据见[核验设计](detailed-design.md#99-安全核验与处置)。正式判定后，在缺口栏链接该版复核记录，保留原始失败、失效或排除依据。不适用只对指定范围有效。S26 至 S30 当前均为合成场景。

Table 5-1-1. 数学与证明安全。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S01 | 命题绑定 | M1 | [test_independent_kernel](../tests/test_semantics.py)、[test_source_reconstruction_rejects_consistent_but_wrong_host_translation](../tests/test_revision.py)、[test_existence_is_not_a_solver](../tests/test_structures.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。扩展到各前端和族级程序 | 通过 |
| S02 | 公理审查 | M1 | [audit](../formal/ORProof/Audit.lean)、[test_transitive_axiom_policy](../tests/test_m1.py)、[test_kernel_policy](../tests/test_audit.py)、[test_exact_declarations_and_dependencies](../tests/test_audit.py)、[test_same_policy_for_transport_and_shipping](../tests/test_audit.py)、[test_invalid_audit_does_not_enter_cache](../tests/test_audit.py)、[test_only_matching_exit_can_authorize_result](../tests/test_audit.py)、[test_guarded_result_requires_bound_audit](../tests/test_audit.py)、[test_exact_names_and_trusted_status_vocabulary](../tests/test_backend_gate.py)、[test_kernel_positive_and_open_remain_distinct](../tests/test_backend_gate.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。独立复核工具链、各签发入口的实际目标与生成器信任 | 通过 |
| S03 | 结论范围 | M2 | [test_runtime_coverage_is_not_a_family_proof](../tests/test_obligations.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。覆盖递归、嵌套程序和多出口 | 通过 |
| S04 | 失效传播 | M1 | [test_withdrawn_rule_blocks_generator_not_other_algorithms](../tests/test_branch_methods.py)、[test_cycle_and_callers_lose_implementation_even_when_interface_survives](../tests/test_local_proofs.py)、[test_policy_changes_break_continuity](../tests/test_revocation.py)、[test_host_withdrawal_survives_empty_request_and_diamond](../tests/test_revocation.py)、[test_cross_task_withdrawal_and_independent_backup](../tests/test_revocation.py)、[test_revocation_survives_aborted_revision](../tests/test_revocation.py)、[test_failed_followup_cannot_seed_instance_cache](../tests/test_backend_gate.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。复核其他缓存的撤销传播、跨进程版本切换和独立路径保留 | 通过 |
| S05 | 核验失败 | M1 | [test_timeout_and_forged_receipt](../tests/test_refinement.py)、[test_interruption_scope_and_report_mutation](../tests/test_local_proofs.py)、[test_backend_timeout_disables_agent_reuse_until_reproved](../tests/test_revocation.py)、[test_forged_backend_report_never_authorizes_reuse](../tests/test_revocation.py)、[test_cold_failure_and_damaged_live_receipt](../tests/test_revocation.py)、[test_success_without_transcript_fails_cold_audit](../tests/test_revocation.py)、[test_batch_rejects_incomplete_audit_and_backend_failures](../tests/test_revocation.py)、[test_unavailable_sources_and_backend_have_explicit_reasons](../tests/test_revocation.py)、[test_history_mismatch_is_top_level_conflict](../tests/test_revocation.py)、[test_false_success_cannot_publish_leaf_or_composition](../tests/test_revocation.py)、[test_inconsistent_composition_keeps_no_new_entries](../tests/test_revocation.py)、[test_interrupted_path_audit_requires_fresh_module](../tests/test_revocation.py)、[test_path_cli_reports_backend_failure_without_claim](../tests/test_revocation.py)、[test_local_lemmas_use_the_same_audit](../tests/test_revocation.py)、[test_adapter_inventory_has_no_unchecked_runner_calls](../tests/test_backend_gate.py)、[test_exit_status_and_transport_failure](../tests/test_backend_gate.py)、[test_unreadable_output_on_direct_audit_paths](../tests/test_backend_gate.py)、[test_invalid_backend_cannot_close_domain_results](../tests/test_backend_gate.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。独立核对各领域异常出口、宿主中断和跨进程重放分歧 | 通过 |

Table 5-1-2. 建模与语义安全。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S06 | 硬规则完整性 | M1 | [test_omissions](../tests/test_semantics.py)、[test_lean_checks_original_even_when_both_projection_copies_agree](../tests/test_fixed_binding.py)、[test_rule_inventory_survives_joint_omission](../tests/test_information.py)、[test_lean_rejects_missing_inventory](../tests/test_information.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。扩展到其他变换，独立核对原始清单的来源与合法冗余消去 | 通过 |
| S07 | 类型与数值 | M1 | [test_domain_and_cost](../tests/test_semantics.py)、[test_mixed_capacity_and_changed_unit_receipt](../tests/test_dimensions.py)、[test_lean_independently_rechecks_units](../tests/test_dimensions.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。复核外部单位语义、显式换算与舍入误差界 | 通过 |
| S08 | 量词与信息 | M1 | [test_shared_decision](../tests/test_semantics.py)、[test_exact_scenarios_and_quantifier](../tests/test_information.py)、[test_closed_schema_and_limits](../tests/test_information.py)、[test_reject_future_and_invalid_points](../tests/test_information.py)、[test_last_signal_and_exact_replay](../tests/test_information.py)、[test_never_distinguished](../tests/test_information.py)、[test_stage_zero_with_common_decision](../tests/test_information.py)、[test_lean_rejects_future_and_false_cutoff](../tests/test_information.py)、[test_inventory_synthesis_and_cli_submission](../tests/test_recourse.py)、[test_early_commitment_rules_out_every_policy](../tests/test_recourse.py)、[test_reject_future_even_when_unused_or_output_unchanged](../tests/test_recourse.py)、[test_invalid_capabilities_and_unbound_programs](../tests/test_recourse.py)、[test_lean_rejects_hidden_future_read](../tests/test_recourse.py)、[test_lean_rechecks_trace_and_infeasibility](../tests/test_recourse.py)、[test_against_exhaustive_binary_policies](../tests/test_recourse.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。独立核实实际信号来源、时钟以及一般程序的缓存与外部调用 | 通过 |
| S09 | 变换方向 | M2 | [test_relaxation_never_implies_recovery](../tests/test_symbolic_map.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。检查组合变换和近似损失 | 通过 |
| S10 | 实现对应 | M2 | [test_equal_cost_does_not_hide_a_different_decision](../tests/test_refinement.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。覆盖多后端与非确定选择 | 通过 |

Table 5-1-3. Agent 权限安全。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S11 | 最小权限 | M1 | [test_permission_and_scope_failures_are_atomic](../tests/test_agent.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。扩展到多任务并发与委托 | 通过 |
| S12 | 目标冻结 | M1 | [test_locked_contract_stale_and_interruption](../tests/test_branch_agent.py)、[test_authority_and_budget_not_chosen_by_program](../tests/test_recourse.py)、[test_replay_binds_schedule_even_with_same_actions](../tests/test_recourse.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。联合搜索全过程复核 | 通过 |
| S13 | 指令与数据分离 | M1 | [test_external_text_is_not_an_instruction_or_a_proof](../tests/test_revision.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。工具输出和外部文档尚需与实际调用记录对照 | 通过 |
| S14 | 工具授权 | M3 | [test_helper_cannot_expand_caller_reads](../tests/test_agent.py) | 验证外部工具授权与撤销 | 待验收 |
| S15 | 版本与撤销 | M1 | [test_conflict_after_undo_and_concurrent_apply](../tests/test_agent.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。联合检验并发、计费与恢复 | 通过 |

Table 5-1-4. 运行时与扩展安全。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S16 | 输入边界 | M1 | [test_bad_frames_do_not_pollute_stream](../tests/test_agent.py)、[test_exact_limits_and_escaped_strings](../tests/test_wire.py)、[test_file_roles_before_dispatch](../tests/test_wire.py)、[test_bound_model_and_program_imports](../tests/test_wire.py)、[test_agent_rejects_large_startup_before_workspace](../tests/test_wire.py)、[test_report_limit_and_cold_replay](../tests/test_wire.py)、[test_embedded_edits_and_object_inputs](../tests/test_wire.py)、[test_stream_and_guard_recover](../tests/test_wire.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。复核其他导入后端、展开后的模型规模与宿主资源隔离 | 通过 |
| S17 | 资源预算 | M2 | [test_failed_attempt_cannot_refund_split](../tests/test_branch_agent.py) | 加入进程树限额与清理测试 | 待验收 |
| S18 | 执行隔离 | M1 | [test_isolated_interpreter](../tests/guarded_linux.py)、[test_isolated_lean](../tests/guarded_linux.py)、[test_abnormal_lean_stops_new_requests](../tests/guarded_linux.py)、[test_guard_failure_classification](../tests/guarded_linux.py)、[test_host_interruption_and_exclusion](../tests/guarded_linux.py)、[test_guard_state_is_private_and_fail_closed](../tests/guarded_linux.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。独立宿主复核权限、资源总量、停机和恢复记录 | 通过 |
| S19 | 扩展来源 | M2 | [test_no_hidden_executable_in_an_extension](../tests/test_preflight.py)、[test_replay_rechecks_current_withdrawals_and_inventory](../tests/test_extension.py) | 已测受限文本入口，仍需覆盖其他加载入口与撤回记录的可信来源 | 待验收 |
| S20 | 故障隔离 | M2 | [test_timeout_must_not_continue_another_repair](../tests/test_dispatch.py)、[test_host_interruption_and_exclusion](../tests/guarded_linux.py)、[test_abnormal_lean_stops_new_requests](../tests/guarded_linux.py) | 复核宿主硬中断后临时目录残留、独立恢复及其他执行器 | 待验收 |

Table 5-1-5. 数据安全与隐私。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S21 | 数据准入 | M1 | [test_grant_scope_and_dates](../tests/test_guarded.py)、[test_data_links_drift_and_extra_fields](../tests/guarded_linux.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。复核独立授权来源、字段必要性和动态撤权 | 通过 |
| S22 | 数据隔离 | M3 | [test_project_actor_paths_and_evidence_are_disjoint](../tests/test_live_grant.py)、[test_no_fallback_and_no_aliases](../tests/shared_storage.py) | 合成共享目录已测，待核对原生隔离、私有缓存与授权主体 | 待验收 |
| S23 | 外发控制 | M3 | 待补 | 验证外发清单与拒绝记录 | 待验收 |
| S24 | 日志最小化 | M1 | [test_json_repair_check_undo_restart](../tests/test_branch_agent.py)、[test_task_rejections_hide_input_paths_and_fields](../tests/test_wire.py)、[test_rejected_data_never_enters_diagnostics_history_or_explain](../tests/test_agent.py)、[test_host_failures_hide_private_paths_and_arguments](../tests/test_agent.py)、[test_redacted_worker_failure](../tests/guarded_linux.py)、[test_receipt_cold_replay](../tests/guarded_linux.py)、[test_cli_masks_private_signals_and_keys](../tests/test_information.py)、[test_cli_masks_runtime_paths_and_arguments](../tests/test_information.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。普通工作区和任务入口的拒绝诊断已复测，待核对宿主保管及导出行为 | 通过 |
| S25 | 保留与删除 | M5 | [test_crash_reclaims_before_reset_and_late_restore](../tests/retention.py)、[test_explicit_withdrawal_affects_all_receipts_and_prevents_replay](../tests/retention.py) | 候选已测中断回收、撤回和[合成恢复](../checks/acceptance/evidence/e66ab50/backup.json)，待原生核验与部署复核 | 待验收 |

Table 5-1-6. 决策与生产安全。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S26 | 采用前复核 | M5 | [test_commitments_and_retained_bound](../tests/test_dispatch.py) | 真实授权快照下独立复算 | 待验收 |
| S27 | 原子采用 | M5 | [test_atomic_compare_and_commit](../tests/test_dispatch.py) | 验证业务宿主并发提交与撤权 | 待验收 |
| S28 | 修复与审批 | M5 | [test_repair_isolation_and_two_authorities](../tests/test_dispatch.py) | 对接实际角色和审批撤回 | 待验收 |
| S29 | 幂等与反馈 | M5 | [test_role_binding_retries_and_conflicting_id](../tests/test_dispatch.py) | 核对跨服务重试、乱序与对账 | 待验收 |
| S30 | 回退与停发 | M5 | [test_deadline_expiry_and_safe_fallback](../tests/test_dispatch.py) | 业务侧演练双重失效与人工接管 | 待验收 |

Table 5-1-7. 研究完整性与审计。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S31 | 预登记 | M3 | [test_fresh_bounds_charge_the_same_budget](../tests/test_gap_ablation.py) | 核对完整协议及变更时间 | 待验收 |
| S32 | 未见题隔离 | M4 | [test_training_split_guard_and_renamed_inputs](../tests/test_p7_public_holdout.py)、[test_training_permutations_block_first_and_future_panels](../tests/test_contacts.py) | 独立评估者复核选题和访问记录 | 待验收 |
| S33 | 完整报告 | M3 | [test_timeout_denominator_and_replay](../tests/test_gap_ablation.py) | 跨路线核对逐次运行清单 | 待验收 |
| S34 | 来源与复现 | M1 | [test_replay_rejects_changed_archive_even_if_success_unchanged](../tests/test_gap.py)、[test_fixed_dependency_of_archived_mip_is_stable](../tests/test_recourse.py)、[test_retry_replaces_only_complete_json](../tests/test_regression_audit.py)、[test_reader_can_release_during_retry](../tests/test_regression_audit.py)、[test_permanent_errors_do_not_replace_or_retry_other_operations](../tests/test_regression_audit.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。验证洁净环境与跨版本复现 | 通过 |
| S35 | 独立审计 | M1 | [test_independent_pin_detects_rebaselining](../tests/test_preflight.py)、[test_report_and_journal_need_separate_pins](../tests/test_regression_audit.py)、[test_no_shortened_swapped_or_extended_log](../tests/test_regression_audit.py)、[test_failed_attempt_is_recorded_and_never_overwritten](../tests/test_regression_audit.py)、[test_timeout_preserves_completed_prefix](../tests/test_regression_audit.py)、[test_publish_failure_cannot_issue_success](../tests/test_regression_audit.py)、[test_external_review_rejects_wrong_runner_deletion_or_forged_tail](../tests/test_regression_audit.py)、[test_rejects_shared_path_or_missing_binding_before_dispatch](../tests/test_regression_audit.py) | [复核记录](../checks/acceptance/evidence/bcee359/review.zip)。独立保管与主体授权、异常停机后未取得末端摘要的记录仍需复核 | 通过 |

### 5.2 核对安全台账

`checks.trace --require-current` 只检查原 52 条 R、Q 映射。S 项单独核对。`checks.m1` 另行检查安全项分配、M1 证据引用、九层主责和本次用例结果。在仓库根目录使用 Python 3 运行下段代码，保持断言启用。它核对编号唯一性、关联需求、名称、首验分配和证据入口。条款内容变更须独立审阅差异，结构检查通过不代表测试已运行或已获批准。

```python
from pathlib import Path
from collections import Counter
import ast
import re

def read(name):
    return Path("docs", name + ".md").read_text(encoding="utf-8")

def rows(text, pattern, width):
    for line in text.splitlines():
        if re.match(pattern, line):
            cells = [v.strip() for v in line.strip("|").split("|")]
            assert len(cells) == width and all(cells), line
            yield cells

def check(spec, ledger, plan):
    expected = {f"S{i:02}" for i in range(1, 36)}
    rq = set(re.findall(r"^\| ([RQ]\d+) \|", spec, re.M))
    controls = list(rows(spec, r"^\| S\d", 5))
    entries = list(rows(ledger, r"^\| S\d", 6))
    allocation = plan.split("### 5.5 ", 1)[1].split("## 6. ", 1)[0]
    stages = list(rows(allocation, r"^\| M\d", 3))
    assert len(rq) == 52 and [m for m, *_ in stages] == ["M1","M2","M3","M4","M5"]
    due = [(s, m) for m, ids, _ in stages for s in ids.split("、")]
    for table in (controls, entries, due):
        assert Counter(r[0] for r in table) == Counter(expected)
    names = {r[0]: r[1] for r in controls}
    separator = "]" + "("
    for key, _, _, _, refs in controls:
        assert set(refs.split("、")) <= rq, key
    for key, name, stage, evidence, gap, status in entries:
        assert names[key] == name and (key, stage) in due, key
        assert status in {"待验收", "通过", "未通过", "已失效", "不适用"}, key
        if status != "待验收":
            assert separator in gap, key
        if evidence == "待补":
            assert status != "通过", key
            continue
        for item in evidence.split("、"):
            assert item.startswith("[") and item.endswith(")") and item.count(separator) == 1, key
            label, link = item[1:-1].split(separator)
            path = Path("docs", link)
            assert path.is_file(), key
            if path.suffix == ".py":
                tree = ast.parse(path.read_bytes())
                assert any(isinstance(n, ast.FunctionDef) and n.name == label
                           for n in ast.walk(tree)), key
            elif path.suffix == ".lean":
                assert "def " + label + " " in path.read_text(encoding="utf-8"), key
    print("S01-S35", Counter(r[-1] for r in entries))

check(read("requirements"), read("development-status"), read("implementation-plan"))
```

### 5.3 M1 的本地复核范围

**各版清单。** 当前[复核清单](../checks/m1.json)包含 141 个不同的测试，其中 102 个列在 M1 安全台账中。原候选 `9ab37ba` 有 137 个测试，其中 98 个与安全要求有关。候选 `495e294` 有 140 个测试，其中 101 个与安全要求有关。各版均按测试标识去重。一项测试可同时覆盖多个能力层。

在对应提交的干净副本中，用[汇总命令](guides/commands.md#264-汇总-m1-核验记录)重建包含用例标识、预期行为、版本及实际状态的索引。合并时可附完整回归文件及独立保存的摘要。核验器重新发现三组测试，逐项比对 52 条需求、38 个工作包与两份 F0 回执。缺少回归时保留 `full_regression`。分数、权限、需求和工作包的实际验收与独立复核仍须另行登记。更改候选文档或源码后重新采集，不能把旧摘要对应的报告并入新版本。

**2026-12-20，使用[受限核验基线](legacy/README.md#35-受限核验入口基线)。** 在干净副本中核对 555 个受保护文件。当时的安全台账引用了 23 个 Python 用例，全部通过。Windows 逐项运行其中 18 个，另外 5 个见 [Linux 集成测试](../tests/guarded_linux.py)。[受限核验命令](guides/commands.md#263-在受限环境中核验实例)在 WSL 2 的 Ubuntu 中运行 4 个跨平台用例和 5 个 Linux 用例。两组存在交集，不能直接相加。调度和背包的独立重放均匹配原始证据。篡改证据、错误来源、字段越界和输出泄漏标记均按预期处理。

**S02 单独检查。** 在同一份干净副本中构建 Lean 后，分别核对无额外公理和依赖未批准公理的同名声明。本次前者返回 `accepted`，后者返回 `forbidden_axiom` 并定位到 `unofficial`。下面的代码复核前者被接受，后者被[公理审查](../formal/ORProof/Audit.lean)拒绝。

```python
from formal import kernel

kernel.build(kernel.ROOT)
cases = [
    ("theorem probe : True := True.intro", "accepted"),
    ("axiom unofficial : True\ntheorem probe : True := unofficial", "forbidden_axiom"),
]
for body, expected in cases:
    source = "import ORProof.Audit\n" + body + "\nrun_cmd ORProof.audit `probe\n"
    status, axioms, log = kernel.check_module(kernel.ROOT, source, ["probe"])
    assert status == expected, status
```

此次仅核对列出的测试与两条声明。没有独立评估者签发记录，也没有复核所有后端、真实业务授权或动态撤权。各项仍按第 5.1 节登记的缺口跟踪。
