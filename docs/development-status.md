# ORProof 开发状态与验收证据

> 写作日期：2026-12-22
>
> 范围：45 条功能需求、7 条质量需求和 35 条安全需求的证据、适用范围与剩余工作。

## 1. 如何判断开发进度

### 1.1 里程碑进度

**ORProof 已在有限离散优化中验证核心研究思路。当前优先逐条核对 M1 的需求、工作包和安全适用性。** 52 条功能和质量需求均有实现和证据索引，28 条达到案例核验，24 条仍为部分实现。索引检查核对引用、编号和验收摘要。各里程碑仍有未满足的条件，不能用案例占比替代完成度。

[安全台账](#5-安全需求台账)另列 35 条安全要求。适用项必须 100% 通过，不能折算成九层评分。以下按提交区分结论。

**当前候选 `bcee359` 待验收。** 第四次源码核对确认 4 项受保护文件变化。分支客户端从已获准读取的叶节点恢复维度，先核对父节点、分支方向和诊断位置。Windows 上分支客户端模块的 8 项测试全部通过。p0033 的下界从 2,521 提升到 2,551，撤销后回到 2,521，未达到 2,600 的目标。

[新版任务记录](../checks/acceptance/evidence/bcee359/tasks.zip)来自该提交的独立执行。重放六份任务并核对 25 条记录，独立枚举 2,080 次候选决策。五个实例的保证成立，缩小调度参照后原保证被反驳。[132 项通用测试](../checks/acceptance/evidence/bcee359/portable.json)和 [9 项 Linux 隔离测试](../checks/acceptance/evidence/bcee359/linux.json)均通过。已重建[合并回执](../checks/acceptance/evidence/bcee359/combine.json)并核对独立摘要。

**验收预览。** 主入口对该候选的判定为 `PENDING`。已通过 90 条，包括四项交付、M1 列九个能力层、20 项安全要求、27 条功能需求和 30 个工作包。仍有 50 条待核对，包括 25 条需求、8 个工作包、15 个安全项、基线和完整回归。剩余工作包中，P6-01 至 P6-04 为 M1 必验，其余仍须核对适用范围。复核记录按类型分别判定，不按条目数计算项目完成度。

**[P1 建模复核记录](../checks/acceptance/evidence/bcee359/modeling.json)。** [独立复核](guides/commands.md#2649-复核-p1-建模和需求)覆盖 35 项去重后的登记用例。按 M1 的有限实例范围核对 P1-01 至 P1-10 及 R01、R03、R04、R20、R21、R25。逐点重算 85 个调度和背包决策，其中 72 个可与旧入口直接比较。清空子过程的后置条件，两个程序出口仍保留宿主要求，错误解仍被识别。[Lean 反例](../checks/Nonattainment.lean)在同一目标序上分别证明可行但下确界未取得以及不可行。

**R02 待验。** 空求和返回零，空极大值使用显式默认值，非法下标和除零可定位到参数。现有记录仅核对了这些表达式的求值。仍需检查[定义域义务](language/mathematics.md#2-定义域也是证明目标)是否覆盖所有可达分支，包括短路求值、空归约和依赖输入维度的索引。

**[P2 程序复核记录](../checks/acceptance/evidence/bcee359/programs.json)。** [独立复核](guides/commands.md#26410-复核-p2-程序搜索和信息访问)覆盖 34 项登记用例，核对 P2-01 至 P2-05 及 R05、R06、R07、R11、R32、R42。递归、动态规划和分支搜索在同一任务下都得到背包最优值 15。限额运行保留三个未解区域，只核定区间 $[15,27]$。将表更新从计算改标为预处理，两次都在第 55 次更新超过上限 54，均未交付输出。

在线调度的两个输入有三个相同的可见前缀，固定策略在这些前缀上的决策一致。使用四个零时长作业对比缓存查询和直接调用，实际计费分别为一次和四次。两种调用提前读取未来作业时都被拒绝，未提交决策。该证据只覆盖程序层的访问和计费，不包含 S17 进程树测试。

**[P3 证明复核记录](../checks/acceptance/evidence/bcee359/theorems.json)。** [专项复核](guides/commands.md#26411-复核-p3-定理和实现对应)的 42 项登记测试通过。按 M1 范围核对 P3-01 至 P3-05 和 R08、R09、R10、R38 至 R41。重建双机调度的 34 个证明目标，并在新的候选副本中绕过原生成器，[独立重放 43 个 Lean 声明](../checks/acceptance/evidence/bcee359/lean-replay.json)。撤回容量引理后，两条依赖路径被阻断，独立求和与距离定理仍可复用。冷重验得到相同的目标和节点。

对非负整数工时，令 $B$ 为最长作业工时与总工时一半向上取整两者中的较大值。已核验的程序语义覆盖任意作业数和全部允许的并列选择，完工时间 $C$ 满足 $3C\leq 4B$，且 $B=0$ 时 $C=0$。三个工时均为 2 的作业有 8 种分配，最优完工时间为 4，而 $B=3$。因此 $4/3$ 是相对该参照的紧界。程序译为 Lean 的过程仍受信任，实际解释器和二进制实现对应保持开放。

**R22 待验。** 未经授权的公理和占位证明均被拒绝。冻结候选使用 Lean 4.19.0，[构建声明](../formal/lakefile.toml)尚未纳入完整 Mathlib 依赖。该项保留缺口，登记测试通过不自动改变状态。

**[P4 算法复核记录](../checks/acceptance/evidence/bcee359/algorithms.json)。** [专项复核](guides/commands.md#26412-复核-p4-算法和变换)覆盖 49 项登记测试，核对 P4-01 至 P4-07 和 R23、R28、R29、R33。重放八份归档搜索证书，核对背包整数解与有理对偶。五城旅行商的一条路线费用为 35，五个合法 2-opt 邻居均无法改善它。枚举固定起点的 24 种排列，得到全局最优值 34。局优证据不支持全局结论。

两段费用恢复合成为 $6x+13$，目标端的 $6/5$ 倍保证回传后还需计入 $-13/5$ 的偏移。删除恢复映射后只能报告原问题下界 43。流模型经独立枚举得到最优值 16，单独使用浮点回执只能核准可行点与上界。取整破坏原约束时保留 `unknown`。

生产分配的 `repair2` 情景有 1,000 种候选分配，其中 15 种可行。按费用、变动件数依次最小化，精确流得到 $(14,2)$，忽略交期仅给出下界 $(10,2)$，关闭 X2 路线仅给出上界 $(18,2)$。新增联动约束后，原结构匹配失效。记录包含各路线建模、求解及核验耗时，单次测量不能判定哪种方法普遍更快。

**[P5 保证推导和候选选择记录](../checks/acceptance/evidence/bcee359/synthesis.json)。** [专项复核](guides/commands.md#26413-复核-p5-的保证推导和候选选择)覆盖 27 项登记测试，核对 P5-01 至 P5-03 和 R12 至 R15。目标为 $4/3$ 时，当前充分条件给出阈值 $2/3$。放宽到 $7/5$ 后，阈值区间为 $[3/5,4/5]$。收紧至 $5/4$ 后，充分条件无解，程序定理仍开放。

在工时为 $(1,1,2)$ 的输入上，原程序四条允许路径的完工时间均为 3。修改作业顺序后重新枚举，两条允许路径的完工时间均为 2，原反例的动作序列已不可用。另一次抽象违例未得到具体执行支持，系统保留了候选。

五个候选中三个被反例淘汰，两个通过原任务的 $4/3$ 保证检查。对每个输入先取各项指标的最坏值，再在三个训练输入上等权平均。两者平均完工时间均为 2，平均读取次数分别为 $338/3$ 和 $347/3$。按预先固定的规则选择读取次数较少的程序。三个留出输入的平均完工时间为 $17/3$，同轮重评或调整评分顺序均被拒绝。

**[九层复核记录](../checks/acceptance/evidence/bcee359/layers.json)。** 按[复核命令](guides/commands.md#2648-复核-m1-九层和交付阻断项)核对原始输入、两组登记用例与独立结果。六份任务交叉使用其他五个题名，30 次编译都保持原索引。两次授权修订后，调度有 46 个开放义务，背包有 61 个，均保留来源。共同排程的 16 处约束逐条对应情景、路径与条款。D04 结论限于上述任务、等值错绑、旧契约和 14 个兼容入口。

**M1 候选 `495e294` 未通过。** [三次源码核对](../checks/acceptance/migration.py)分别确认 4、7、4 项受保护文件变化，旧清单逐字节保留。新增 3 项 S24 反例后，[140 个必验用例](../checks/acceptance/evidence/495e294/combine.json)全部通过。完整回归的 843 项主测试中 841 项通过，另有 52 项旧版测试和 6 项 F0 测试通过。[小实例与 p0033 的客户端](../examples/agent/branch.py)依赖已脱敏的维度，两个合法修复流程均被中断。该候选不能签收。

**`495e294` 的有效证据。** [9 条 Linux 隔离测试](../checks/acceptance/evidence/495e294/linux.json)全部通过。S11、S13、S15、S16、S35 已在 M1 范围内独立复核。[六份任务的 25 条记录](../checks/acceptance/evidence/495e294/tasks.zip)覆盖编译、执行、冷重放和背包映射，独立枚举检查 2,080 次候选决策。调度参照改变后原保证仍被反驳。任务入口的源码摘要参与局部证明标识。[独立比对](../checks/acceptance/rebinding.py)按实际源码重算 123 个局部目标的标识和所在 Lean 模块摘要，核对父子修订关系、语义、证明状态与执行结果。版本变化后不得沿用旧版测试结论。

**中间提交 `69fb53a` 未通过。** [130 条通用用例和 9 条 Linux 用例](../checks/acceptance/evidence/69fb53a/combine.json)均通过，但[独立诊断检查](../checks/acceptance/privacy.py)发现本地任务命令在六种失败路径中返回合成标记。Agent 工作区的修复没有覆盖这个命令。将这组合并回执送入 `495e294` 的复核流程时，核验器已按版本不符拒绝。

**原候选 `9ab37ba` 未通过。** [复核分支的验收入口](guides/commands.md#2642-独立复核-m1-候选)从 Git 读取原提交。128 项通用用例和 9 项 Linux 用例的合并记录对应同一候选。[任务记录](../checks/acceptance/evidence/tasks.zip)包含六份任务的编译索引、执行报告、执行摘要和冷重放摘要，另有一份背包映射记录。按[开发计划](implementation-plan.md#531-m1-统一语言核心)核对以下内容。

- **统一入口。** 六份任务更换文件名后经同一入口编译，索引逐字段一致，核对六类输入、原文到义务的映射、可编辑位置和信任清单。
- **运行闭环。** 两次调度、两次背包及两组共同排程共检查 $2\times8+2\times32+2\times1000=2080$ 次候选决策。固定调度决策，参照从 2 改为 1 后，原保证被反驳。背包交换列后，原向量不可行，映射后仍取得 15。共同排程的 A、B 各自可行但无公共解，B、C 只有一个公共解。没有授予算法族定理或业务发布权限。
- **错误检查。** 八个拒绝场景的诊断与路径均符合预期。Python 审计钩子未观察到指定写入或外部调用。七类扩展均明确报告能力缺口，十四个旧命令的退出码与去除计时字段后的输出一致。
- **阻断条件。** [工作区复核](../checks/acceptance/agent_checks.py)向普通 Agent 提交含合成标记的未登记字段。请求被拒，SQLite 未写入标记，但诊断、`history` 和 `explain` 均返回该标记。S24 未通过，候选不能签收。并发提交只有一条生效，撤销、重启和旧游标重试没有退回已用提交额度。
- **其他未决条件。** 首次完整回归报告记录主测试 840 项、兼容测试 52 项、F0 测试 6 项通过。运行端的独立摘要未留存，这份报告仅供诊断。正式签收还需同版回归的独立凭据、阻断项与基线差异审阅、九层评分、适用需求和工作包结论及安全复核。

**候选版本记录。** 提交 `f64db8a` 的两组 M1 测试共 65 项，另核对 52 个补充测试，去重后共 110 项。六份任务报告已分别重放，含保持决策不变而改变参照后被反驳的调度保证。旧 F0 回执与当前核验器存在版本差异，完整回归未通过。后续版本须重新采集证据，不沿用这些测试结果签收。

**M1 候选 `56c1325`。** 69 项专项和 45 项补充测试通过。另用 Windows 和 Linux 的独立枚举程序复核七份实例记录，识别 17 个错误。16 次 Linux 宿主检查覆盖准入、拒绝、受限运行和重放。这些证据只对应[原冻结版本](legacy/README.md#40-m1-完整回归对照与历史调度轨迹)。

**同版本完整回归通过。** `56c1325` 的主测试 707 项、兼容测试 52 项、F0 测试 6 项全部通过，无跳过。两份 F0 回执重放无差异。114 项专项与补充用例中 105 项已在完整回归内，另有 9 项 Linux 专项，合计 774 个不同的通过用例。按[合并规则](guides/commands.md#264-汇总-m1-核验记录)复核 52 条需求、38 个工作包的用例映射和三个测试集合，并比对提交中的源码和文档清单。独立复核、实际副作用、九层评分、安全结论、需求与工作包签收仍开放。

完整回归文件 SHA-256 为 `405c9ff24296a819753cb0a5c1e727318bf5f5de228bab3054189fb755e1102d`。合并回执的对象摘要为 `1ff6025dd15ce8029d561cdf6f1a2821d79cd942096399c3d3ce91538ec57c4d`。这些摘要只标识当次记录。后续源码、文档或测试变化时，按新版本核对证据。

**M2 源文核验候选 `31b872e`。** 74 项专项回归通过。[表格程序](examples/knapsack.md#6-从提交的源文独立核对定理)的独立源文件核对审查 17 项声明，其中包含结构化程序的 7 项。另核对实例的 34 项声明。CRLF 与 LF 输入规范化后重放相同，多余空格超出当前识别范围。单次实例最优不自动授予源文定理。本版本尚未完成全量回归。

**源码核验之后的冻结版本 `4f491cd`。** 主测试 720 项、兼容测试 52 项和 F0 测试 6 项均通过，无跳过。两份 F0 回执的重放差异均为空。完整回归文件 SHA-256 为 `cd6634a750dfd198c46e5af6867be9f086f23186f08156d15a2cf21f9df015db`。该次记录不包含后续循环头、事件、三类修改和前沿检查。

**前沿核验版本 `7678a57`。** 主测试 745 项、兼容测试 52 项和 F0 测试 6 项全部通过，无跳过。两份 F0 回执重放无差异。完整回归 SHA-256 为 `e9b26ff7436f81b918ad5c81e567b28e5be88bbdbe45fbeb5fb399a84e161ec7`。这份记录不覆盖后续限额队列、保持、区间与策略定理。

**输入边界版本 `afea64f`。** 67 项通用用例和 9 项 Linux 用例全部通过。合并回执对象摘要为 `8a52321ffb69529052f4de405a080caa3909316eb35db623d39550f84876262c`。另做 64 项专项回归，去重后共 122 项。调度、背包和两份共同排程任务在两个系统中的非证明执行结果一致。运行时版本不同，八次交换报告均在执行绑定处被拒绝。该记录不包含后续公理审查改动，不作独立签收。

**公理审查版本 `0ffbbc1`。** 73 项通用用例和 9 项 Linux 用例通过，合并回执对象摘要为 `714cfc6a789e5fb32b079a3b37600f78b83deda75ebcd3f7f1d616cce8f98d46`。加上 54 项专项与 12 项补充核验，去重后共 130 项。两份 F0 回执的重放差异均为空。该记录不覆盖后续撤销和重验逻辑。

**撤销与核验失败。** [专项用例](../tests/test_revocation.py)用真实 Lean 建立初始证明，再模拟独立重验超时。原版本下一次请求仍可在零预算下复用 7 个目标。修订后应返回 `unknown`，重新成功核验后才恢复复用。跨任务检查采用两个依赖共同方法的测试目标和一条独立备用路径，另用[工厂与仓库案例](../tests/test_instances.py)核对实际应用。仍需独立复核其他后端和跨进程行为。

**路径证明复核。** 在 [S05 专项](../tests/test_revocation.py)中模拟内核适配器返回成功却丢失声明、引入未批准公理、缺少或重复审计输出，以及输出与公理表不符。路径证明和局部引理共用审查入口。复合结论与路径前提不一致时不发布新缓存。故障由测试注入，正常 Lean 审计仍须独立通过。

**路径核验版本 `a281b96`。** 89 项通用用例和 9 项 Linux 用例通过，合并回执对象摘要为 `5fccf886976d53a8fd695a1a8c948e35a311f9a14b5dff374b3bbcfb18a79bf5`。35 项基线与审计测试和 23 项路径与局部证明测试均通过，连同两组 M1 用例去重后共 136 项。修改依赖、公理或公式并重算摘要的三份路径报告均在重放时被拒绝。这份记录不覆盖后续模块核验入口调整。

**模块返回值检查。** [专项用例](../tests/test_backend_gate.py)静态检查 35 个文件中的 37 处模块核验调用，另用容量下界、F0 和性能定理组合测试七种异常返回。受限宿主和分支缓存另核对原始日志。实例证明延迟到所需的区域、轨迹和局部检查均返回后才写入缓存。静态调用检查不能代替逐个入口的真实故障实验和独立复核。

**策略版本 `3ada085` 完整回归。** 主测试 766 项、兼容测试 52 项、F0 测试 6 项全部通过，无跳过。两份回执重放均无差异。完整回归文件 SHA-256 为 `50b3bd5d17a871d1c963a991a5228e54f17df24371b3219eeca4adf8e7a2f2b5`。本轮未覆盖后续输入、审计及撤销改动。

**模块审计版本 `f03da5f`。** 96 项通用用例与 9 项 Linux 用例通过。合并回执对象摘要为 `6a9d9ae96fe737b39da6e9327b0abb0080a096d54f6ccc479ca4d90f096d0a96`。三个适配器各注入七种错误，21 次均返回 `unknown`。该版本尚未核验下面的决策时点。

**[决策时点](language/proofs.md#17-一次决策的最早可行时点)。** 在[两轮信号](../examples/semantics/signals.json)下，A、B 第一次观测相同，第二次才可区分。最早可行时点为 2。若历史始终相同则全程无解。B、C 无需信号即可共同排程。[反例](../tests/test_information.py)检查漏行、提前换解和伪造阻断前缀。结论只适用于已声明的可见历史和一次决策，原共同决策的保证与发布权限不变。

**固定决策入口的拒绝信息。** 开发中对九次无效输入插入合成标记，五次从信号、动作或字段值回显。修订后[入口](../frontends/semantics.py)仅保留诊断码和受限位置，另测参数解析、未知键、文件路径和后端日志。此范围不含成功回执、其他接口或独立日志保管。

**单次决策版本 `11db041`。** 同一冻结版本通过 107 项通用测试和 9 项 Linux 测试。合并回执对象摘要为 `25aa9d4a370bc1b1d49e7559af7715df93596e0ebe5f33f2884a41c29aad430c`。加上专项和 F0 检查，去重后通过 150 项。独立枚举的 65,856 次判定一致，四类代表结果通过 Lean 核验。修复后九次拒绝没有回显合成标记。该版本不含多阶段选择器。后续完整回归在 [p0033 旧树重放](../tests/test_branch_bound.py)发现依赖摘要不一致，因此该版本未通过全量回归。

**[分阶段库存](guides/commands.md#2612-按不同时间承诺库存决策)。** 三个变量在阶段 0、1、2 分别承诺。Lean 核验四个情景中的动作和读取记录，并证明对任意历史的前缀一致性与每次运行的信号读取上界。把第二个承诺提前至阶段 0，Lean 证明所有满足时点约束的决定都不可行。[测试](../tests/test_recourse.py)另将两个二元变量、三种历史下的 36,864 组可行集与时点组合逐一对照穷举策略。该组穷举只核对 Python 搜索。一般在线程序、概率、竞争比和真实时钟仍开放。

**既有证明的依赖隔离。** [时点定理](../formal/ORProof/Information.lean)独立导入原[公共语义](../formal/ORProof/Semantics.lean)。按核验对象分别绑定公共语义、时点与分阶段模块。保留原 [p0033 回执](../examples/miplib/p0033-tree.json)及严格重放条件，另将其直接依赖摘要检查加入 S34。

**存在性与可执行选择。** 旧版 `0ffbbc1` 的完整回归发现[存在性反例](../tests/test_structures.py)传入空审计清单，在执行 Lean 之前就被拒绝。现单独验证空清单被拒，再向 Lean 提交具名声明。把存在性证明当作解会发生类型错误，直接用经典选择不能给出可计算定义。带选择函数的求解器作为正例。

**分阶段版本 `1261e69`。** 同一版本的 118 项通用检查和 9 项 Linux 检查全部通过，合并回执对象摘要为 `7397ea13875e49dcf487ef36124507142abc551d68217fa886fbaffa9c48616a`。连同补充和 F0 复核，去重后共 185 项。Windows 和 Linux 复核 4,096 个含负数的合成模型，3,033 个可行、1,063 个无解，七个代表案例另经 Lean 核验。两端的枚举和证明生成对照不代替两端执行全部 Lean 核验。

**回归保存与审计。** `f03da5f` 完整回归在记录前 403 项结果后替换报告时遇到 Windows 错误 5，该次没有通过。临时目录中，普通读取句柄可复现相同错误。历史占用来源未知。[保存与审计测试](../tests/test_regression_audit.py)覆盖短时占用、持续失败、超时和伪造顺序。配合[外部保存的末端摘要](guides/commands.md#2641-独立核对回归顺序)复核。本地模拟标识和摘要不提供独立身份或保管证明。

**审计版本 `b22735e`。** 128 项通用检查和 9 项 Linux 检查通过。合并回执对象摘要为 `b1dd11c861ce4c489feae2f36368c4a453bdad99b89f96b8c5b924e4c974d289`。连同 61 项补充和 6 项 F0 检查，去重后共 175 项。真实读取占用下，短时锁解除后替换成功，持续占用时保留旧报告并记录未发布。该版本尚未完成全量验收。更早的 `a281b96` 全量回归在存在性反例处失败，原因同上。

**[从保证构造加权覆盖候选](guides/agent.md#16-从保证生成加权覆盖路线)。** 六个开发实例各自生成两种程序输入，十二份结果均经原问题实例的 Lean 比例核验，并与独立枚举最优值对照。三角形中舍入费用为 9/2，原始对偶费用为 5/2。五点环中两者分别为 3 和 5。另对 5,421 组图与权重用半整数网格和对偶约束复核候选生成器。该网格实验不调用 Lean。撤销三角形的松弛最优性证据后，舍入证明受阻，原始对偶证明仍独立通过。

**按新标准，正式通过 0/5。** 下表列出最关键的缺口，完整验收须逐条核对[九层验收矩阵](implementation-plan.md#52-九层验收矩阵)和各项必交成果。没有完成整列复核前保留待验收状态。

Table 1-1-1. 五个里程碑的验收记录。

| 里程碑与清单 | 状态 | 已有证据 | 主要缺口 |
| --- | --- | --- | --- |
| [M1 统一语言核心](implementation-plan.md#531-m1-统一语言核心) | 待验收 | [统一任务](guides/commands.md#260-编译修订和重放统一任务)已覆盖两题修订、[源输入核验](language/proofs.md#9-统一任务的源输入回执)、B14 原分配及[七类语义检查](#13-七类扩展的现状) | 待核对需求、工作包、剩余安全项、基线差异和完整回归 |
| [M2 通用算法与证明](implementation-plan.md#532-m2-通用算法与证明) | 待验收 | [嵌套循环](../tests/test_loop_frames.py)可定位内外层下降失败与写集合变化。[背包程序](examples/knapsack.md#5-核对从程序提取的全输入定理)已证明提取出的结构化定义正常终止且全局最优 | [三类修改](guides/commands.md#265-重放三类算法修改)已有实例对照。通用路径覆盖、解释器全域细化、成本与七类扩展仍待验收 |
| [M3 自主研究](implementation-plan.md#533-m3-数学保证驱动的自主研究) | 待验收 | [覆盖研究](../library/cover_discovery.py)从保证检索两条路线，生成候选并核验原问题。分支对照与覆盖研究共用[检索器](../core/synthesis/route_search.py) | 分支对照仍限定方法。通用结构改写、新引理复用、跨任务消融和持久预算待验收 |
| [M4 跨领域验收](implementation-plan.md#534-m4-跨领域通用性验收) | 待验收 | [公开基准](implementation-plan.md#65-五类基准如何进入计划)已有调度、选址和整数规划案例 | 五类迁移任务尚未逐项通过。缺冻结后由独立评估者选取的 P7-04 未见任务 |
| [M5 产业化能力](implementation-plan.md#535-m5-产业化能力) | 待验收 | [合成事件重放](guides/commands.md#248-重放生产决策事件)覆盖过期拒绝、修复授权和回退 | 真实授权、数据来源、业务时钟、独立环境与历史决策回放待验收 |

**复盘估计（2026-12-20）。** 按研究可行性原型衡量约为 85%–90%，按有限离散优化研究语言衡量约为 55%–65%，按最初的通用 Agent 研究语言目标衡量约为 35%–45%，按工业生产平台衡量约为 15%–25%。四个范围采用不同目标，属于本次工程判断，不能相加、换算为工期或作为发布条件。后续进度以新增的可复核证据和剩余缺口为准。

Table 1-1-2. 九层复盘基准与验收目标。每条 R、Q 需求在本表指定一个主责层，跨层依赖仍须复核。

| 能力层 | 主责需求 | 首次复盘估计 | 逐层目标 | M1 预览 | 正式评分 |
| --- | --- | --- | --- | --- | --- |
| 数学基础与形式语义 | R08、R21、R22、Q01 | 70% | ≥80% | 4/5 | 待核 |
| 类型系统与统一 IR | R01、R02、R03、R20 | 50% | ≥80% | 4/5 | 待核 |
| 优化建模语言 | R04、R23、R25、R28、R29 | 45% | ≥80% | 4/5 | 待核 |
| 算法编程语言 | R05、R06、R11、R32、R42 | 45% | ≥80% | 4/5 | 待核 |
| 数学证明与核验 | R07、R09、R10、R16、R38、R39、R40、R41 | 60% | ≥80% | 4/5 | 待核 |
| 模型变换与算法组件 | R24、R30、R31、R33、R34、R43 | 40% | ≥80% | 4/5 | 待核 |
| Agent 研究与算法发现 | R12、R13、R14、R17、R18 | 25% | ≥80% | 4/5 | 待核 |
| 基准与通用性 | R15、R19、R44、Q02、Q03、Q04、Q05、Q06 | 35% | ≥80% | 4/5 | 待核 |
| 工业决策与生产应用 | R26、R27、R35、R36、R37、R45、Q07 | 20% | ≥80% | 4/5 | 待核 |

首次估计仅用于解释优先级。表中 M1 预览对应 `bcee359`，各层的正例、反例、独立结果和依赖见[逐层证据](../checks/acceptance/evidence/bcee359/layers.json)的 `results.L01` 至 `results.L09`。没有额外迁移证据，不计第 5 分。M2 至 M5 均待核，正式评分须以五格的复核记录为依据。不得用估计值补空、把缺失证据计为零分后求平均，或用单题成绩代替一整层的验收。

**[严格整数界实验](guides/commands.md#259-在切分前核验严格整数界)已完成两份开发输入的同预算对照和独立重放。** 两变量例在根节点证明最优值 13，省去 1 次切分、2 次求解调用。p0033 未增加已证下界，仍差 49。详见[对照结果](#12-已有案例与适用范围)。两题都已参与开发，不计入 P7-04 或真实业务验收。

### 1.2 已有案例与适用范围

**[顺序与嵌套循环](language/proofs.md#10-局部引理与失效范围)。** [表格任务](../examples/tasks/pack-table.json)有三处循环。仅用数值不变量可证 24 条局部蕴含。再由[可达状态](examples/knapsack.md#7-为什么回溯时可以选取物品)导出递推和回溯关系，两条增加前提的命题也通过 Lean 核验。报告同时保留原来两条未证命题。

沿用同一最优契约，专用核验器证明实际重量记录和最终选择满足回溯关系。[反例](../tests/test_knapsack_proof.py)返回正确决策和价值却漏记已用重量，不能签发表格最优回执。[循环定理](../formal/ORProof/KnapsackLoop.lean)另从零表推导递推、容量保持和价值断言。专用核验器核对示例中的 55 次写入、66 个表项和 6 个累计量。[程序证明](../formal/ORProof/TableCorrect.lean)从 28 个块的结构化语义证明容量保持和末尾价值断言，覆盖三个循环及两个条件分支。[源文核验](examples/knapsack.md#6-从提交的源文独立核对定理)另用 Lean 将一类规范拼写与已证语义对应，支持外部原文独立复核。[局部证明](language/proofs.md#101-利用可达状态补足前提)绑定提取程序和完整控制流依赖。局部命题生成仍信任 Python，通用路径覆盖和解释器执行细化仍待核验。

**[单次执行对应](examples/knapsack.md#8-执行正确的程序也可能给出次优解)。** 同一实例和契约下，Lean 重算表格程序的 370 条事件及贪心扫描的 24 条事件。两者执行证明均通过。前者返回最优值 15，后者可行但价值只有 12，最优契约被反驳。扫描使用单循环，复用了循环头归纳和终止性定理。当前保留宿主输入、事件编码和扫描源文翻译的信任假设，未签发解释器全域细化或成本证明。

**[三类修改对照](guides/commands.md#265-重放三类算法修改)。** 调度更换评分后默认决策改变，4 条合法路径的动作与结果对应关系不变，15 条局部引理复用 14 条。[删除最优动作](examples/knapsack.md#9-删去最优动作之后)后仍得到可行解，但价值从 2 降至 1。递归、区间分支与表格算法返回相同背包解，程序证明目标分别生成。区间分支的实例界已闭合。步数来自轨迹计数，复杂度开放。

**[搜索前沿](language/proofs.md#15-搜索前沿与区域证明)。** 在背包最大化和调度最小化上运行[同一程序](../examples/program/boxes.orp)。每题 21 条局部条件通过，另审查 12 个基础定理和 3 个组合定理。背包的 49 条区域记录含 24 次切分、12 次排除、11 次剪枝和 2 次访问。调度有 6 次切分、5 次剪枝和 2 次访问。Lean 逐条核对实例的数值前提。[破坏性测试](../tests/test_frontier.py)覆盖越界、无依据排除或剪枝、访问非单点、错误结束、错误下降量、非法暂停、遗漏取值和伪造界。共同排程的投影记录和原始执行分别重建，篡改或漏掉投影都会被拒绝。区域编码与运行时对应仍待证明。

**[限额队列](examples/knapsack.md#10-预算不足时能保证什么)。** [队列语义](../formal/ORProof/Queue.lean)已在两种方向的实例上核对执行记录、步数、剩余区域覆盖及根界。背包在 100 步预算下于第 95 步暂停，得到可行值 15 和上界 27。5 步时只有上界 30，4 步时无法执行暂停。调度在 25 步预算下只有下界 1，放宽预算后可核对最优值 2。单独测试全域不可行。实例级证据继续保留源文与区域编码的信任前提。

**[队列保持定理](language/proofs.md#161-任意成功轨迹的保持定理)。** 已对任意成功轨迹证明区域标注、覆盖和见证逐步保持，所有改变队列的操作都有秩界。背包的 12 次区域操作引入了含根在内的 15 个标注。两种中途改错但终态仍正确的标注均被拒绝。[净流量任务](../examples/tasks/net-flow.json)改用广度优先和最后一个自由坐标，核对负数域、分数费用及非二元切分，第 81 步以 11 个剩余区域和净成本 $-1/2$ 正常结束。该保持定理本身不证明程序终止。

**[从模型推导区域标注](language/proofs.md#162-从模型推导区域标注)。** [二十件物品](examples/knapsack.md#11-区间证明如何避免枚举全部赋值)共有 1,048,576 种赋值。区间路径核对 41 个标注和 22 次队列操作，证明最优值 209，未使用全域枚举对照。另用 [32,000,016 种赋值的测试](../tests/test_queue.py)核对带符号乘法、分数缩放、整除、约束组合、暂停和不可行出口。篡改费用、约束或仅放宽中间标注均会被拒绝。仍依赖宿主对原始模型的翻译。这些均为开发输入。

**[策略执行与预算保证](language/proofs.md#163-从预算保证反推分支策略)。** 在规定的 Lean 控制流和整数区间模型中，已证明四种选区与选轴组合的最小安全阈值为 9。预算低于 5 步不能到达合法终态。[95 步对照](examples/knapsack.md#12-同一预算下调整暂停阈值)只把阈值从 10 改成 9，可行值从 12 提高到 15，上界仍为 27。两个任务均未证明最优。其他控制流、宿主资源成本与原文到执行的完整细化仍开放。

**[量纲检查](language/mathematics.md#4-统一任务的量纲规则)覆盖问题与契约。** 背包重量和容量的单位不一致时，编译器在容量比较处拒绝。调度的目标标签若由时间误改为质量，即使 Python 端和源声明同时误标，Lean 仍在 `sourceUnits` 处拒绝。可复核[单位回归](../tests/test_dimensions.py)。没有证明外部输入标签的物理真实性。

**[受限核验](guides/commands.md#263-在受限环境中核验实例)只处理获准的合成任务。** [跨平台测试](../tests/test_guarded.py)和[Linux 集成测试](../tests/guarded_linux.py)覆盖两题的实例证明、独立重放、伪造回执、过期、错误来源、超收字段和错误输出。Python 子进程不得改写输入、访问未挂载文件、创建套接字、派生或替换进程。Lean 核验进程不得读取宿主密钥或改写编译对象。背包核验曾报告内存分配失败。改为同步处理后通过，保持 6 GiB 地址空间上限和相同的数学目标。无法据此断定宿主物理内存耗尽。

**[异常停机](detailed-design.md#993-受限实例核验)。** 受限入口在首次 Lean 异常退出时阻止同一状态目录下的后续请求。新增用例模拟退出码 139、超时和管道中断，另用独立进程检查宿主中断、并发、跨任务拒绝和按事件恢复。模拟不制造真实崩溃。宿主指标不能替代进程树总量计费。Windows 转储、强制终止后的遗留目录及独立保管仍待核对。

**[共同排程](guides/commands.md#261-核对共同排程)已接入统一任务入口。** 对每个合成情景检查 1,000 种原分配和 27 个投影点。A、B 各自有 2、1 个可行分配，没有共同解。B、C 各自有 1、3 个可行分配，唯一共同解的费用为 6，变更量为 1。两份报告均通过 Lean 实例核验和独立进程重放。费用与变更量只作记录，未证明业务最优性。

[绑定测试](../tests/test_fixed_binding.py)覆盖条款改名、版本漂移、单位不符、漏掉冗余锁定行和情景替换。[Lean](../formal/ORProof/Delivery.lean)另从订单原文和宿主声明核对每一行、全部投影点的逐情景判断和双向恢复，证明原分配有共同见证或无解。两份 Python 模型同时漏掉冗余锁定行仍被拒绝。可行分配计数由 Python 枚举。条款解释与授权仍需外部核对，未授权发布。

**统一任务的首批四份报告已在独立进程中重放。** [同一编译器](../core/revision.py)装配两种目标方向，两题之间只切换声明、程序、引理和数据。编译、执行、生成义务及 Lean 核验没有按题名分派。已保存原始声明与[修订输入](guides/agent.md#14-用任务声明提交修订)。用[命令指南](guides/commands.md#260-编译修订和重放统一任务)可重新生成对象索引、原文对应、未证目标、独立回执及其摘要。

- **双机调度。** 原评分在三个单位工时下产生 `[0,1,0]`，改评分得到 `[1,0,1]`。两者完工时间都是 2。另保留原评分，只将参照从 2 降到 1，Lean 核对 8 个赋值并确认同一决策由满足变成违反。46 个程序目标仍待核验。
- **背包。** 调换递归式中最大值的两个参数后，决策和实例命题不变。本地复用实例核验，冷重放重验两次。新列序下最优值仍为 15。独立检查 32 个赋值及逆映射，旧决策不可行，恢复后的向量为 `[0,1,0,1,1]`。61 个程序目标仍待核验。
- **证据边界。** [测试](../tests/test_revision.py)覆盖换契约、跨题回执、重复父版本、越权、漏容量、反方向、错误列映射和引理缺前提。[Lean 向量核验器](../formal/ORProof/VectorTask.lean)独立读取问题、数据与契约，核对定型项、所有决策上的求值、最优值、参照与判定。保留旧定型项同时修改源约束、动作量词、参照、数据或方向时均被拒绝。空向量与等价有理数另有正例。列置换仍由 Python 穷举。[可信边界](detailed-design.md#551-从二元向量模型重建实例命题)包括宿主传入、解码、项提取、模块生成、解释执行与单位含义。

**[局部引理增量核验](detailed-design.md#542-统一任务的局部引理)已接入两题。** 下列数字只计本次路径生成器交给 Lean 核对的条件命题，不包括实例最优性、源输入对应或整个程序的正确性。独立重放禁用缓存并逐条比较依赖和结果。

- **双机调度改变同分偏好。** 复用 14 条，重验 1 条，冷重放重验全部 15 条。必须核对新评分下的选择条件。全动作假设下的两条后继路径不依赖评分。
- **背包交换递归最大值的参数。** 复用 24 条，重验 2 条，冷重放重验全部 26 条。修改处的索引和返回契约需要重验。`Best` 与调用它的 `Pack` 均不能沿用旧实现的整体结论。

[反例测试](../tests/test_local_proofs.py)把守卫改成恒假，动作存在性保持未证。改用固定选择器后，评分变化还会使后继路径的原有依据失效。把递归调用改成不前进时，度量严格下降无法证明。引理复用仅限同一会话，未证条件和被反驳的实例判定均重新核验。

**[有界整数固定决策](language/modeling.md#4-有界整数与固定决策)已有首条从输入到 Lean 的对应检查。** [定型项与源求值](../core/semantics.py)、[Lean 语义](../formal/ORProof/Semantics.lean)和[独立重放](../formal/semantics.py)覆盖下列实例。[验收测试](../tests/test_semantics.py)包含主动绕过 Python 差分、让候选和证明共同漏行、用可行性替换最优性等负例。字节传入、解码、项提取及模块构造仍需信任，程序细化和实际采用保持开放。

- [整数生产](../examples/semantics/production.json)的 121 个点中有 91 个可行，最优点 $(5,0)$ 的费用为 15。[增加需求 12](../examples/semantics/expanded.json)后有 80 个可行点，最优点变为 $(6,0)$，费用为 18。旧点失效，旧界单独重证。
- [背包](../examples/semantics/knapsack.json)的 32 个点中有 14 个可行，最大值为 15。
- [B14 投影](../library/allocation/fixed.py)核对每情景 1000 种分配，Lean 在 27 个候选点上核验 A、B 无共同解及 B、C 的共同见证。计数来自差分检查，审批与时效另验。

**[MIPLIB 3.0 的 p0033](guides/commands.md#250-核对有界整数-mps-输入)已核对全部约束和给定解。** 本次登记 1 个外部样本，成功解析 1 个，不支持 0 个，未对整套题库计分。按[登记文件](../examples/miplib/p0033.json)核对压缩包和原文后，Python 和 Lean 分别读出 33 个二元变量、16 条约束、98 个非零约束系数。保留了无非零系数的 `ZBESTROW`。Z3 提供候选点，Lean 证明该点可行且费用为 3089。重放得到相同回执。未证明该值最优，也未证明解码器正确。

[负例](../tests/test_mps.py)包括反转目标、改变常数、放宽变量界、修改系数、删除冗余行、错误费用与越界点。即使给定点的费用与可行性都没变，模型发生变化也必须拒绝。小型自建模型另测最大化、负下界、等式拆分和非零目标常数。

**[非穷举的仿射变换](guides/commands.md#251-在-mps-模型间传递界并恢复原解)已在同一个 p0033 输入上核对目标界和恢复点。** 反转 33 个变量的顺序，对每个二元坐标取补，将原最小化改为最大化。变换满足 $f_P(x)=7276-f_Q(y)$。目标可行值为 4187，目标上界为 4755。回到原问题得到可行费用 3089、下界 2521、绝对差 568。这里的差是证据留下的区间宽度，不能据此断言仍有 568 的改进空间。

[给定的证据](../examples/miplib/p0033-map.json)来自目标模型的 Z3 求解，包含点和 16 个有理乘子。统一分母为 4600。Lean 核验加权松弛量和变量区间，得到归一化目标下界 $-21874970/4600$，取整为 $-4755$。[自建的最大化用例](../tests/test_symbolic_map.py)另验证比例 2、目标常数 7、原上界 23 及达到该界的原解。只提交乘子时保留界，删去冗余行时也不给出通用恢复结论。

**[保证驱动的整数分支](guides/commands.md#252-按原目标选择整数分支)把 p0033 的已证区间从 $[2521,3089]$ 收紧到 $[2551,3089]$。** 这次研究希望证明原下界至少为 2600，换算后需证明目标上界至多为 4676。探索过首层的 33 个二元分支后，选用[两步请求](../examples/miplib/p0033-branch.json)展示改善与停滞。它是开发样例，未参与独立评测。

在 `y22` 上分支后，两侧归一化下界为 $-4725$ 和 $-4718$。合成后传回原下界 $7276-4725=2551$。在左侧继续按 `y1` 分支，两个子界均为 $-4725$。第二次分支没有提高全域界。两次预算已用完，`LL`、`LR`、`R` 仍待证明。未达到 2600，也未证明最优性。

[完整回执](../examples/miplib/p0033-tree.json)的 70 项声明通过 Lean 核验。一次本机运行的搜索及算术核对约 0.55 秒，Lean 核验约 18.10 秒。无求解器重放时分别约 0.04 秒和 17.67 秒。计时不含前期选点探索，不能用于推断一般性能。另一个[最大化小模型](../tests/test_branch_bound.py)要求原上界至多为 14。整数门槛为 3，两个分支使原上界从 19 降到 13，达到原可行值并合成最优性。

**[情景增补循环](detailed-design.md#69-可证明的情景增补循环)已通过有限求解器与全部合法选择的 Lean 证明。** [验收测试](../tests/test_separation.py)覆盖多种动作、最大化上界、成本冲突、提前停止、越权与伪造轨迹。下表只统计 Python 搜索阶段逐行判定次数，包含对候选点的全情景核对。对照列为直接展开时每个点检查每行一次的次数。两列均不含 Lean 重放、输入转换及独立差分的成本。

Table 1-2-1. 相同宿主输入上的情景增补与全展开。

| 任务 | 受限求解次数 | 修订次数 | 搜索行检查 | 全展开行检查 | 宿主结论 |
| --- | --- | --- | --- | --- | --- |
| 需求 10 和 12 | 2 | 1 | 216 | 242 | 最优值 18，若另设上限 15 则冲突 |
| B14 的 A、B | 2 | 1 | 124 | 216 | 无共同决策 |
| B14 的 B、C | 1 | 0 | 116 | 216 | 首轮见证即可共用 |

另一个单变量用例允许从两条违反规则中任选一条。先加入较强约束用两轮求解，按声明顺序用三轮。这验证了选择空间，未评价一般性能收益。

**[仿射模型变换](detailed-design.md#34-有界整数模型的仿射重构)已在固定决策子集接通界回传和原解恢复。** 对同一宿主，精确路线有 80 个原可行点和 80 个目标可行点。最大化端的 12 经换算得到原最小化费用 18。删去需求 12 的路线只能回传下界 15，Lean 单独核验其候选不能恢复为原解。[测试](../tests/test_fixed_map.py)还覆盖非单位比例、反方向上界、一解多编码、不可行传递、漏常数、分数舍入失败和外部记录重放。

[已有分配重构](../tests/test_reformulation.py)保留 B04 最小费用流与 B14 的字典序对照。`repair2` 增加固定开班费后，费用与变动件数从 $(14,2)$ 变为 $(19,2)$，旧作用域下的费用证明失效。此例使用专门的开班分支及重构证据。通用仿射入口仍限单目标，实例核验包含有限枚举。

**[程序路径义务](guides/commands.md#243-程序草稿与路径证明)已覆盖离线标量整数单循环。** [五个程序的测试](../tests/test_obligations.py)用同一任务对照增量与冷启动结果。修改评分保留 9 个已验证目标和全路径定理，收紧守卫只保留 4 个。漏写分支时，默认选择连续两次加一能通过，合法动作加二使度量保持原值。[Lean 定理](../formal/ORProof/Paths.lean)覆盖生成为路径树的所有合法后继，Python 翻译与运行时细化尚未证明。

**[保证驱动的比例搜索](guides/commands.md#244-从比例保证反推程序和证明)已在两类实例接通。** [验收测试](../tests/test_gap.py)分别核对三条改进路线、失败开销、撤销、取整和重放。下表统计默认搜索中的代表性结果。程序步数来自解释器，界的计算和 Lean 核验另计。

Table 1-2-2. 两倍保证下的费用、下界与执行开销。

| 任务与改动 | 可行费用 | 全域下界 | 程序步数 | 两倍保证 |
| --- | --- | --- | --- | --- |
| 容量原程序 | 120 | 50 | 5 | 当前证据不足 |
| 容量只改程序 | 100 | 50 | 91 | 通过 |
| 容量只补需求 11 的证据 | 120 | 55 | 5 | 当前证据不足 |
| 容量只补需求 12 的证据 | 120 | 60 | 5 | 通过 |
| 容量补需求 11 的证据并改程序 | 110 | 55 | 93 | 通过 |
| 容量补需求 12 的证据并改程序 | 120 | 60 | 95 | 通过，程序未降低费用 |
| 加权覆盖原程序 | 12 | 5 | 5 | 当前证据不足 |
| 加权覆盖只改程序 | 5 | 5 | 14 | 通过 |

容量例执行 4 次，计算 3 个界，共枚举 75 个点。加权覆盖执行 3 次，计算 2 个界，共枚举 16 个点。加强证明有时足以保留成本更低的原程序执行路径。结果限于给定输入和目标，未验证对其他规模有性能收益。[扫描定理](../formal/ORProof/Gap.lean)量化任意投影候选列表。程序到列表的对应与实际执行仍依赖 Python。

**[比例研究会话](guides/agent.md#8-中断恢复与累计预算)已完成两类任务的跨进程验收。** [对照测试](../tests/test_gap_session.py)先检查原方案并执行一条新增规则，共用 4 次尝试。容量例恢复后再用 9 次，覆盖例再用 5 次。最终报告与各自连续运行的完整报告相同，各段新增工作之和也与连续执行一致。启动时重新核对 4 次尝试，开销另列。超时测试模拟 Lean 中断，验证有限搜索成功不能替代证明，重试只计一次检查。当前恢复边界为已提交的命令。

**[算法和证明对照](guides/commands.md#246-比较算法和证明成本)中，结构编辑增加了达标程序数，两题的最低费用均与仅调参相同。** 两个任务各跑三组算法，每组含完整配置和三项单独关闭的配置。共 24 次独立核验，无超时。每次最多 64 次规则尝试、120 秒、单进程 4 GiB。原始两倍保证、输入和执行预算保持不变。下表只列完整配置，每对数值依次为容量题和覆盖题。

Table 1-2-3. 达标结果与整个搜索期间的解释器工作量。

| 组别 | 达标题数 | 不同达标程序数 | 达标证书数 | 最低达标费用 | 搜索执行步数 |
| --- | --- | --- | --- | --- | --- |
| 原程序 | 1/2 | 1、0 | 1、0 | 120、未达标 | 5、5 |
| 仅调参数 | 2/2 | 2、1 | 2、1 | 60、5 | 24、15 |
| 允许结构编辑 | 2/2 | 5、3 | 5、4 | 60、5 | 309、50 |

容量题的原程序靠下界从 50 提至 60 获得证明，费用仍为 120。停用情景增补后原程序在两题上均无证书。调参与结构两组最终选中的程序各执行 5 步。两者差异主要发生在寻找和核验程序的过程中。

**这两题没有给结构编辑留下继续降低费用的空间。** 实验后另行穷举容量题的 25 个点和覆盖题的 8 个点。容量题要求 $x\geq12$，最低费用为 $5\times12=60$。覆盖题选择中间点费用为 5，不选时必须同时选择两个端点，费用为 12。因此覆盖题原程序的费用 $12>2\times5$，确实违反两倍保证。这个判断来自单独的最优值核对。单次上下界比较失败本身不能证明违约。

结构组关闭检索后，达标程序合计从 8 个降至 4 个，最佳费用不变。关闭跨路线证明复用后，枚举点从 75、16 增至 275、56，审计声明从 58、44 增至 84、60，最佳费用仍相同。两道公开小例只能检验对照流程和成本归因。尚需验证跨规模表现和独立选题。

**[自动重构对照](guides/commands.md#247-比较自动重构与直接求界)在两题的三组程序中均保持了原保证判断。** 每题每组分别开启和关闭自动重构。原题、候选程序、情景和预算不变。下表按一个程序组计算。各组复用相同的下界，额外声明数是 Lean 审计清单长度之差。

Table 1-2-4. 每组程序计算全部下界的枚举与核验工作。

| 任务 | 直接枚举点 | 重构求解点 | 往返核对点 | 原题复算点 | 传递检查计数 | 额外声明 |
| --- | --- | --- | --- | --- | --- | --- |
| 容量 | 75 | 42 | 75 | 75 | 159 | 27 |
| 覆盖 | 16 | 16 | 16 | 16 | 48 | 19 |

容量题的初始情景只要求 $x\geq10$。反向坐标为 $z=24-x$。目标模型的最优费用为 $-14$，回传费用为 $5\times(-14)+120=50$。恢复点 $x=10$ 违反原题的需求 12，因此只能使用其下界。三个下界子问题总计少枚举 33 个点，但回传、原题复算与证明均增加开销。覆盖题没有缩小枚举范围。首轮与完整重放的 6 对结果逐项一致。两轮中每对开启重构的总耗时均更长。测试期间另有回归任务在运行，耗时只作本机观测，不用于估算稳定的性能差距。

**[B14 合成决策重放](examples/production.md#4-按事件重放一次产能变化)完成 42 条事件的连续与分段对照。** 第 17 条后换进程恢复，最终检查点、逐条结果和 Lean 回执均与连续执行相同。另在首条之前、每条之后共 43 个边界重建 SQLite 会话，逐项比对事件前缀和恢复后的完整宿主报告，全部一致。共模拟采用 3 次，续用 2 次，超时转人工 2 次。两次重复到达分别未重复采用和未重复记账。迟到的产能报告重新检查一份历史方案，未改写当时的结果。

[拒绝测试](../tests/test_dispatch.py)覆盖未来信息、降级目标、缺少审批、超时、跨任务回退、历史解失效、并发写入和日志篡改。Lean 独立核对模拟采用与续用所需的时间条件、任务、参考历史、授权和完整评分。角色来源、时钟、费用流求解与原题检查依赖合成宿主。没有接入真实发布系统。

**[分级实验](guides/commands.md#249-多种子分级规模实验)覆盖 9 个不同的合成实例，162 次运行中 135 次在时限内达标。** [计划](../examples/portfolio/repeated.json)按三档规模、三个种子、三次重复和六种配置配对。每次限时 2.5 秒，质量容差为编码目标最优值的 $4.7\%$。小档 9 对穷举与费用流的两级最优值全部一致。[完整报告](../examples/portfolio/repeated-results.json)保留所有运行。27 次超时均有已核验的可行解，仍计入未达标分母。

Table 1-2-5. 各档及时达标次数与首次可行时间中位数。每格分母为 9 次运行，括号内单位为毫秒。

| 配置 | 4 单、3 个资源 | 12 单、4 个资源 | 30 单、6 个资源 |
| --- | --- | --- | --- |
| 直接求解 | 9（233.8） | 0（240.0） | 0（256.6） |
| 费用流 | 9（249.8） | 9（323.5） | 9（992.4） |
| 协同 | 9（233.1） | 9（246.3） | 9（272.2） |
| 关闭检索 | 9（238.3） | 9（252.4） | 9（266.1） |
| 关闭重构 | 9（239.7） | 6（245.8） | 3（270.2） |
| 关闭复用 | 9（231.4） | 9（251.5） | 9（263.4） |

费用流 27 次均证得最优。协同策略 12 次证得最优，另 15 次凭质量界提前停止。两者的费用均相同，但协同策略在 3 个实例上增加计划变动，共 9 次退化。大档种子 507 的费用同为 411，变动从 11 件增至 23 件。采用时若要求稳定性，需单独限制变动件数。大档首次可行较早，总耗时中位数仍为 1030.1 毫秒，费用流为 1026.6 毫秒。

关闭重构后少了 9 次及时达标。跳过检索并直接调用已知适配器，或关闭证明复用并重验历史证据，均未改变这批样本的达标数和两级目标。试跑发现重验时重复构建网络，已修正核验回调并按相同计划全部重跑。以上仅为单机合成样本结果，不能推断跨环境收益或生产效果。

**[分支增量核验](guides/commands.md#253-增量核验整数分支)在 p0033 的四次修订中均得到与完整重验一致的回执。** [输入](../examples/miplib/p0033-review.jsonl)固定根模型和给定点，直接提交左右乘子。第二次故意把根节点右侧乘子清零，旧下界 2551 失效。后续两次沿用这份较弱证据，均只证明到 2521。

Table 1-2-6. 同一会话逐次变更后的核验开销。声明数按本次重验数与总数列出，时间单位为秒。

| 变更 | 重验声明 | 会话核验 | 完整重验 | 原下界 |
| --- | --- | --- | --- | --- |
| 首次核验 | 70 / 70 | 17.45 | 17.44 | 2551 |
| 右侧乘子清零 | 12 / 70 | 2.35 | 17.02 | 2521 |
| 要求下界从 2600 改为 2580 | 5 / 70 | 1.82 | 17.07 | 2521 |
| 另验四个子界的向上取整 | 23 / 74 | 3.60 | 17.22 | 2521 |

会话核验计入依赖检查、临时模块读写及 Lean 调用。完整重验使用同一候选和独立生成的完整证明。表中不含输入和库准备时间。开启对照时两次核验都要执行。这是单机单次观测，不能据此推断其他模型的加速比。新的进程只读取候选与回执，不接收外部编译模块。

**[固定契约下的分支修复](guides/commands.md#254-按权限修复分支证明)已在两个模型上运行。** 两变量最大化模型要求上界 14，修复左侧乘子后上界从 19 降至 13，与给定可行值一致。p0033 只允许调整右侧乘子。空向量被拒绝后，使用已知的 16 个乘子恢复下界 2551，独立复验一致，离要求的下界 2600 仍差 49。撤销后恢复到 2521，再启动时待证叶节点与零余额均保持不变。此例复用了已知候选，未评价自动选择分支的能力。

**[自主分支搜索对照](guides/commands.md#255-比较自主分支搜索)从空树开始。** 每组最多 7 次尝试、2 次切分，每次求乘子限 5000 毫秒。两变量模型在第一步后退出，再从同一检查点恢复。两题均已在独立日志重放，重放中没有调用求解器。实验样本均已用于开发，不能当作盲测。

Table 1-2-7. 同预算下的搜索结果。费用界以原问题为准，调用次数不含证明复验，时间为本机记录的尝试内 Lean 秒数。

| 原保证 | 选择规则 | 初始界 | 最终界 | 求解调用 | 未证叶节点 | Lean 秒数 |
| --- | --- | --- | --- | --- | --- | --- |
| 最大化上界 14 | 固定顺序 | 19 | 19 | 2 | 2 | 16.56 |
| 最大化上界 14 | 分数坐标优先 | 19 | 13 | 2 | 0 | 13.10 |
| p0033 下界 2600 | 固定顺序 | 2521 | 2521 | 4 | 2 | 28.21 |
| p0033 下界 2600 | 分数坐标优先 | 2521 | 2521 | 4 | 2 | 35.63 |

两变量模型中，根乘子给出松弛点 $(2,1/2)$。第二个变量的目标系数为零，切分它并分别修复两侧乘子后，原上界 13 与可行值相等。p0033 两组都按第 0、1 列切分，各有两次修复因乘子未变被拒绝。已证下界距要求还差 79，距当前可行值还差 568。第 2.52 节用探索后选定的分支得到 2551，本轮两组均未读入那棵树。单次时间不用于策略优劣判定。

**[第三组局部坐标策略](guides/commands.md#256-从局部取等条件选择分支)在 p0033 上独立得到下界 2551。** 原两组均为 2521。三组使用相同初始证据、权限和限额，各调用求解器 4 次。新组在 33 个变量中由 20 条独立取等条件固定了 13 个坐标。两个分数为 $74/115$ 和 $45/46$，前者距离最近整数更远，故先切分第 22 列。重新求出两侧乘子后，下界提高 30。再切分左侧的第 17 列没有进一步改善。仍有两个未证区间，距离目标下界 2600 差 49，距离可行费用 3089 差 538。

两变量最大化例在首轮切分后退出再恢复，仍以 2 次求解得到最优值 13。p0033 新组记录到的尝试内分支证明核验为 32.68 秒，另有两次坐标条件核验共 7.82 秒。新增条件核验含构建和模块审计，均为单机单次观测。开发者已见过这两题及原对照结果。此次改善是同一契约下对界证明的改进，未改善给定可行解，也不能推断对其他实例普遍有效。原实验的 Lean 证明以整数松弛向量为前提，向量与模型的对应由 Python 复算。

**[独立重放](guides/commands.md#257-核验叶节点与坐标证明)已将三次切分的条件证明接到 Lean 中的叶节点。** 两变量例在根节点核验了 2 个坐标，切分列为 $y_1=1/2$。p0033 在根节点和修复乘子后的左子节点各核验了 13 个坐标，分别依据 $y_{22}=74/115$ 和 $y_{17}=39/40$ 切分。三份证明分别审计了 83、116 和 125 个声明，包含重复使用的通用定理。两份报告重放均未调用求解器。原三组登记、费用界和计时保持不变。

[破坏性测试](../tests/test_face_link.py)绕过 Python 的候选预检，Lean 拒绝了 11 种错误，包括调换行、反转费用方向、改动端点、借用兄弟节点的乘子和误用取整界。结论仅排除本叶整数点达到未取整界，不能据此剪掉整个叶节点。原文和日志的绑定、输入解码与模块生成仍需信任。松弛界可达性、策略效果、实际程序与模型的一致性及发布授权仍需分别检查。

**[分支方法库](../library/branch_methods.json)已在两份开发输入上复用。** [同一检索过程](guides/commands.md#258-检索研究方法与追踪撤销影响)通过三次分数坐标选择生成六个子目标。两变量例需要变换后的下界 3，p0033 需要变换后的上界 4676。六条策略轨迹合计 34 次尝试，均保留在结果中，重放没有调用求解器。两变量例中两种按分数选择的策略达标。p0033 三组均未达标。取等策略的下界比两组对照高 30，来自原实验的切分和乘子修复。此次检索重现了原选择，不能单独归功于目录检索。

[撤销测试](../tests/test_branch_methods.py)检查方法无权自行签发证明，撤销定理会阻止依赖方法继续生成，改动一侧来源时保留无关实例。在原报告上模拟移除两变量模型的第一行后，唯一实例和两个子目标均失效。将 p0033 左子节点乘子替换为根乘子后，左侧实例及其子目标失效，根实例保留。变更分析只定位失效范围，不能直接把旧结论用于新模型。实时接口已测试两变量例的首次切分，完整实验用历史轨迹核验。

P1 至 P6 登记了 38 个工作包。P7-01 至 P7-03 已有[覆盖问题的程序族定理和有条件的舍入证明](legacy/p7-public/p7.md)，精确搜索仍限于有限验证。P7-04 有公开迁移记录，独立未见任务和 I1 的真实业务验收仍开放。

Table 1-2-8. 旧实验保留的回归价值和结论边界。

| 依据 | 已经检查 | 仍需区分 |
| --- | --- | --- |
| [公开调度](legacy/p7-public/benchmarks.md) | 原始 52 次执行已重放，六题开发集与六题公开留出分列 | 样本结果与任意规模族保证 |
| [容量选址](legacy/p7-public/facility.md) | `cap41` 两档预算的原整数模型结论与 40 个不同叶子 | Lean 定义与原始文件的对应 |
| [固定预算对照](legacy/p7-public/facility-selection.md) | 九个费用变体的三种策略均获两倍界，均未证明最优 | 费用变体与独立网络 |
| [跨网络实验](legacy/README.md#8-公开选址实验的收尾记录) | 五个公开实例上均未用所得证据关闭两倍保证 | 未证得与可重放的真实违例 |

第 2、3 节的每行使用[需求规格](requirements.md)的编号。检查器同时读取[详细设计第 10 节](detailed-design.md)的责任映射和[开发计划第 5 节](implementation-plan.md)的工作包映射。使用下面的命令查询单项、核对当前基线或运行完整回归。

```powershell
python -B -m checks.trace --show R14
python -B -m checks.trace --require-current
python -B -m checks.regression
```

`案例核验` 表示列出的有限范围已有正例或反例。`部分` 表示已有相关实现，验收行为仍有缺口。`待实施` 表示缺少该项独立验收。三种状态均不代表整条需求或整个阶段正式关闭。Lean 栏列举可定位的静态声明。横线表示本表没有指定静态声明，动态生成的定理及公理审计以对应测试的实际重放为准。

**先核验整数性，存在改进空间时才值得尝试额外证明。** 第四组继承第三组已冻结的原目标、权限和上限。每题至多 7 次尝试、2 次切分，求解设置为 5000 毫秒。新旧报告分别在独立会话重放，重放期间均未调用求解器。时间与运行时调用数来自原始观测。

Table 1-2-9. 第三组取等切分与第四组严格整数界对照。每格依次列旧组和新组，最右列只计新组严格界证明的生成与核验。

| 开发输入 | 原单位终界 | 尝试 | 切分 | 求解调用 | 新增核验耗时 |
| --- | --- | --- | --- | --- | --- |
| 两变量最大化 | 上界 13 → 13 | 4 → 1 | 1 → 0 | 2 → 0 | 9.002 秒 |
| p0033 最小化 | 下界 2551 → 2551 | 7 → 7 | 2 → 2 | 4 → 4 | 48.533 秒 |

两变量例中 $R/K=4/2$。排除取等让归一化下界从 2 提高到 3，原目标上界从 19 降到 13，达到可行见证。新旧最终界相同。p0033 中的 $-21874970/4600$ 与 $-945100/200$ 均非整数，严格化没有增益。原下界从 2521 升至 2551 来自切分和乘子修复。不能用切分减少推断总耗时缩短。详细推导见[证明设计](detailed-design.md#685-切分前加强严格整数界)。

[回归测试](../tests/test_strict_bound.py)覆盖带符号的取整、重复加强、弱兄弟节点、最大化换向、伪造结论和分段恢复。两份报告的标识及复核方法见[基线与重放](legacy/README.md#30-严格整数界基线)。

### 1.3 七类扩展的现状

Table 1-3-1. 已有可复用基础及尚未覆盖的范围。

| 方向 | 已有基础 | 尚不能据此宣称 |
| --- | --- | --- |
| 非线性优化 | 四次多项式在有理点的值、导数及反驳全局最优的比较点 | 通用实数非线性建模和全局最优证明 |
| 凸优化 | 一元二次项的曲率符号与可行区间 | 一般凸性检查、二次优化与迭代收敛证明 |
| 随机优化 | 有限情景、概率总质量和固定策略的精确期望 | 分布上的期望保证与一般多阶段补救策略 |
| 在线优化 | 有限历史的可见前缀、行动时点与最坏情景 | 任意历史的非预见性和一般竞争比保证 |
| 多目标优化 | 有限确定性策略集上的非支配点和前沿完整性 | 通用向量优化执行或完整 Pareto 前沿证明 |
| 动态规划 | [背包递推与回溯](examples/knapsack.md)、有限表的逐层递推与动作恢复 | 跨问题的状态充分性、递推生成和策略恢复 |
| 大规模分解 | 选址的子问题覆盖、共享容量、原解恢复及费用核对 | 通用分解器、定价完备性、并行正确性与规模收益 |

[分方向计划](implementation-plan.md#67-七类扩展怎样进入路线)列出所需能力与首项验收。[最小设计例](detailed-design.md#74-跨领域的最小验收例)已有[七组输入](../examples/scopes/)和[回归测试](../tests/test_scopes.py)。[检查命令](guides/commands.md#262-检查七类扩展的语义)只核对给定模型与候选，未编译通用算法，形式证明和跨问题迁移仍开放。

## 2. 功能需求

### 2.1 语言、程序与证据

Table 2-1-1. 语言、程序与证据的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R01 | 问题族与绑定 | 案例核验 | [problem](../core/problem/__init__.py) | [immutable_multi_binding](../tests/test_problem.py)、[bad_inputs](../tests/test_problem.py) | - | 扩展到新输入域时重验形状和身份 |
| R02 | 数学表达式 | 部分 | [terms.py](../core/math/terms.py) | [index_and_short_circuit](../tests/test_math.py)、[knapsack](../tests/differential/test_replay.py) | - | 补齐一般有限集合、映射和量词的定义域义务 |
| R03 | 独立宿主契约 | 部分 | [spec.py](../core/contracts/spec.py) | [cannot_change_host](../tests/test_contracts.py)、[finite_preconditions](../tests/test_contracts.py)、[refuse_upgrade](../tests/test_semantics.py) | - | 一般程序前提仍需证明覆盖宿主输入域 |
| R04 | 保证和参照语义 | 部分 | [check.py](../core/contracts/check.py) | [zero_and_negative](../tests/test_contracts.py)、[nonworse_is_pointwise](../tests/test_contracts.py)、[neighborhood_changes](../tests/test_contracts.py) | [ratio_of_lower](../formal/ORProof/Optimization.lean) | 补齐不同目标域与停止规则的组合验收 |
| R05 | 命令式算法 | 部分 | [lower.py](../core/program/lower.py)、[path_goals.py](../formal/path_goals.py)、[local_goals.py](../formal/local_goals.py)、[knapsack.py](../library/knapsack.py) | [recursive_exact_knapsack](../tests/test_program.py)、[mutual_rank_checked_on_each_edge](../tests/test_program.py)、[fallback_parallel_update_and_early_exit](../tests/test_obligations.py)、[sequential_and_nested_cutpoints_and_independent_ranks](../tests/test_loop_frames.py)、[choice_and_vector_write_cannot_retain_initial_values](../tests/test_loop_frames.py)、[wrong_accumulator_with_correct_point_and_value](../tests/test_knapsack_proof.py) | [optimal](../formal/ORProof/Knapsack.lean)、[total](../formal/ORProof/Paths.lean)、[backtrackStep](../formal/ORProof/Knapsack.lean)、[backtrackOptimal](../formal/ORProof/Knapsack.lean)、[backwardPreserves](../formal/ORProof/KnapsackLoop.lean)、[runOptimal](../formal/ORProof/KnapsackLoop.lean)、[correct](../formal/ORProof/TableCorrect.lean)、[corresponds](../formal/ORProof/TableSource.lean) | 一般递归和嵌套循环仍需族级终止证明 |
| R06 | 允许动作与选择器 | 案例核验 | [runtime.py](../core/program/runtime.py)、[draft.py](../core/program/draft.py) | [choice_quantifiers_fallback_and_frontier](../tests/test_program.py)、[scalar_checked_export_and_changed_selector](../tests/test_refinement.py)、[order_changes_default_but_not_all_paths](../tests/test_obligations.py) | [selectSpec](../formal/ORProof/Refinement.lean)、[selector](../formal/ORProof/Paths.lean) | 执行细化覆盖指定选择器 |
| R07 | 开放目标与定位 | 部分 | [lower.py](../core/program/lower.py)、[obligations.py](../frontends/obligations.py) | [hole_blocks_only_reached_path](../tests/test_program.py)、[reject_zero_step_missing_action_and_wrong_exit](../tests/test_loop_kernel.py)、[omitted_branch_default_success_is_insufficient](../tests/test_obligations.py)、[row_major_address_requires_a_valid_row_and_column](../tests/test_loop_frames.py)、[sums_guard_bound_access_even_when_equality_is_reflexive](../tests/test_loop_frames.py)、[table_task_proves_local_bounds_but_keeps_missing_recurrence_open](../tests/test_loop_frames.py) | [wp](../formal/ORProof/Paths.lean) | 跨过程局部缺口的独立重验待补 |
| R08 | 参数化程序证明 | 案例核验 | [loops.py](../formal/loops.py)、[vector.py](../formal/vector.py) | [universal_optimality_with_all_choices](../tests/test_loop_kernel.py)、[universal_and_edge_executions](../tests/test_move_first.py)、[generated_loop_and_scope](../tests/test_vector_loop.py)、[renaming_and_total_unused_bindings_preserve_goals](../tests/test_vector_loop.py)、[rational_parallel_writes_and_conditional_readback](../tests/test_vector_loop.py) | [sound](../formal/ORProof/Loop.lean) | 证明规则支持选定的程序片段 |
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
| R17 | 结构化反馈 | 案例核验 | [agent.py](../frontends/agent.py)、[inspection.py](../core/synthesis/inspection.py)、[feedback.py](../core/feedback.py)、[synthesize.py](../frontends/synthesize.py)、[frontends/gap.py](../frontends/gap.py)、[gap_session.py](../frontends/gap_session.py)、[branch_agent.py](../frontends/branch_agent.py) | [hole_blocks_only_reached_path](../tests/test_program.py)、[forged_checkpoint_and_changed_host](../tests/test_synthesis.py)、[repair_from_patch_pointer](../tests/test_agent.py)、[second_domain_json_lines](../tests/test_agent.py)、[local_rank_failure_has_trace_context_and_blocked_parent](../tests/test_repair.py)、[json_only_repair_split_run](../tests/test_repair.py)、[agent_alternative](../tests/test_separation.py)、[budget_missing_premises_and_exhaustion](../tests/test_gap.py)、[two_hosts_cross_process_match_uninterrupted](../tests/test_gap_session.py)、[json_repair_check_undo_restart](../tests/test_branch_agent.py)、[p0033_fixed_lower_goal](../tests/test_branch_agent.py) | [targets](../formal/ORProof/Gap.lean) | 已用结构化消息修复循环递减失败和分支行乘子错误，其他失败类型仍需单独验证 |
| R18 | 权限与修订 | 案例核验 | [patches.py](../core/synthesis/patches.py)、[agent.py](../core/agent.py)、[journal.py](../core/journal.py)、[core/synthesis/gap.py](../core/synthesis/gap.py)、[verified_journal.py](../core/verified_journal.py)、[branch_policy.py](../core/synthesis/branch_policy.py) | [locked_sites_local_writes_and_types](../tests/test_synthesis.py)、[seed_and_independent_revision](../tests/test_synthesis.py)、[permission_and_scope_failures_are_atomic](../tests/test_agent.py)、[conflict_after_undo_and_concurrent_apply](../tests/test_agent.py)、[branch_history_and_detached_snapshots](../tests/test_agent.py)、[helper_cannot_expand_caller_reads](../tests/test_agent.py)、[cross_process_replay_runs_checker](../tests/test_recheck.py)、[restore_replays_lean_and_withholds_unavailable_proof](../tests/test_recheck.py)、[authority](../tests/test_separation.py)、[untrusted_scope_ratio_and_parent](../tests/test_gap.py)、[cross_host_policy_and_writer](../tests/test_gap_session.py)、[locked_contract_stale_and_interruption](../tests/test_branch_agent.py)、[splits_are_charged_and_recovery_never_solves](../tests/test_branch_agent.py)、[weaker_certificate_preserves_active_bound](../tests/test_branch_agent.py) | - | 撤销不退回已用额度，文件保管和外部检查点仍依赖宿主 |
| R19 | 冻结核心扩展 | 部分 | [program.py](../frontends/program.py)、[vector.py](../formal/vector.py)、[search.py](../core/program/search.py)、[runtime.py](../core/program/runtime.py) | [exact_and_matching_all_graphs_against_frozen_oracle](../tests/test_p7_unweighted.py)、[bad_guard_repeats_edge_and_breaks_rank](../tests/test_p7_unweighted.py)、[mathematical_step_missing_endpoint_fails_lean](../tests/test_p7_unweighted.py)、[search_preferred_runs_with_universal_proofs](../tests/test_p7_unweighted.py)、[wrong_update_or_stronger_bound_cannot_use_matching_rules](../tests/test_p7_unweighted.py)、[min_to_max_breaks_balance_and_generated_theorem](../tests/test_p7_weighted.py) | [sound](../formal/ORProof/Loop.lean) | [精确法](../examples/p7/cover/exact.orp)与[匹配法](../examples/p7/cover/matching.orp)共用[模型](../examples/p7/cover/model.json)。[连接引理](../library/p7/Link.lean)在第二轮冻结后核验，仍需未见问题验收 |
| R20 | 旧版兼容 | 案例核验 | [orproof.py](../legacy/orproof.py) | [fixtures](../tests/compat/test_legacy.py)、[legacy_malformed_nodes_are_not_repaired](../tests/test_regions.py) | - | 保留双入口和既有证书的原适用域 |

### 2.3 数学结构、建模与知识库

Table 2-3-1. 数学结构、建模与知识库的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R21 | 用户数学结构 | 案例核验 | [structure.py](../core/math/structure.py)、[structures.py](../formal/structures.py) | [uninterpreted_law_not_needed_for_execution](../tests/test_structures.py)、[law_failure_and_replay](../tests/test_structures.py) | - | 已覆盖有限结构及受支持的定理实例 |
| R22 | 可信核验边界 | 部分 | [kernel.py](../formal/kernel.py)、[receipts.py](../formal/receipts.py) | [missing_goal_cycles_false_verdict_and_scope](../tests/test_loop_kernel.py)、[mutated_semantics_fail_in_lean](../tests/test_move_first.py)、[cli_replays_host_source_not_cached_result](../tests/test_vector_loop.py)、[score_edit_keeps_preservation_but_invalidates_saved_scope](../tests/test_p7_unweighted.py) | [audit](../formal/ORProof/Audit.lean) | Lean 已接入，Mathlib 完整依赖和翻译正确性待核验 |
| R23 | 变换与恢复 | 案例核验 | [lift.py](../core/transforms/lift.py) | [lean_rejects_changed_decision_price_data_and_bound](../tests/test_p7_shipping.py)、[lean_rejects_swapped_branch_or_false_aggregate](../tests/test_p7_branch_cover.py)、[lean_rejects_false_fee_rate_decision_or_bound](../tests/test_p7_opening.py)、[coverage_missing_child_or_falsified_price](../tests/test_p7_facility.py)、[remove_nonzero_upper_price_and_recheck](../tests/test_p7_rounding.py)、[threshold_or_observed_answer_cannot_be_substituted](../tests/test_p7_rounding.py)、[affine_loss_keeps_both_offsets](../tests/test_transform.py)、[only_one_way_no_equivalence_or_invented_point](../tests/test_transform.py) | [recoveryTrans](../formal/ORProof/Transform.lean) | 仅在已检查的映射和损失条件内有效 |
| R24 | 联合搜索 | 案例核验 | [research.py](../core/synthesis/research.py)、[cover_research.py](../library/cover_research.py)、[relaxation.py](../formal/relaxation.py)、[formal/gap.py](../formal/gap.py) | [two_original_proofs](../tests/test_research.py)、[withdrawal_rechecks_original](../tests/test_research.py)、[lean_rejects_stronger_ratio](../tests/test_research.py)、[frozen_weighted_program_and_conditional_rounding](../tests/test_p7_weighted.py)、[fractional_feasibility_alone_and_broken_prices](../tests/test_p7_weighted.py)、[program_composition_and_triangle_exit](../tests/test_p7_rounding.py)、[without_optimality_only_fractional_bound_survives](../tests/test_p7_rounding.py)、[fallback_has_its_own_original_certificate](../tests/test_p7_rounding.py)、[three_independent_improvements](../tests/test_gap.py) | [weakDual](../formal/ORProof/Dual.lean)、[close](../formal/ORProof/Gap.lean) | [原始对偶程序](../examples/p7/weighted/dual.orp)的族定理已核验。[恢复证明](../library/p7/Recover.lean)连接坐标程序与原保证，需原始对偶等值证书。求解器总性和运行时对应仍开放 |
| R25 | 能力声明 | 部分 | [spec.py](../core/analysis/spec.py) | [invalid_reference_and_empty](../tests/test_analysis.py)、[existence_is_not_a_solver](../tests/test_structures.py) | - | 未取得最优值和 Pareto 声明仍缺完整验收 |
| R26 | 业务条款追踪 | 部分 | [formulations.py](../core/formulations.py) | [registration](../tests/test_production.py)、[no_deadline_is_one_way](../tests/test_production.py)、[omissions](../tests/test_semantics.py) | - | 需核对责任人、解释和批准记录 |
| R27 | 数据口径 | 部分 | [data.py](../library/allocation/data.py) | [shape_units_lock_and_permission](../tests/test_production.py) | - | 预测来源、未知和过期产能待验收 |
| R28 | 多种建模形式 | 案例核验 | [model.py](../library/allocation/model.py)、[rewrite.py](../library/allocation/rewrite.py)、[fixed.py](../core/transforms/fixed.py)、[symbolic.py](../core/transforms/symbolic.py)、[symbolic_map.py](../formal/symbolic_map.py) | [forgery_bypassing_python](../tests/test_symbolic_map.py)、[relaxation_never_implies_recovery](../tests/test_symbolic_map.py)、[bound_without_point](../tests/test_symbolic_map.py)、[opening_recovery_all_modes_and_cut](../tests/test_p7_opening.py)、[all_box_decisions_against_small_exhaustive_oracle](../tests/test_p7_facility.py)、[no_deadline_is_one_way](../tests/test_production.py)、[independent_encoding_all_feasible](../tests/test_production.py)、[restriction_cannot_supply_lower_or_infeasible](../tests/test_reformulation.py)、[both_branches_required_and_integral](../tests/test_reformulation.py)、[generate_exact_and_relaxed](../tests/test_fixed_map.py) | [projection](../formal/ORProof/FixedMap.lean)、[forward](../formal/ORProof/SymbolicMap.lean)、[backward](../formal/ORProof/SymbolicMap.lean) | 已核验分配的三种路线和[多仓固定费用](legacy/p7-public/facility.md)，多个相互关联的开班决策未覆盖 |
| R29 | 结构识别与重构 | 案例核验 | [structure.py](../library/allocation/structure.py)、[discovery.py](../library/allocation/discovery.py)、[allocation.py](../formal/allocation.py)、[fixed_map.py](../formal/fixed_map.py)、[core/synthesis/reformulation.py](../core/synthesis/reformulation.py) | [all_box_decisions_against_small_exhaustive_oracle](../tests/test_p7_facility.py)、[kernel_rejects_price_capacity_balance_scale_and_cut_mutations](../tests/test_p7_flow_proof.py)、[normalized_rows_and_untreated_coupling](../tests/test_reformulation.py)、[opening_invalidates_old_cost_proof](../tests/test_reformulation.py)、[opening_can_change_optimal_assignment](../tests/test_reformulation.py)、[lean_rejects_false_tie_break](../tests/test_reformulation.py)、[budget_and_profile_are_separate](../tests/test_reformulation.py)、[kernel_rejects_wrong_scope_without_python_prechecks](../tests/test_fixed_map.py)、[original_price_and_active_set](../tests/test_gap_reformulation.py)、[integer_rounding_mixed_signs_and_recovery](../tests/test_gap_reformulation.py)、[forged_recovery_and_fee_fail_inside_lean](../tests/test_gap_reformulation.py) | [recovery](../formal/ORProof/FixedMap.lean)、[recovered](../formal/ORProof/Reformulation.lean) | 下界子问题可自动收紧整数区间并换坐标。选址网络仍按已知结构构造 |
| R30 | 领域知识检索 | 案例核验 | [knowledge.py](../core/knowledge.py)、[method_runs.py](../core/method_runs.py) | [cross_domain_kernel_check](../tests/test_knowledge.py)、[stronger_claim_cannot_reuse_lemma](../tests/test_knowledge.py)、[two_directions_and_distinct_local_goals](../tests/test_branch_methods.py) | - | 检索结果必须按任务重验前提 |
| R31 | 引理生命周期 | 部分 | [instances.py](../library/instances.py)、[derivation.py](../core/derivation.py)、[discovery.py](../library/allocation/discovery.py)、[method_runs.py](../core/method_runs.py) | [user_theorem_substitution_changed_rule_and_removal](../tests/test_instances.py)、[withdrawal_and_cycle](../tests/test_knowledge.py)、[relaxation_rechecks_original_lower](../tests/test_reformulation.py)、[reuse_network_requires_new_transfer](../tests/test_reformulation.py)、[exact_impact_without_destroying_alternatives](../tests/test_branch_methods.py) | - | 重构提议限已有规则及可调整的禁用资源，尚未支持任意新形式的自动学习 |

### 2.4 后端、资源与业务决策

Table 2-4-1. 后端、资源与业务决策的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| R32 | 成本与复杂度 | 部分 | [cost.py](../core/program/cost.py) | [binary_and_unary_are_different_from_capacity](../tests/test_cost.py)、[phase_relabel_cannot_avoid_budget](../tests/test_cost.py) | - | 实际执行成本与一般位复杂度上界仍开放 |
| R33 | 数值与容差 | 案例核验 | [numeric.py](../core/backends/numeric.py)、[fixed_map.py](../formal/fixed_map.py) | [rounding_can_break_an_exactly_satisfied_row](../tests/test_backend.py)、[interval_must_fit_one_integer_in_original_units](../tests/test_backend.py)、[numeric_recovery](../tests/test_fixed_map.py) | - | 覆盖浮点候选重算和既有外部后端 |
| R34 | 多后端协同 | 案例核验 | [portfolio.py](../core/backends/portfolio.py)、[isolated.py](../core/backends/isolated.py)、[portfolio.py](../library/allocation/portfolio.py) | [whole_tree_replay_blocks_local_bound_and_missing_cost](../tests/test_p7_merge.py)、[two_sources_rational_scale_and_all_attempts_charged](../tests/test_p7_merge.py)、[distinct_sources_can_stop_before_network](../tests/test_portfolio.py)、[reference_changes_stop_and_replay](../tests/test_portfolio.py)、[reserve_and_slow_verification](../tests/test_portfolio.py)、[cancelled_foreign_and_rejected_messages](../tests/test_portfolio.py)、[worker_memory_preflight_before_dense_expansion](../tests/test_portfolio.py) | - | 整数最小化串行协同和[选址有理数证据合并](legacy/p7-public/facility.md#10-事后合并两份完整报告)，尚未验证多进程并行正确性 |
| R35 | 冲突与授权修复 | 部分 | [model.py](../library/allocation/model.py)、[library/allocation/dispatch.py](../library/allocation/dispatch.py) | [all_cases](../tests/test_production.py)、[shape_units_lock_and_permission](../tests/test_production.py)、[repair_isolation_and_two_authorities](../tests/test_dispatch.py) | - | 已有合成采购授权和原任务隔离。仍缺一般冲突分类与最小修复协议 |
| R36 | 事件与快照 | 案例核验 | [data.py](../library/allocation/data.py)、[library/allocation/dispatch.py](../library/allocation/dispatch.py)、[library/allocation/model.py](../library/allocation/model.py) | [snapshot_scope_and_repricing](../tests/test_production.py)、[commitments_and_retained_bound](../tests/test_dispatch.py)、[late_execution_above_reference](../tests/test_dispatch.py)、[future_cases_hidden_and_prefix_independent](../tests/test_dispatch.py) | [retain](../formal/ORProof/Dispatch.lean) | 全量产能快照和单元格承诺。保留下界要求同目标且可行域收紧 |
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
| R44 | 发现来源与归因 | 部分 | [queue.py](../core/synthesis/queue.py)、[investigation.py](../library/investigation.py)、[frontends/gap_ablation.py](../frontends/gap_ablation.py)、[formal/gap_trial.py](../formal/gap_trial.py)、[branch_methods.py](../frontends/branch_methods.py) | [explicit_parameter_edit_and_derived_target_share_one_revision](../tests/test_synthesis.py)、[existing_threshold_credits_proof_only](../tests/test_investigation.py)、[ablation_keeps_failed_attempts_and_projection_fallback](../tests/test_investigation.py)、[damage_input_machine_mapping_and_schedules](../tests/test_p7_jobs.py)、[window_requires_distinct_indices_and_real_predecessors](../tests/test_p7_jobs.py)、[recompute_all_priorities_before_retest](../tests/test_p7_dispatch_repair.py)、[no_holdout_search_on_replay_or_missing_attempts](../tests/test_p7_facility_holdout.py)、[no_omissions_rule_exchange_or_forged_winner](../tests/test_p7_facility_pair.py)、[grid_requires_losing_and_tied_candidates](../tests/test_p7_jsp_replay.py)、[access_order_is_not_attestation](../tests/test_p7_jsp_replay.py)、[archived_round_preserves_timeouts_and_pairing](../tests/test_p7_jsp_archive.py)、[training_split_guard_and_renamed_inputs](../tests/test_p7_public_holdout.py)、[pairing_excludes_unproved_and_tracks_loss](../tests/test_gap_ablation.py)、[timeout_denominator_and_replay](../tests/test_gap_ablation.py)、[off_bypasses_generation_and_transfer](../tests/test_gap_reformulation.py)、[same_programs_and_guarantee_across_modes](../tests/test_gap_reformulation.py)、[no_fraction_and_unverified_attempts_stay_visible](../tests/test_branch_methods.py) | - | [两批公开样本](legacy/p7-public/benchmarks.md)保留失败、选型消融与逐题退化。独立盲测与资源控制仍待验收 |
| R45 | 从意图到实现 | 部分 | [refinement.py](../formal/refinement.py)、[model.py](../core/transforms/model.py)、[formal/dispatch.py](../formal/dispatch.py)、[core/mps.py](../core/mps.py)、[formal/mps.py](../formal/mps.py)、[frontends/face_link.py](../frontends/face_link.py) | [lean_rejects_altered_projection](../tests/test_mps.py)、[signed_offset_and_equality](../tests/test_mps.py)、[same_cost_different_decision](../tests/test_production.py)、[reject_invalid_maps_bounds_and_relations](../tests/test_transform.py)、[independent_kernel](../tests/test_semantics.py)、[checked_trace](../tests/test_dispatch.py)、[reject_forged_receipt](../tests/test_dispatch.py)、[archived_root_and_tampered_receipt](../tests/test_face_link.py)、[miplib_root_and_repaired_child](../tests/test_face_link.py) | [sound](../formal/ORProof/Dispatch.lean)、[checked](../formal/ORProof/Mps.lean)、[from_task](../formal/ORProof/FaceLink.lean)、[gap_iff](../formal/ORProof/FaceLink.lean) | 需串联业务条款、模型与过期快照检查 |

## 3. 质量需求

### 3.1 质量目标

Table 3-1-1. 质量目标的代表性证据。

| 编号 | 能力 | 进度 | 实现 | 回归测试 | Lean | 剩余工作或范围 |
| --- | --- | --- | --- | --- | --- | --- |
| Q01 | 可信清单 | 部分 | [receipts.py](../formal/receipts.py)、[feedback.py](../core/feedback.py) | [timeout_and_forged_receipt](../tests/test_refinement.py)、[replay_saved_report_does_not_trust_receipt](../tests/test_analysis.py)、[json_only_repair_split_run](../tests/test_repair.py) | [audit](../formal/ORProof/Audit.lean) | 已登记修复检查的信任依赖，所有入口统一审计仍待验收 |
| Q02 | 结果复现 | 部分 | [implementation.py](../core/program/implementation.py)、[queue.py](../core/synthesis/queue.py)、[verified_journal.py](../core/verified_journal.py) | [prefix_resume_and_replay](../tests/test_synthesis.py)、[replay_counterexample_and_tampering](../tests/test_program.py)、[real_receipts_from_distinct_revisions](../tests/test_p7_jsp_replay.py)、[tampered_results_commands_and_tail](../tests/test_gap_session.py) | - | 完整研究任务的环境与原始结果归档待补 |
| Q03 | 资源上限 | 部分 | [runtime.py](../core/program/runtime.py)、[queue.py](../core/synthesis/queue.py)、[agent.py](../core/agent.py)、[research.py](../core/research.py)、[gap_session.py](../frontends/gap_session.py) | [resource_gaps_are_not_refutations](../tests/test_synthesis.py)、[preflight_precedes_column_and_matrix_expansion](../tests/test_backend.py)、[total_check_budget_survives_restart](../tests/test_repair.py)、[ticket_cannot_change_scope_or_limits_or_be_reused](../tests/test_repair.py)、[search_permissions_and_worker_interruptions](../tests/test_agent_research.py)、[restart_recomputes_pending_and_rejects_ticket_changes](../tests/test_agent_research.py)、[kernel_timeout_preserves_cost_and_retries_only_proof](../tests/test_gap_session.py)、[abandoned_attempt_is_not_a_proof_or_a_refund](../tests/test_branch_trial.py) | - | 已限制回归、重放和恢复次数，统一解析、内存和后端资源上限待补 |
| Q04 | 增量成本比较 | 案例核验 | [derivation.py](../core/derivation.py)、[recheck.py](../core/recheck.py)、[progress.py](../core/synthesis/progress.py)、[formal/gap_trial.py](../formal/gap_trial.py)、[frontends/gap_ablation.py](../frontends/gap_ablation.py) | [withdrawal_reselects_independent_path_and_matches_cold_replay](../tests/test_instances.py)、[score_rebind_and_cold_agree](../tests/test_recheck.py)、[cold_audit_blocks_divergent_results](../tests/test_recheck.py)、[actual_reuse_and_changed_premise](../tests/test_gap_session.py)、[fresh_bounds_charge_the_same_budget](../tests/test_gap_ablation.py)、[route_local_lean_declarations](../tests/test_gap_ablation.py)、[timeout_keeps_unpaired_denominator](../tests/test_gap_reformulation.py) | - | 峰值内存仅涵盖回归执行进程，宿主和 Lean 总内存尚未统计 |
| Q05 | 扩展审计 | 案例核验 | [receipts.py](../formal/receipts.py)、[implementation.py](../core/program/implementation.py) | [missing_goal_cycles_false_verdict_and_scope](../tests/test_loop_kernel.py)、[changed_removed_and_untracked_files](../tests/test_preflight.py)、[independent_pin_detects_rebaselining](../tests/test_preflight.py)、[changed_or_missing_criterion_is_rejected](../tests/test_preflight.py) | - | 已核对三轮[源文件清单](../checks/freeze.py)与[工作包记录](../checks/packages.py)。新增证明的适用范围和新增测试的独立性仍需单独审查 |
| Q06 | 跨后端基准 | 案例核验 | [study.py](../library/allocation/study.py)、[trial.py](../library/allocation/trial.py)、[replication.py](../library/allocation/replication.py) | [recheck_every_registered_slot_without_search](../tests/test_replication.py)、[repeat_substitution_and_missing_trials](../tests/test_replication.py)、[rechecking_does_not_build_a_second_network](../tests/test_replication.py)、[study_retains_failures_and_replays_all_modes](../tests/test_portfolio.py)、[real_worker_interruptions](../tests/test_portfolio.py)、[generator_size_density_and_seed](../tests/test_portfolio.py) | - | 三档各三个种子、三次重复、六种配置，仍需独立环境复现 |
| Q07 | 事件重放 | 案例核验 | [core/decision.py](../core/decision.py)、[core/verified_journal.py](../core/verified_journal.py)、[frontends/dispatch.py](../frontends/dispatch.py) | [duplicate_confirmation_and_effective_order](../tests/test_dispatch.py)、[restart_replays_only_the_trusted_prefix](../tests/test_dispatch.py)、[atomic_compare_and_commit](../tests/test_dispatch.py)、[repair_isolation_and_two_authorities](../tests/test_dispatch.py) | [sound](../formal/ORProof/Dispatch.lean) | 单日志重放，外部检查点另存。真实历史回放仍需授权 |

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

**其余十五项。** 下列分组用于安排核对顺序，仍保留待验收状态。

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

以下各表对应原候选 `9ab37ba`。其中 34 项待验收，S24 未通过。修复版的增量结果单列于[本节开头](#5-安全需求台账)。原候选的用例数及结论不转入修复版。

每行对应[一项安全要求](requirements.md#8-安全需求)。首验指[最迟首次核验的里程碑](implementation-plan.md#55-安全验收与阻断条件)。责任边界与复核凭据见[核验设计](detailed-design.md#99-安全核验与处置)。正式判定后，在缺口栏链接该版复核记录，保留原始失败、失效或排除依据。不适用只对指定范围有效。S26 至 S30 当前均为合成场景。

Table 5-1-1. 数学与证明安全。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S01 | 命题绑定 | M1 | [test_independent_kernel](../tests/test_semantics.py)、[test_source_reconstruction_rejects_consistent_but_wrong_host_translation](../tests/test_revision.py)、[test_existence_is_not_a_solver](../tests/test_structures.py) | 扩展到各前端和族级程序 | 待验收 |
| S02 | 公理审查 | M1 | [audit](../formal/ORProof/Audit.lean)、[test_transitive_axiom_policy](../tests/test_m1.py)、[test_kernel_policy](../tests/test_audit.py)、[test_exact_declarations_and_dependencies](../tests/test_audit.py)、[test_same_policy_for_transport_and_shipping](../tests/test_audit.py)、[test_invalid_audit_does_not_enter_cache](../tests/test_audit.py)、[test_only_matching_exit_can_authorize_result](../tests/test_audit.py)、[test_guarded_result_requires_bound_audit](../tests/test_audit.py)、[test_exact_names_and_trusted_status_vocabulary](../tests/test_backend_gate.py)、[test_kernel_positive_and_open_remain_distinct](../tests/test_backend_gate.py) | 独立复核工具链、各签发入口的实际目标与生成器信任 | 待验收 |
| S03 | 结论范围 | M2 | [test_runtime_coverage_is_not_a_family_proof](../tests/test_obligations.py) | 覆盖递归、嵌套程序和多出口 | 待验收 |
| S04 | 失效传播 | M1 | [test_withdrawn_rule_blocks_generator_not_other_algorithms](../tests/test_branch_methods.py)、[test_cycle_and_callers_lose_implementation_even_when_interface_survives](../tests/test_local_proofs.py)、[test_policy_changes_break_continuity](../tests/test_revocation.py)、[test_host_withdrawal_survives_empty_request_and_diamond](../tests/test_revocation.py)、[test_cross_task_withdrawal_and_independent_backup](../tests/test_revocation.py)、[test_revocation_survives_aborted_revision](../tests/test_revocation.py)、[test_failed_followup_cannot_seed_instance_cache](../tests/test_backend_gate.py) | 复核其他缓存的撤销传播、跨进程版本切换和独立路径保留 | 待验收 |
| S05 | 核验失败 | M1 | [test_timeout_and_forged_receipt](../tests/test_refinement.py)、[test_interruption_scope_and_report_mutation](../tests/test_local_proofs.py)、[test_backend_timeout_disables_agent_reuse_until_reproved](../tests/test_revocation.py)、[test_forged_backend_report_never_authorizes_reuse](../tests/test_revocation.py)、[test_cold_failure_and_damaged_live_receipt](../tests/test_revocation.py)、[test_success_without_transcript_fails_cold_audit](../tests/test_revocation.py)、[test_batch_rejects_incomplete_audit_and_backend_failures](../tests/test_revocation.py)、[test_unavailable_sources_and_backend_have_explicit_reasons](../tests/test_revocation.py)、[test_history_mismatch_is_top_level_conflict](../tests/test_revocation.py)、[test_false_success_cannot_publish_leaf_or_composition](../tests/test_revocation.py)、[test_inconsistent_composition_keeps_no_new_entries](../tests/test_revocation.py)、[test_interrupted_path_audit_requires_fresh_module](../tests/test_revocation.py)、[test_path_cli_reports_backend_failure_without_claim](../tests/test_revocation.py)、[test_local_lemmas_use_the_same_audit](../tests/test_revocation.py)、[test_adapter_inventory_has_no_unchecked_runner_calls](../tests/test_backend_gate.py)、[test_exit_status_and_transport_failure](../tests/test_backend_gate.py)、[test_unreadable_output_on_direct_audit_paths](../tests/test_backend_gate.py)、[test_invalid_backend_cannot_close_domain_results](../tests/test_backend_gate.py) | 独立核对各领域异常出口、宿主中断和跨进程重放分歧 | 待验收 |

Table 5-1-2. 建模与语义安全。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S06 | 硬规则完整性 | M1 | [test_omissions](../tests/test_semantics.py)、[test_lean_checks_original_even_when_both_projection_copies_agree](../tests/test_fixed_binding.py)、[test_rule_inventory_survives_joint_omission](../tests/test_information.py)、[test_lean_rejects_missing_inventory](../tests/test_information.py) | 扩展到其他变换，独立核对原始清单的来源与合法冗余消去 | 待验收 |
| S07 | 类型与数值 | M1 | [test_domain_and_cost](../tests/test_semantics.py)、[test_mixed_capacity_and_changed_unit_receipt](../tests/test_dimensions.py)、[test_lean_independently_rechecks_units](../tests/test_dimensions.py) | 复核外部单位语义、显式换算与舍入误差界 | 待验收 |
| S08 | 量词与信息 | M1 | [test_shared_decision](../tests/test_semantics.py)、[test_exact_scenarios_and_quantifier](../tests/test_information.py)、[test_closed_schema_and_limits](../tests/test_information.py)、[test_reject_future_and_invalid_points](../tests/test_information.py)、[test_last_signal_and_exact_replay](../tests/test_information.py)、[test_never_distinguished](../tests/test_information.py)、[test_stage_zero_with_common_decision](../tests/test_information.py)、[test_lean_rejects_future_and_false_cutoff](../tests/test_information.py)、[test_inventory_synthesis_and_cli_submission](../tests/test_recourse.py)、[test_early_commitment_rules_out_every_policy](../tests/test_recourse.py)、[test_reject_future_even_when_unused_or_output_unchanged](../tests/test_recourse.py)、[test_invalid_capabilities_and_unbound_programs](../tests/test_recourse.py)、[test_lean_rejects_hidden_future_read](../tests/test_recourse.py)、[test_lean_rechecks_trace_and_infeasibility](../tests/test_recourse.py)、[test_against_exhaustive_binary_policies](../tests/test_recourse.py) | 独立核实实际信号来源、时钟以及一般程序的缓存与外部调用 | 待验收 |
| S09 | 变换方向 | M2 | [test_relaxation_never_implies_recovery](../tests/test_symbolic_map.py) | 检查组合变换和近似损失 | 待验收 |
| S10 | 实现对应 | M2 | [test_equal_cost_does_not_hide_a_different_decision](../tests/test_refinement.py) | 覆盖多后端与非确定选择 | 待验收 |

Table 5-1-3. Agent 权限安全。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S11 | 最小权限 | M1 | [test_permission_and_scope_failures_are_atomic](../tests/test_agent.py) | 扩展到多任务并发与委托 | 待验收 |
| S12 | 目标冻结 | M1 | [test_locked_contract_stale_and_interruption](../tests/test_branch_agent.py)、[test_authority_and_budget_not_chosen_by_program](../tests/test_recourse.py)、[test_replay_binds_schedule_even_with_same_actions](../tests/test_recourse.py) | 联合搜索全过程复核 | 待验收 |
| S13 | 指令与数据分离 | M1 | [test_external_text_is_not_an_instruction_or_a_proof](../tests/test_revision.py) | 工具输出和外部文档尚需与实际调用记录对照 | 待验收 |
| S14 | 工具授权 | M3 | [test_helper_cannot_expand_caller_reads](../tests/test_agent.py) | 验证外部工具授权与撤销 | 待验收 |
| S15 | 版本与撤销 | M1 | [test_conflict_after_undo_and_concurrent_apply](../tests/test_agent.py) | 联合检验并发、计费与恢复 | 待验收 |

Table 5-1-4. 运行时与扩展安全。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S16 | 输入边界 | M1 | [test_bad_frames_do_not_pollute_stream](../tests/test_agent.py)、[test_exact_limits_and_escaped_strings](../tests/test_wire.py)、[test_file_roles_before_dispatch](../tests/test_wire.py)、[test_bound_model_and_program_imports](../tests/test_wire.py)、[test_agent_rejects_large_startup_before_workspace](../tests/test_wire.py)、[test_report_limit_and_cold_replay](../tests/test_wire.py)、[test_embedded_edits_and_object_inputs](../tests/test_wire.py)、[test_stream_and_guard_recover](../tests/test_wire.py) | 复核其他导入后端、展开后的模型规模与宿主资源隔离 | 待验收 |
| S17 | 资源预算 | M2 | [test_failed_attempt_cannot_refund_split](../tests/test_branch_agent.py) | 加入进程树限额与清理测试 | 待验收 |
| S18 | 执行隔离 | M1 | [test_isolated_interpreter](../tests/guarded_linux.py)、[test_isolated_lean](../tests/guarded_linux.py)、[test_abnormal_lean_stops_new_requests](../tests/guarded_linux.py)、[test_guard_failure_classification](../tests/guarded_linux.py)、[test_host_interruption_and_exclusion](../tests/guarded_linux.py)、[test_guard_state_is_private_and_fail_closed](../tests/guarded_linux.py) | 独立宿主复核权限、资源总量、停机和恢复记录 | 待验收 |
| S19 | 扩展来源 | M2 | [test_no_hidden_executable_in_an_extension](../tests/test_preflight.py) | 覆盖依赖链、加载前复查与撤回 | 待验收 |
| S20 | 故障隔离 | M2 | [test_timeout_must_not_continue_another_repair](../tests/test_dispatch.py)、[test_host_interruption_and_exclusion](../tests/guarded_linux.py)、[test_abnormal_lean_stops_new_requests](../tests/guarded_linux.py) | 复核宿主硬中断后临时目录残留、独立恢复及其他执行器 | 待验收 |

Table 5-1-5. 数据安全与隐私。

| 编号 | 控制项 | 首验 | 已有证据入口 | 缺口与复核记录 | 验收 |
| --- | --- | --- | --- | --- | --- |
| S21 | 数据准入 | M1 | [test_grant_scope_and_dates](../tests/test_guarded.py)、[test_data_links_drift_and_extra_fields](../tests/guarded_linux.py) | 复核独立授权来源、字段必要性和动态撤权 | 待验收 |
| S22 | 数据隔离 | M3 | 待补 | 用两组隔离身份核对共享存储 | 待验收 |
| S23 | 外发控制 | M3 | 待补 | 验证外发清单与拒绝记录 | 待验收 |
| S24 | 日志最小化 | M1 | [test_redacted_worker_failure](../tests/guarded_linux.py)、[test_receipt_cold_replay](../tests/guarded_linux.py)、[test_cli_masks_private_signals_and_keys](../tests/test_information.py)、[test_cli_masks_runtime_paths_and_arguments](../tests/test_information.py) | [复现普通工作区拒绝后返回原文](../checks/acceptance/agent_checks.py) | 未通过 |
| S25 | 保留与删除 | M5 | 待补 | 核对删除、备份恢复和证据失效 | 待验收 |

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
| S32 | 未见题隔离 | M4 | [test_training_split_guard_and_renamed_inputs](../tests/test_p7_public_holdout.py) | 独立评估者复核选题和访问记录 | 待验收 |
| S33 | 完整报告 | M3 | [test_timeout_denominator_and_replay](../tests/test_gap_ablation.py) | 跨路线核对逐次运行清单 | 待验收 |
| S34 | 来源与复现 | M1 | [test_replay_rejects_changed_archive_even_if_success_unchanged](../tests/test_gap.py)、[test_fixed_dependency_of_archived_mip_is_stable](../tests/test_recourse.py)、[test_retry_replaces_only_complete_json](../tests/test_regression_audit.py)、[test_reader_can_release_during_retry](../tests/test_regression_audit.py)、[test_permanent_errors_do_not_replace_or_retry_other_operations](../tests/test_regression_audit.py) | 验证洁净环境与跨版本复现 | 待验收 |
| S35 | 独立审计 | M1 | [test_independent_pin_detects_rebaselining](../tests/test_preflight.py)、[test_report_and_journal_need_separate_pins](../tests/test_regression_audit.py)、[test_no_shortened_swapped_or_extended_log](../tests/test_regression_audit.py)、[test_failed_attempt_is_recorded_and_never_overwritten](../tests/test_regression_audit.py)、[test_timeout_preserves_completed_prefix](../tests/test_regression_audit.py)、[test_publish_failure_cannot_issue_success](../tests/test_regression_audit.py)、[test_external_review_rejects_wrong_runner_deletion_or_forged_tail](../tests/test_regression_audit.py)、[test_rejects_shared_path_or_missing_binding_before_dispatch](../tests/test_regression_audit.py) | 独立保管与主体授权、异常停机后未取得末端摘要的记录仍需复核 | 待验收 |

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

**各版清单。** 本复核分支的[复核清单](../checks/m1.json)沿用 `9ab37ba` 的 137 个测试，其中 98 个列在 M1 安全台账中。候选 `495e294` 的清单含 140 个测试，其中 101 个与安全要求有关。候选 `bcee359` 含 141 个测试，其中 102 个与安全要求有关。各版均按测试标识去重。一项测试可同时覆盖多个能力层。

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
