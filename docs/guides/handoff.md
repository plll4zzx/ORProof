# ORProof 项目进度交接

> 写作日期：2026-12-27
>
> 范围：本地研究分支 `research/nurse-bound`，清单 232 的互补分支、原文前缀、变量交换实验和回归环境。基线与实验范围见[开发状态](../development-status.md#158-m417-互补分支的决策重放)。

## 1. 接手结论

**当前结果。** [分组定价与原文义务校准](../development-status.md#165-分组定价与原文义务校准)将公开排班题的标准化模型区间收紧到 64 至 115。先按[分组重放步骤](agent.md#17611-核对分组定价分支与界传递)核验固定证书，再尝试新策略。原文对应仍依赖 Lean 运行时。直接搜索、局部定价恢复和扩展替代列三组的费用均为 115。分解出的整数子问题缺少逐块证明，探索数值 72.5 不得用作已证下界。

**研究判定。** [并行开发计划](../implementation-plan.md#116-三项自主研究实验与并行开发计划)中的已知程序校准已在二元、指派、覆盖三类模型运行。支持按保证区分可行点、固定列代入、互补分支和界传递。在二元与指派题中，扩展同一连接等式的替代列使费用从 5 降到 2、从 2 降到 0。已知数据和开发者给出的修订保留为公开对照。下一轮将仅算法组、仅原题组和不同反馈条件下的等预算运行分开。尚无自主构造或反馈稳定增益的结论。

**整组交换。** [指派对照与排班结果](../development-status.md#159-m417-整组变量交换与费用恢复)包含通用代入定理、候选恢复及拒绝测试。排班实验已搜索全部 435 种两组组合，未找到改进。五组实验有 34 次超时。[三组和四组各 40 次对照](../development-status.md#160-m417-原文证明与分支重放基线)均未改进，四组有 7 次超时。旧版全仓回归基于 `55e7b42`，不覆盖清单 232。

**此前基线。** [嵌套半整数割](agent.md#1768-核对半整数割和首次换列)和[互补整数分支](agent.md#1769-复核互补整数分支)的 62 至 115 与更早的 60 至 115 作为固定证书对照保留。清单 232 可从已保存的松弛观测重建分支选择，再独立核验选中的证书。

**稀疏核验。** 512 列冷重放用时 1009.64 秒，[此前窗口合并版](../development-status.md#164-窗口合并版的-512-列重放)为 1057.06 秒。600 秒目标、全文件字节证明和精确最优性仍开放。长记录直接比较字符曾在窗口 55 触发栈溢出，保留 2048 字节的选路条件。下一步分别优化声明区索引更新与系数区字节展开。清单 232 预检与 57 项定向测试已通过，本版全仓回归待做。

**当前为 M4.17 分块证明研究预览。** 主线整合对象执行、结构归纳、公开模型对照和[技术报告](../../paper/README.md)。[Agent 接入规划](agent-integration-plan.md)作为单独工作项保留。[四个公开整数规划实例](agent.md#1756-从四色解到下界证明)展示投影下界、可行解重放和[排班整数下界](agent.md#1757-复核排班题的整数下界)。[分段证明](agent.md#1762-核对原文检查点与派生割)已从千列环模型的原始字节证到最优值 500。[排班题联合证明](agent.md#1764-在同一模型上核对候选与下界)在完整标准化模型上核验 115 分候选、全部 516 条割与下界 60。[流式解析](agent.md#1765-核对流式解析)已在环覆盖上获得原文字节证明。排班题的原始文件对应仍依赖运行时。完整验收仍开放。后续从最新 `main` 开短期分支，保留历史修复、评审标签和独立的会话预算实验。

**分支与标签。** 远端保留 `main` 和独立实验 `wip/m3-session-budget`。旧分支与标签的对应见[归档记录](../legacy/README.md#232-互补分支决策重放)。复核历史版本时使用独立目录和该版本的清单。

```sh
git fetch origin --tags
git worktree add --detach ../ORProof-review refs/tags/m1/review-b143f19
git worktree add --detach ../ORProof-candidate refs/tags/m1/candidate-bcee359
```

本地候选尚未并入公开主线。以下命令从含研究分支的仓库根目录创建独立检出。公开仓库的 `main` 仍使用其对应清单。

```sh
git clone --local --branch research/nurse-bound . ../ORProof-kernel
cd ../ORProof-kernel
git status -sb
git log -1 --oneline
git merge-base --is-ancestor 9d8b97b HEAD
```

按[第 3.1 节](#31-核对版本和环境)安装环境。使用干净检出，避免本地阅读器在根目录生成额外文件。保留原始清单，漂移时先检查差异。

**论文与实验材料。** `paper/` 对应原论文提交 `970aa73f43f8510e4cee651ea9f5d8746b11ff2a` 的 26 个文件。复现原实验时按[报告说明](../../paper/README.md)导出代码快照 `24a2767d3f3829147b032f88f46453711c685031`，使用历史版本自己的清单。

**继续保留的边界。** 冻结 Python 数学核验器。M4.7、M4.8 独立验收待办，M5 暂缓。S17 暂停，不创建控制组或执行该项提权操作。接手前先读[仓库交接规则](../../AGENTS.md)。

## 2. 项目目标与实际进度

ORProof 面向从原问题和数学保证出发设计优化算法的 Agent。Agent 负责选择算法、提出命题和构造证明。ORProof 负责表达、执行、生成义务、反馈和重放。求解器提供候选解和证书，Lean 核验数学结论。新增算法时，先尝试仅使用 `.orp`、通用组件和数学引理完成开发。

**研究目标更新。** 按[五类研究结论](../requirements.md#18-agent-自主研究的成功判据)分别记录推导可信度、未知答案求解、算法族证明、知识复用和性能。LLM4MIP 与 OptinAGI 的公开案例只用于开发对照。

### 2.1 里程碑与正式验收

当前为 v0.2.0-alpha 本地预览。按[正式台账](../development-status.md#11-里程碑进度)，五个里程碑均未完成正式验收。M4.17 至 M4.21 已有局部开发证据，各阶段仍需逐项验收。

Table 2-1-1. 各阶段已有证据与待办

| 阶段 | 已有证据 | 仍需核对 |
| --- | --- | --- |
| M1 统一语言核心 | 统一任务、修订、源输入回执 | 平台复验、安全项、基线差异和完整回归 |
| M2 通用算法与证明 | 部分程序族定理、调用栈和循环检查 | 七类扩展、B14 和完整验收材料 |
| M3 自主研究 | 方法选择、补证、迁移、引理复用和持久预算 | 同版完整回归与独立评分 |
| M4 跨领域通用性 | 五类小模型、内部留出对照和语言扩展 | 独立未见任务、通用性和同版复核 |
| M5 产业化 | 已有合成事件重放 | 暂缓，真实授权和业务环境仍待验证 |

[M4.15 的 U1 至 U12](../development-status.md#1717-m415-成本原模型与跨任务对照)已有定向证据。MIPLIB 2017 登记六题均取得原模型上下界，六题都未证明最优。固定脚本的跨任务实验没有测量 Agent 自主发明算法的能力。[工程整理 R1 至 R8](../development-status.md#18-工程整理与兼容性复核)保留了旧入口、历史回执和清单迁移关系。

### 2.2 本轮交付

[缓冲区](../../examples/p7/construction/Buffer.orp)同时保存元素列表和计数。[组合程序](../../examples/p7/construction/Batches.orp)用同一个对象进行状态更新、左右折叠和结构归纳。Lean 核对更新顺序及未改字段，证明分批处理与一次处理的完整状态相等。对样例执行并重放，两次都得到计数 3、总和 21。

[程序契约](../../examples/p7/construction/StatePack.orp)把状态程序返回的缓冲区作为引理参数，用于整数过程的返回证明。只把保存值从 `c` 改为 `c + 1` 时，原程序不变，`cut2` 未证。另见[双仓调拨](../language/algorithms.md#613-列表递归与结构归纳)的嵌套对象与守恒证明。

### 2.3 此前交付

从 [Objects.orp](../../examples/p7/construction/Objects.orp) 的参数化二元组开始，在 [Facts.orp](../../examples/p7/construction/Facts.orp) 中两次实例化交换引理并改写，最后在 [Pack.orp](../../examples/p7/construction/Pack.orp) 中将重排定理用于过程契约。仅撤去引用时，程序保持相同，`cut2` 未闭合。若破坏对象引理，首个失败移到 `math.exchange`，依赖它的证明受阻。另见[自然数归纳与函数参数](../../examples/p7/construction/Reasoning.orp)。

[弱不变式案例](agent.md#1730-定位开放目标并重验)中，先检查第 23 行返回处的两个未闭合分支，再沿路径查看第 16 行循环。`proof_graph` 给出 1 个直接失败和 4 个受阻节点。另有 18 项只取得局部审计记录。修订后 3 个未变的局部证明被复用，独立全量重验一致。回退到弱版时同一组失败重新出现。

[研究接口](../../orproof/research.py)发放三个独立输入包。A 重放完整证明，B 缺少循环不变式，C 修改程序、函数和引理后重验通过。C 是开发者提供的分段程序，未测 Agent 独立发现能力。[后端路由](../../orproof/family.py)现将无循环标量程序送入已有组合证明后端。

[同版复核](../../checks/m416.py)按领域、扩展和定向回归分组。每个测试只运行一次，缺失、跳过或失败均阻止该组记为已观察。各项的独立复核状态仍为待验。

[稀疏入口](../../orproof/sparse.py)完成 16、128 和 1024 维连通约束的已知证书对照。1024 维局部修改复用 8 个模块，编译 2 个，全量编译 10 个。原模型与投影分别出具[证书](../language/algorithms.md#69-稀疏线性与整数证书)。缓存仅在同次运行中复用，父版从输入重新建立。

### 2.4 数学模块与动态调用

[G4 至 G6 复核](agent.md#1725-复核数学模块和组合程序族)从原问题和两种程序开始。程序共享同目录的数学声明，修改被导入文件会使旧回执失效。

Table 2-4-1. G4 至 G6 的复核入口

| 项目 | 观察结果 | 适用范围 |
| --- | --- | --- |
| G4 [数学模块](../../orproof/modules.py) | 两个程序独立证明和重放，依赖错误可追到文件和行号 | 原案例只覆盖同目录声明和整数参数，新类型见第 2.2 节 |
| G5 [组合义务](../../orproof/composition.py) | 两层循环、递归和区间最优化在同一程序中组合。撤去容量保证后第 22 行出现开放目标 | 离线单整数决策、全动作最优性、仿射步数界 |
| G6 [执行对应](../language/algorithms.md#68-组合程序族与执行对应) | 从结构化源码和定型结构键分别重建程序，Lean 核对全输入的结果和步数关系。容量 5 时实际执行 28 步，返回 2 | 文本解析和类型检查仍需信任，Python 全输入精化待证 |

[G1 至 G3 记录](../development-status.md#19-m416-动态求解与多级恢复)的 95 项定向测试只归 G1 至 G3 对应版本。

Table 2-4-2. G1 至 G3 的复核入口

| 项目 | 观察结果 | 适用范围 |
| --- | --- | --- |
| G1 [动态求解](../../orproof/integer.py) | 分支、循环和递归按路径发出请求，三次访问只求解两次 | 每个新请求都要重跑执行前缀 |
| G2 [通用状态](../../orproof/containers.py) | 集合、映射和栈共用现有向量及断言，越界、缺键、空栈会失败 | 容量在分配时确定，使用整数索引 |
| G3 [多级恢复](../../orproof/transfer.py) | 三级模型只求解末层，逐层核验提升、反向投影与目标换算 | 连续整数模型链，尚未覆盖任意分解树 |

表 2-4-2 的两个示例都使用开发者给出的算法。通过证明说明这些固定实例可以复核。程序族保证、编译对应和 Agent 自主研究能力各自需要单独证据。

## 3. 在新会话复现

### 3.1 核对版本和环境

**macOS 或 Linux。** 准备 Git、Python 3.11 和与 [Lean 工具链](../../formal/lean-toolchain)匹配的 Lean、Lake。使用 elan 时先安装 elan 并让其位于 `PATH`。若已安装独立的 Lean 4.19.0，可直接将其 `bin` 加入 `PATH` 并跳过 elan 两行。以下 Bash 命令从代码根目录执行。

```bash
python3.11 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements-backend.txt
export ELAN_TOOLCHAIN="$(cat formal/lean-toolchain)"
elan toolchain install "$ELAN_TOOLCHAIN"
(cd formal && lake build ORProof ORProof.Expected ORProof.StackDecode ORProof.Semantics ORProof.FamilyCost ORProof.StackPaths)
```

**Windows。** 使用[换机指南](commands.md#11-在新电脑恢复工作区)中的 PowerShell 安装流程。已克隆时跳过重复克隆。运行证明前在 `formal` 目录执行上面相同的 `lake build` 命令。直接运行 Python 时选用仓库内的虚拟环境，PowerShell 中通过 `$env:ORPROOF_BASELINE` 设置下方摘要。

**核对当前版本。** 不复制旧机的虚拟环境、构建缓存、临时回执、数据库或凭据。新终端需重新激活环境并设置工具链与清单。本机核对环境为 Python 3.11.18、Lean 4.19.0 和 Z3 5.5.0。以下 Bash 命令使用交接时的[受保护源码清单](../legacy/README.md#232-互补分支决策重放)。

```bash
git status -sb
git worktree list
git log -1 --oneline
git merge-base --is-ancestor 9d8b97b HEAD
python -V
lean --version
python -c 'import z3; print(z3.get_version_string())'
export ORPROOF_BASELINE=9af46554d38d6fb6cbf18680eacc8a1263275e6fb4cedb2be5b25f05a3890c11
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m checks.layout
python -B -m checks.trace --require-current
python -B -m orproof evaluate --program examples/p7/construction/Batches.orp
python -B -m unittest tests.test_p7_object_state tests.test_p7_external_objects
python -B -m checks.m416 --plan
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_traceability tests.test_preflight tests.test_backend_gate tests.test_p7_quantified
```

**最小验证。** `evaluate` 应返回 `executed`、`execution_checked`、`total = 3` 和 `sum = 21`。对象状态与外部输入测试应有 10 项通过。`--plan` 只计算计划，结果取决于系统和工具版本。不同环境请另记版本与摘要，保留原有记录。

**同版回归的额外依赖。** 跑当前计划的 143 项前需在 `formal/bridge` 下恢复固定版本的 Mathlib。以下命令在代码根目录执行，首次下载需要联网和额外磁盘空间。若缓存工具在 macOS 上启动失败，参见[缓存说明](commands.md#11-在新电脑恢复工作区)。随后按[同版证据汇总](agent.md#1728-同版证据汇总)在新输出目录运行，保留未通过项。

```bash
(cd formal/bridge && lake exe cache get && lake build Bridge Mathlib.Analysis.SpecificLimits.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Data.Finset.Card Mathlib.Algebra.BigOperators.Group.Finset.Basic)
```

**前版交接时复验。** 在与代码提交一致的干净副本中，同版 85 项测试和另行运行的 51 项量词、向量及工程测试全部通过。版本、执行对应和拒绝路径见[开发状态](../development-status.md#118-m416-对象状态与结构归纳)。

祖先检查应返回 0。预检应显示 `status=checked`、`protected=1221` 和 `acceptance=open`。若版本不同，先核对提交与清单差异。不要用当前工作区临时算出的摘要替换预期值。后续版本按[迁移流程](maintenance.md#3-r5-至-r8-的迁移范围)保留前版清单和拒绝错误重放的测试。

### 3.2 检查实际证明

先按[对象状态与执行对应](agent.md#1736-复核对象状态与执行对应)核对执行结果、对应定理和程序族证明。再按[自定义定理与程序契约](agent.md#1735-复核自定义定理和程序契约)核对程序执行、全输入证明和撤去引用后的开放目标。

复核旧证据时，按[连续修订会话](agent.md#1734-复核连续修订会话)复现连续四版的命中与失效。再按[失败隔离与成本对照](agent.md#1733-复核共享批次失败隔离)核查三组回执、失败分支与提交字节。再按[跨文件复核](agent.md#1732-复核跨文件数学依赖)核对声明和程序的命中范围，再按[开放目标复核](agent.md#1730-定位开放目标并重验)重建弱版、强版和反向修订，核对 `direct`、`blocked`、`branches`、`work.hits` 和 `cold_checked`。再按[研究输入分发](agent.md#1727-分发研究输入与重验修订)核对 `first_failure`、`algorithm_controlled` 和 C 组的两次修订，再按[同版汇总](agent.md#1728-同版证据汇总)核对计划摘要、各组结果和 `pending`。只有 `--output` 会实际运行清单内的测试。

复核此前功能时，先按[稀疏重验步骤](agent.md#1726-稀疏模型与增量重验)核对两份最优值、`cold_checked` 和 `cost.json`。再按[数学模块和组合程序族步骤](agent.md#1725-复核数学模块和组合程序族)重建 G4 至 G6 的回执。核对 `report.json` 中的 `correspondence` 和 `native_refinement`，再按[命令行重放步骤](agent.md#1724-重放动态调用和多级恢复)执行两份程序，每次使用新输出目录。先看 `report.json` 的 `status`，再检查下列文件。

1. [动态调度](../../examples/p7/audit/dispatch.orp)的 `visits` 应为 `[0, 0, 1]`。在 `requests.json` 中应看到两个请求，未进入的不可行分支没有请求。将请求上限降为 1，应报告预算耗尽。
2. [三级分解](../../examples/p7/audit/levels.orp)只有一个请求，包含两个父模型。检查 `Replay.lean` 的 `lift0` 至 `lift2` 和 `project0` 至 `project2`。同时把两个偏移从 36 改成 37，逐层证明应拒绝，即使合成后的偏移不变。
3. 两份未修改程序都应返回 `instance_checked`、原解 `quantity = 8`、目标值 20。若返回 `open`，从 `issue`、`feedback.json` 和对应 Lean 日志定位首个失败环节。[回归测试](../../tests/test_p7_g123.py)包含上述反例，无需修改冻结示例。

## 4. 下一轮从哪里开始

### 4.1 通用研究能力优先

按[三项实验](../implementation-plan.md#116-三项自主研究实验与并行开发计划)分开记录算法来源、缺失前提、修订前后的经核验结果。参照[复核命令](agent.md#1768-核对半整数割和首次换列)定位窗口开销。按[流式重放](agent.md#1765-核对流式解析)复验 102 列环覆盖与排班题的完整标准化模型，按[布局与行核对](agent.md#1767-核对变量布局与约束行)复验 256 列和 512 列环覆盖及排班文件的前 2048 行。

按[清单 232 的复核步骤](agent.md#1768-核对半整数割和首次换列)核对变量域优化、半整数割和排班文件首次换列。保留 `aligned` 的双向对应要求。继续从 64 至 115 的区间搜索，按[程序族与反馈对照](agent.md#1761-核对程序族与反馈对照)追踪新提议、失败与修订。保留求解器未定、预算用尽和旧修订被拒的记录。独立评估者尚未安排。

先复验[递归遍历与显式栈](agent.md#1741-递归遍历与显式栈)，再按[三阶段实施方案](../implementation-plan.md#1132-m416-三阶段实施方案)推进 A5 的执行对应。[标量与对象对照](agent.md#1743-同一容量问题的两条执行路径)已比较整数决策，[逐条更新](agent.md#1744-定位被覆盖的写入)已覆盖对象状态，跨程序的动作和失败路径仍需核对。保留 A1 至 A3 的旧回执、错误更新、错误条件和证书拒绝对照。

先运行[固定费用变换](agent.md#1745-核对固定费用与下界)，再复验[整数取整和路径证书](agent.md#1746-核对整数取整和路径证书)，再检查[分支定界与动态规划](agent.md#1747-复核剪枝与动态规划)。[设施选址与在线库存](agent.md#1748-设施选址与在线库存)完成首轮公开对照。继续多层恢复，按[评估登记](agent.md#1749-登记候选与核对分组回执)复验历史回执并准备独立评估。保持原模型独立，分别检查候选可行性与最优性。

按[六项开发顺序](../implementation-plan.md#1131-通用研究能力主线)继续完善通用数学对象和参数化定义、通用证明构造及程序契约中的自定义引理。再推进复杂数据结构与通用归纳、非标准模型和变换保证，最后在未参与开发的新题上进行分层对照。先给出已知算法和完整证明，优先修复无需改变数学命题就能复现的基础设施缺口。逐步撤去证明和算法，单独记录 Agent 研究能力。证据不足时保留未定。

当前外部实例已能进入数学模块。[对象分支与列表循环](agent.md#1738-对象条件分支与列表循环)已能按实时库存决定是否整单发货。[拆单对照](agent.md#1739-核对动态拆单与状态更新)按当前库存、需求与运力发出整数求解请求。[双仓调拨](../language/algorithms.md#614-任意调拨前缀的库存保证)已用总量前提证明任意前缀后发货仓库存非负。[树遍历](agent.md#1741-递归遍历与显式栈)已证明访问顺序和栈位充分条件。[折叠对应](agent.md#1742-核对结构折叠)覆盖任意分支函数。当前 `machine` 对单个对象做顺序更新，`evaluate` 可借助 `emit` 输出记录和列表。标量栈机仍使用原有存储类型。

[连续修订成本](../development-status.md#116-m416-连续修订会话)的分组粒度和部分失效优化后置。已有全量对照、封存和重放要求继续有效。

**可直接交给下一台电脑的开发指令**

> 先读 `AGENTS.md` 和 `docs/guides/handoff.md`，核对当前分支与候选版本。按第 3 节完成环境核对，从第 4.1 节复验分块证明与反馈对照。先检查前版同版复核的失败和未覆盖项，再核对标量程序与对象程序共同支持的整数运算、分支和调用。记录输入域、结果、可观察动作和错误。对照递归遍历与显式栈的访问次序和结果，保留缺分支、递归不下降和栈预算耗尽的测试。以双仓调拨为对照，保留错误更新、错误前提和旧回执被拒的测试。坚持冻结 Python 数学核验器，成本优化后置，M5 暂缓，M4.7、M4.8 独立验收待办，S17 不测。更新交接材料，后续开发只做本地提交，除非另有推送授权。

**恢复开发后。** 已核对[写入序列与输入域](agent.md#1752-核对每次写入和输入域)。保留清单 203 全仓回归的跳过与 Windows SQLite 清理错误。沿用现有 A、B、C 顺序，按[实验 E1 至 E8](../implementation-plan.md#11310-实验顺序与结论边界)已补[同答案错误推导](agent.md#1753-同答案反例与八题材料登记)，并登记[八个公开实例](../implementation-plan.md#1139-八个公开实例的分组复核)的材料。首批两题均有[精确候选观测](agent.md#1754-逐行核对公开候选与开通费用)。继续证明 `dfn-bwin-DBE` 的网络连通性、树分解覆盖与九条边的费用下界，以及 `sudost` 的指派对应和全局下界。保留从原始 MPS 到数学结构的翻译义务。独立选题与重放尚未安排，公开题不得填补缺口。

### 4.2 保留的验收缺口

按[退出条件](../implementation-plan.md#113-m416-通用研究基础设施)和[同版记录](../development-status.md#153-m417-分批构造变量与约束行)逐项核对。G12 汇总中的领域和扩展证据来自公开样例。完整回归、独立选题与重验、九层评分、安全签收仍待补。定向复验不得冒充独立验收。M4.7、M4.8 独立验收继续保留待办，M5 暂缓，S17 暂停。

每轮更新[开发状态](../development-status.md)，写明代码版本、测试范围、失败记录和未覆盖能力。沿用[目录职责](maintenance.md)，历史候选的通过记录仅归原版本。
