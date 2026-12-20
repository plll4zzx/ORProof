# ORProof 命令与示例索引

> 写作日期：2026-12-20
>
> 范围：从符号模型到公开基准的重放入口。命令均从仓库根目录执行。

## 1. 选择入口

运行前按[开发状态](../development-status.md)准备 Python、Lean 与求解器。优先按任务选入口。下文第 2 节是细分命令索引，指向阶段档案的链接保留各次实验的环境、计算过程和负例。

Table 1-1-1. 按要执行的任务选择入口。

| 要执行的任务 | 完整步骤 | 命令索引 |
| --- | --- | --- |
| 核对第一个可行点和最优性 | [背包](../examples/knapsack.md) | 2.1 至 2.3、2.7、2.8、2.16 |
| 检查程序及数学保证 | [调度](../examples/scheduling.md)、[契约](../language/guarantees.md) | 2.5、2.6、2.9 至 2.15 |
| 检查模型重构、解恢复与求解器响应 | [生产排程](../examples/production.md)、[外部求解](backend.md) | 2.4、2.17、2.19、2.20、2.26、2.27 |
| 评价邻域、修改算法和组合证明 | [局部搜索](../examples/local-search.md)、[顶点覆盖](../examples/vertex-cover.md) | 2.18、2.21 至 2.25、2.28 |
| 接入 Agent | [机器协议](agent.md) | 2.29 至 2.32 |
| 重放已冻结研究 | [归档版本](../legacy/README.md#10-文档路径与验收基线迁移)、[选址](../examples/facility-location.md) | 2.33 至 2.39 |

当前源码在干净副本中用下列命令核对。历史命令中带有旧摘要时须使用对应版本。

```powershell
python -B -m checks.trace --require-current
python -B -m checks.freeze --expect 8637c359ad46743e0a0da7148418774ce7a19bfc457ef2c113abd9b1ff5ea8c3
```

## 2. 当前开发入口

在项目根目录运行以下命令可重建证明目标，并检查程序、契约和证明变更后的诊断。工具链、重放报告与信任边界见 [F0 指南](../../formal/README.md)。

```powershell
python -B formal/f0.py
python -B formal/test_f0.py
```

### 2.1 P1 符号模型

同一份[双机调度声明](../../examples/two_machines.json)可绑定多个规模。以下 Python 代码在项目根目录运行，得到最大完工时间 6。输入和决策向量在绑定时检查长度与元素类型。

```python
from core.math import load
from core.problem import declare

problem = declare(load("examples/two_machines.json"))
instance = problem.bind(load("legacy/models/five_jobs.json"))
print(instance.evaluate({"m": [1, 1, 0, 0, 0]}))
```

第一条命令运行现行测试，含需要 Lean 的定理核验。第二条生成每个指派的机器可读对照记录，只需 Python。对照结果只覆盖列出的输入。

```powershell
python -B -m unittest discover -s tests
python -B -m tests.differential.replay
```

### 2.2 从两个入口检查背包决策

新[背包模型](../../examples/knapsack.json)将容量、重量和价值作为参数。旧模型把这些数值写在声明里。下面两条命令都应得到可行、最大化、价值 15。`evaluated` 只表示求值成功，是否可行单独看 `feasible`。

```powershell
python -B -m frontends examples/knapsack.json --dialect orproof.problem.v1 --data examples/items.json --point examples/pack.point.json
python -B -m frontends legacy/models/knapsack.orp --dialect legacy.v04 --point examples/pack.point.json
```

[旧格式适配器](../../frontends/legacy_v04.py)支持整数标量、一维数组、整数区间、索引、加减乘、求和、二元最大最小和简单比较。暂未支持矩阵、取模或全异约束，相关模型仍用历史入口。两个入口都不执行输入文件中的宿主代码。

### 2.3 独立契约和定理核验

第一条命令核验背包解是否最优，第二条用 Lean 证明三段路径费用不低于直达费用，并核验三点距离表满足所需的三角不等式。保证范围、负例和退出码见[独立契约与数学结构](../legacy/p1/contracts-and-structures.md)。

```powershell
python -B -m frontends.contract examples/knapsack.json examples/contracts/decision.json --data examples/items.json --exit examples/contracts/pack.exit.json
python -B -m frontends.structure examples/structures/distance.json examples/structures/shortcut.json --instance examples/structures/line.json
```

### 2.4 排程模型对照和知识检索

第一条命令比较整数分配、整数费用流和删除交期的松弛模型，定位仅补第二班时仍然缺失的首班产能。第二条根据额外产能下界目标检索引理，并用 Lean 核验三笔订单合计至少需要 2 件额外产能。合成场景、证书重放和知识条目状态见[多模型登记与知识检索](../legacy/p1/formulations-and-knowledge.md)。

```powershell
python -B -m frontends.production examples/production/task.json --case late
python -B -m frontends.knowledge --task examples/production/task.json --case repair2 --group H B C --verify
```

### 2.5 分析任务与系数下界

[双机实例下界](../legacy/p5/analysis-check.md)列出比较基准与重放方法。R38 至 R45 的现行实现范围见[台账](../development-status.md)。下列命令检查双机调度实例的全部指派，给出相对 B01 下界的必要系数 $4/3$。程序族上界和紧性由[独立的组合核验](../legacy/p3/performance.md)给出。

```powershell
python -B -m frontends.analysis examples/two_machines.json examples/analysis/b01.json examples/analysis/offline.json --data legacy/models/three_jobs.json --class-lower
```

### 2.6 编写并重放算法

[P2 程序语言指南](../legacy/p2/programs.md)介绍文本和 JSON 两种入口、控制流检查、合法动作枚举及反例重放。示例包括[原顺序调度](../../examples/program/greedy.orp)、[首件移位](../../examples/program/move_first.orp)和[递归背包](../../examples/program/knapsack.orp)。运行结果按实例报告。

### 2.7 完整搜索与限额搜索

[有限整数盒搜索](../legacy/p2/box-search.md)演示同一份程序如何求解背包和双机调度、主动提交限额结果，以及脱离搜索程序重放五作业的覆盖证书。

### 2.8 计算成本与动态规划

[程序计量与背包动态规划](../legacy/p2/cost-and-dp.md)用同一契约比较三种程序，区分输入编码长度、表更新次数和实测耗时。

### 2.9 在线决策和外部能力

[在线决策指南](../legacy/p2/online.md)演示逐次提交、相同可见前缀下的配对检查，以及外部求解和缓存的权限与计费。

### 2.10 循环族证明

[P3 通用循环规则](../legacy/p3/loop-proofs.md)给出从实际标量程序生成 Lean 命题、核验任意容量下全动作最优性及重放目标图的方法。

### 2.11 双机调度族上界

[双机调度证明指南](../legacy/p3/move-first.md)演示如何从首件移位程序和宿主契约生成 Lean 定理，核验任意规模、任意合法选择下的 $4/3$ 上界，并定位改写程序后失效的目标。

### 2.12 导出与实现对应

[程序定理、可执行导出与运行证据](../legacy/p3/refinement.md)演示如何将全动作保证传递给确定性 Lean 函数，核对 Python 运行，并在替换实现后定位失效的证据。

### 2.13 定理依赖和撤销

[定理实例与依赖失效指南](../legacy/p3/proof-instances.md)演示引理撤销后的影响路径、独立证明切换、用户声明的数学结构以及增量核验与冷启动的对照。

### 2.14 程序上界与算法类下界

[双机性能分析与紧性核验](../legacy/p3/performance.md)演示如何从同一程序的合法执行证明分支覆盖和目标支配，再接入独立的全指派下界，核验相对指定下界的 $4/3$ 紧性。

### 2.15 搜索证书与区域推理

[区域证书指南](../legacy/p4/region-proofs.md)演示如何在不运行搜索器的情况下重放八份旧证书，合并五作业实例的工作量下界与启发式解，并检查枚举全部最优解时的剪枝条件。

### 2.16 背包的两种精确算法

[背包核验指南](../legacy/p4/knapsack-proof.md)演示如何让动态规划和分支搜索共用一份最优性契约，从程序的写入记录提取表格，用 Lean 核验递推、回溯与最优性，并定位物品重复计入的错误。

### 2.17 LP 对偶证书与整数节点

[线性松弛核验指南](../legacy/p4/lp-relaxation.md)展示如何从整数节点重建有理数 LP，在 Lean 中证明对偶界与节点映射，并将界交给区域证书核验器。

### 2.18 区段反转与旅行商局优

[2-opt 核验指南](../legacy/p4/two-opt.md)演示如何核验局部改进、检查对称距离公式的前提，并将局优结论限定在最终路线和指定邻域内。

### 2.19 问题变换与解恢复

[变换链核验指南](../legacy/p4/transform.md)展示如何从原问题的保证反推每段变换和终点的证明义务，逐段恢复解与费用，并在原问题上核验最优性或近似损失。

### 2.20 外部求解与数值恢复

[外部求解核验指南](backend.md)演示如何调用 Z3 求整数流和对偶见证，核验浮点候选取整后的原约束与费用，并在不调用求解器的环境中重放最优性证明。

### 2.21 分支线性证书与程序保证

[分析模型核验指南](../legacy/p4/analysis-bounds.md)展示如何从双机调度程序构造分支、重放线性组合并回传保证，如何由抽象点恢复执行，以及如何将组合规则用于生产费用下界。

### 2.22 保证驱动的参数推导

[参数推导指南](../legacy/p5/parameter-derivation.md)从双机调度的性能要求反推提前处理阈值，重放带来源的消元证书，并导出通过 Lean 核验的新程序。

### 2.23 结构补丁与反例筛选

[程序合成指南](../legacy/p5/synthesis.md)演示如何从按输入顺序处理的程序出发，提交扫描和重排补丁，在真实反例上重新探索修订程序，并从保存的队列恢复推导与核验。

### 2.24 冻结选型与留出评价

[选型与重放指南](../legacy/p5/selection.md)在满足同一双机调度保证的两个版本间比较完工时间和读取次数，冻结入选版本后执行一次留出评价，并核对归档证据。

### 2.25 联合搜索与原问题复验

运行 `python -B -m frontends.research` 可查看两条加权顶点覆盖路径。附加 `--withdraw round.0.optimal` 撤销松弛最优性前提，核对保留的下界和原始对偶路径重新生成的 Lean 证明。参见[联合搜索](../legacy/p5/joint-search.md)。

### 2.26 分配模型检索与重构

运行 `python -B -m frontends.reformulate --opening examples/production/opening.json --compare` 可检索费用流方法，对照开班分支和去掉固定费用的松弛，并独立核验原排程的两个目标。参见[分配模型检索与重构](../legacy/p5/reformulation.md)。

### 2.27 共享预算与协同求解

运行 `python -B -m frontends.cooperate --case repair1` 可查看启发式解与独立下界如何满足质量要求。用 `python -B -m frontends.cooperate --study --replay examples/portfolio/results.json` 重放三档规模试验。参见[协同求解与分级试验](../legacy/p5/portfolio.md)。

### 2.28 从反例到紧性证明

运行 `python -B -m frontends.investigate`，从输入顺序的反例出发，搜索编辑组合、逐步恢复负载关系并推导阈值。参见[双机调度的联合搜索与紧性证明](../legacy/p5/investigation.md)中的归档、重放和反向检查。

### 2.29 Agent 修订协议

运行 `python -B -m frontends.agent` 可在同一会话内查看编辑权限、提交补丁、定位类型错误、比较和撤销修订。[Agent 修订协议](agent.md)给出了双机调度与容量优化示例，以及从诊断修复程序的客户端。

### 2.30 增量重验与会话恢复

运行 `python -B examples/agent/audit.py` 对照评分修改前后的默认动作和 Lean 核验次数。运行 `python -B -m frontends.agent --state agent-run.sqlite` 可保存并重放会话。参见[增量重验与资源说明](agent.md#3-增量重验)。

### 2.31 仅用结构化协议修复程序

运行 `python -B examples/agent/repair.py` 可复现一次递减失败，查看客户端提交的选择守卫、预算耗尽后保留的路径和重启后的证明结果。参见[诊断、修复与恢复](agent.md#5-从失败轨迹修复程序)。

### 2.32 通过机器协议推导并核验性能界

运行 `python -B examples/agent/research.py` 可重放双机调度的反例、阈值推导、程序修改、分析模型细化、中断恢复和紧性证明。$4/3$ 对应任务指定的下界。参见[接口与证据说明](agent.md#6-用协议推导并核验性能界)。

### 2.33 冻结核心后的无权顶点覆盖

运行 `python -B -m checks.freeze` 查看当前冻结的文件和新增内容。运行 `python -B -m tests.p7.unweighted` 对照 1,100 张图并核验匹配程序族的两倍界。运行 `python -B -m tests.p7.preferences` 比较四种评分规则，分别查看程序证明、覆盖大小和读写开销。参见[冻结及证明边界](../legacy/p7-public/p7.md)。

### 2.34 加权覆盖的两条证明路径

运行 `python -B -m tests.p7.weighted` 可核验原始对偶程序族、条件舍入定理及小图穷举。第三轮基线见[加权覆盖](../legacy/p7-public/p7.md#6-第三轮冻结与加权覆盖)。运行 `python -B -m tests.p7.rounding --witness examples/p7/rounding/triangle.json` 可直接复算[参数化舍入及原保证](../legacy/p7-public/p7.md#7-从-lp-证书到参数化舍入程序)。

### 2.35 公开作业车间基准与跨问题方法迁移

运行 `python -B -m tests.p7.jobs` 重放两种调度程序、窗口下界、B03 证书检索与消融。运行 `python -B -m tests.p7.dispatch_repair` 可重现失败后的 32 组参数搜索与分开记录的重测。运行 `python -B -m tests.p7.jsp_replay` 可从归档的两份报告独立复算 52 次执行。运行 `python -B -m tests.p7.jsp_audit` 可重算四组选型和公开留出评价。参见[公开题目、验收门槛和失败记录](../legacy/p7-public/benchmarks.md)。

### 2.36 OR-Library 容量选址

按[数据获取与重放](../legacy/p7-public/facility.md#6-复现和负例)准备 `cap41.txt`。运行 `python -B -m tests.p7.facility .tools/cap41.txt` 生成主试验报告。`--extended` 使用追加预算，`--replay` 只检查对应预算的已有报告。运行 `python -B -m unittest tests.test_p7_facility` 可离线复查小实例。运行 `python -B -m tests.p7.opening .tools/cap41.txt .tools/cap41-primary.json` 可用 Lean 重放主试验的[开仓费用](../legacy/p7-public/facility.md#5-lean-核验了哪些命题)。

### 2.37 分支规则对照与下界合成

按照[九题对照](../legacy/p7-public/facility.md#73-再现实验)下载数据，运行 `python -B -m tests.p7.facility_pair .tools` 比较按编号与费用差分支的规则。三份流报告备齐后，运行 `python -B -m tests.p7.facility_audit .tools` 复算归档摘要。单独核验分支覆盖可运行 `python -B -m tests.p7.branch_cover .tools .tools/paired-location-results.json --paired`。

### 2.38 网络证书、原整数模型定理和跨算法合并

先按[选址复现步骤](../legacy/p7-public/facility.md#6-复现和负例)准备两份流报告。运行 `python -B -m tests.p7.flow_proof .tools` 核验不同网络的流最优性。运行 `python -B -m tests.p7.shipping .tools --replay tests/p7/receipts/ship-cap41.json` 从原模型重建 40 个叶子证明并核对回执。使用[九题报告](../legacy/p7-public/facility.md#73-再现实验)运行 `python -B -m tests.p7.facility_merge .tools .tools/paired-location-results.json` 可合并两份完整预算的不同证据。

### 2.39 固定预算选型与费用变化的评价

按[固定预算对照说明](../legacy/p7-public/facility-selection.md#4-如何重放)准备输入和已冻结的选型回执。运行 `python -B -m tests.p7.facility_results .tools` 对比完整试验证据与归档摘要。该命令只使用已保存的流报告。运行 `python -B -m unittest tests.test_p7_facility_holdout` 可离线复查预算、前缀和失败记录。

## 3. 历史原型

0.1 至 0.4 的 Python 原型、测试、示例、证书和旧文档已统一归入 [legacy](../../legacy/ORProof.md)。使用 Python 3.9 或更高版本，从项目根目录执行以下命令可复核一份局部证书并运行原型测试。

```powershell
Set-Location -LiteralPath .\legacy
python -B orproof.py derive tasks/derive.json --verify results/derived-conditions.json
python -B -m unittest
```

如需运行 Z3 测试，可在 `legacy/` 中使用项目根目录的虚拟环境执行 `..\.venv\Scripts\python.exe -B -m unittest`。更多示例见[0.4 使用指南](../../legacy/docs/quickstart-v04.md)。
