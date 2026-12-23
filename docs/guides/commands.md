# ORProof 命令与示例索引

> 写作日期：2026-12-23
>
> 范围：从符号模型到公开基准的重放入口。命令均从仓库根目录执行。

## 1. 选择入口

要保留问题和保证、更换整份算法并自动选取 Lean 证明入口，请看[通用组件与自动核验](compose.md)。

运行前按[开发状态](../development-status.md)准备 Python、Lean 与求解器。优先按任务选入口。下文第 2 节是细分命令索引，指向阶段档案的链接保留各次实验的环境、计算过程和负例。

Table 1-1-1. 按要执行的任务选择入口。

| 要执行的任务 | 完整步骤 | 命令索引 |
| --- | --- | --- |
| 同一声明装配程序、契约与证明 | [统一任务](#260-编译修订和重放统一任务) | 2.60 |
| 区分共同决策与逐情景换解 | [共同排程](#261-核对共同排程) | 2.61 |
| 检查模型保留的语义和能力缺口 | [七类扩展](#262-检查七类扩展的语义) | 2.62 |
| 只核验已批准的合成输入 | [受限核验](#263-在受限环境中核验实例) | 2.63 |
| 核对九层和安全用例的实际运行结果 | [M1 核验](#264-汇总-m1-核验记录) | 2.64 |
| 核对第一个可行点和最优性 | [背包](../examples/knapsack.md) | 2.1 至 2.3、2.7、2.8、2.16 |
| 检查程序及数学保证 | [调度](../examples/scheduling.md)、[契约](../language/guarantees.md) | 2.5、2.6、2.9 至 2.15、2.43 |
| 检查模型重构、解恢复与求解器响应 | [生产排程](../examples/production.md)、[外部求解](backend.md) | 2.4、2.17、2.19、2.20、2.26、2.27、2.48、2.49 |
| 评价邻域、修改算法和组合证明 | [局部搜索](../examples/local-search.md)、[顶点覆盖](../examples/vertex-cover.md) | 2.18、2.21 至 2.25、2.28 |
| 接入 Agent | [机器协议](agent.md) | 2.29 至 2.32、2.44 至 2.47 |
| 重放已冻结研究 | [归档版本](../legacy/README.md#10-文档路径与验收基线迁移)、[选址](../examples/facility-location.md) | 2.33 至 2.39 |

当前源码在干净副本中用下列命令核对。历史命令中带有旧摘要时须使用对应版本。

```powershell
python -B -m checks.trace --require-current
python -B -m checks.freeze --expect 3577145a964ddbe99d1658bae0aa9bceca997d1af97da10f413956a262a60555
```

### 1.1 在新电脑恢复工作区

在 Windows x64 上安装 Git、Conda 和 64 位 Python 3.9 或更高版本，推荐 Python 3.11。使用有仓库读取权限的账号完整克隆。保留 Git 历史，复核工具会从历史提交重建候选。以下命令在能找到 `conda.exe` 的 PowerShell 中执行，从准备存放仓库的父目录开始。

```powershell
git clone https://github.com/plll4zzx/ORProof.git
Set-Location ORProof
.\scripts\setup.ps1
.\scripts\doctor.ps1
.\scripts\verify.ps1
```

首次安装在仓库中建立 `.venv`，按[求解器版本](../../requirements-backend.txt)安装 Z3。脚本优先使用版本匹配的 Lean 和 Lake，否则下载并校验 Lean 4.19.0 的 Windows 压缩包，约 479 MB。脚本按[输入登记](../../examples/miplib/p0033.json)下载并校验 MIPLIB 的 p0033。单独恢复输入可运行 `.\scripts\benchmark.ps1`。环境变量仅在脚本子进程内生效。

**历史复核依赖 Python 的完整构建标识。** 冻结候选将解释器版本和源码摘要计入工作区身份。用 3.9.13 代替原版 3.9.12 会导致 S11 和 S15 身份校验失败。若开发环境与原构建不同，脚本通过 Conda 按[安装清单](../../scripts/m1-python-win64.txt)从 Anaconda 仓库恢复 `.tools/m1-runtime`。此环境仅供重放 `bcee359`，日常开发、Lean 核验和当前源码回归继续使用 `.venv`。若已使用原构建，脚本直接复用。

离线时需预先缓存清单中的 Conda 包，并在当前 PowerShell 中设置 `$env:CONDA_OFFLINE = 'true'`。下例假定同级的 `offline` 目录已有官方 Lean 压缩包、原始 p0033 压缩文件和 Windows x64 的 Z3 安装包。可用 `python -m pip download --only-binary=:all: -r requirements-backend.txt -d ..\offline\wheels` 提前准备安装包。需要指定解释器时，首次安装传入 `-Python` 和解释器完整路径。

```powershell
.\scripts\setup.ps1 -LeanArchive ..\offline\lean-4.19.0-windows.zip -Wheelhouse ..\offline\wheels -P0033 ..\offline\p0033.mps.gz
```

环境诊断检查 Git 历史、工具版本、输入和归档。快速复核检查当前源码清单、需求索引、迁移测试，重放 Lean 定理并重建冻结结论。每次输出到新的 `.tools/verify-*` 目录。查看 `verdict.json` 中的提交、待验项和计数。冻结候选 `bcee359` 应显示 104 条通过、36 条待验及 `PENDING`。复现此状态后可按[交接说明](../../AGENTS.md)继续工作。

完整回归另用 `.\scripts\verify.ps1 -Full`，耗时较长。新结果只适用于当前检出版本。若源码检查报告漂移，先执行 `.\.venv\Scripts\python.exe -B -m checks.freeze`，检查版本差异和额外文件。Git 忽略的 `.md/` 预览缓存也会进入源码核对，可在干净副本复验。不要复制旧电脑的虚拟环境、构建缓存、会话数据库、凭据或崩溃转储。可选的 Mathlib 桥接环境见[形式化说明](../../formal/README.md)。Windows 恢复流程不启动 WSL，S17 的 Linux 进程树内存限制测试仍暂停。

**macOS 开发环境。** 在 Apple Silicon 上使用 Python 3.11 虚拟环境，将 Lean 4.19.0 的 `bin` 加入 `PATH`。三个 PowerShell 脚本分别调用 `python -I -B -X utf8 scripts/portable.py` 的 `setup`、`doctor` 和 `verify` 子命令。三者均要求历史 Windows 解释器。本机可以分别核对源码、运行回归和重放 Lean 声明，不能将这些结果登记为 Windows 历史重放成功。

若 [Mathlib 桥接](../../formal/README.md#4-可选-mathlib-扩展)的原生缓存程序在 macOS 上报告 `SG_READ_ONLY` 错误，在已有依赖源码及缓存工具构建产物的 `formal/bridge` 目录中改由 Lean 解释器运行同一工具。

```sh
MATHLIB_CACHE_DIR="$PWD/../../.tools/mathlib-cache" lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Algebra.BigOperators.Group.List.Basic Mathlib.Data.Real.Basic Mathlib.Order.Bounds.Basic Mathlib.Algebra.Order.Field.Basic
lake build Bridge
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

**展开有限集合。** [选择模型](../../examples/finite/selection.json)以原始编号表示商品，要求至少选择一件，选中商品须有报价且不超过单件限价。[输入](../../examples/finite/selection-data.json)给出编号 10 的零报价，编号 20 缺少报价，编号 50 的报价为 4。三者按编号升序分配决策位置。使用[有限集合语法](../language/mathematics.md#5-有限集合与部分映射)时按以下步骤检查。

```powershell
$problem = "examples/finite/selection.json"
$data = "examples/finite/selection-data.json"
$file = Join-Path ".tools" ("finite-" + [Guid]::NewGuid() + ".json")
$r = python -B -m frontends.finite $problem $data --output $file | ConvertFrom-Json
if ($LASTEXITCODE) { throw "模型展开失败" }
python -B -m frontends.finite $problem $data --replay $file --expect $r.receipt
python -B -m checks.finite_semantics $problem $data $file --expect $r.receipt
```

正式重放从独立记录读取 `receipt`。最后一条命令按原键直接求值，核对 8 个决策、2 个可行点和 18 个读键位置。报告中的 `problem` 和 `data` 可以直接传给 `declare(report["problem"]).bind(report["data"])`。通过 `layouts.chosen.keys` 还原决策编号。提交新输入时使用新文件，保留原始数据与展开回执。

**按决策读取映射。** 将上例的两个路径换为[分配模型](../../examples/finite/assignment.json)和[分配输入](../../examples/finite/assignment-data.json)，用新文件重跑三条命令。作业 5 和 8 的需求为 3 和 2，机器 1 和 3 的产能为 3 和 4，机器 2 缺少产能记录。九个决策中仅两种分开指派可行。复核器比较 52 个展开后的读键位置。动态位置中 `key` 为 `null`，`observed` 逐项列出键和次数。目标仍须在不可行点上有定义，所以三台机器都要提供费用。

**证明整数映射实例的翻译。** 在上述任一组展开完成后，使用同一组文件和独立保存的展开回执。按本指南配置 Lean。

```powershell
$pair = @($problem, $data, $file, "--expect-expansion", $r.receipt)
$proof = Join-Path ".tools" ("translation-" + [Guid]::NewGuid() + ".json")
python -B -m checks.keyed @pair --output $proof
$expected = Read-Host "另存的证明报告 id"
python -B -m checks.keyed @pair --replay $proof --expect $expected
```

[核验入口](../../checks/keyed.py)每次都重新展开和证明。报告的 `proof.status` 应为 `proved`，范围为 `integer_instance`。在 `proof.axioms` 中核对六条库定理、八条实例声明和八条以 `host_` 开头的宿主声明。`proof.types` 中的 `termTypes` 核对向量项的类型，宿主同时检查送入解码器的原文。`proof.domains` 应标明 `reachedDomains` 覆盖全部赋值，原映射和展开向量都须核验。`proof.visit_counts` 应为 `source_recomputed`。在 `proof.visits` 中查看[原位置与展开副本](../language/mathematics.md#5-有限集合与部分映射)的对应。[类型核对](../detailed-design.md#55-从源输入到定理声明)同时适用于固定决策入口。旧清单生成的映射回执须按原清单重放，即使声明数相同。原[差分比较](../../checks/finite_semantics.py)仍只记录按键实测。两种检查均不授予输入族保证。复核失败时保留原回执，换新路径记录后续结果。

**核验有理数映射。** 用[原料选择模型](../../examples/finite/blend.json)和[输入](../../examples/finite/blend-data.json)重复展开步骤，使用新文件保存结果。核对每种来源在用量为 1 或 2 时是否达到产出要求，且报价存在并低于上限。两次调用均须指定 `--rational`。

```powershell
$pair = @($problem, $data, $file, "--expect-expansion", $r.receipt, "--rational")
$proof = Join-Path ".tools" ("rational-" + [Guid]::NewGuid() + ".json")
python -B -m checks.keyed @pair --output $proof
$expected = Read-Host "另存的有理数证明报告 id"
python -B -m checks.keyed @pair --replay $proof --expect $expected
```

范围为 `rational_instance`，共审计 24 条声明，含 `exactResults` 和 `host_exactResults`。在 `proof.outcomes` 核对 6 行，其中 3 行可行。来源 2 缺报价，两行均不可行，仍需核对超出目标的数量，分别为 $1/3$ 和 $4/3$。结果表受模块大小限制，分子和分母各最多 4,096 位十进制数字。

**核验实例最优解或无解。** 沿用上面的整数或有理数参数列表。两次命令都加 `--optimum`，使用独立路径和摘要。

```powershell
$proof = Join-Path ".tools" ("optimum-" + [Guid]::NewGuid() + ".json")
python -B -m checks.keyed @pair --optimum --output $proof
$expected = Read-Host "另存的最优性报告 id"
python -B -m checks.keyed @pair --optimum --replay $proof --expect $expected
```

两种数值范围都审计 29 条声明。核对 `proof.answer` 和 `comparison.answer`。选择例得到 $[0,0,1]$，价值 6。分配例得到 $[1,3]$，费用 5。原料例得到 $[1,2]$，超出量为零。无解时只给 `infeasible`。证明中须同时出现 `sourceAnswer`、`denseAnswer` 和各自对应的宿主命题。仅核验翻译的报告不能用来重放最优性。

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

**逐条复核交期与责任。** [入口](../../frontends/intent_review.py)读取宿主明确指定的[原始表格](../legacy/p5/production-case.md#11-规则数据和授权)。先用 `--inventory` 查看任务及条款身份。下列[复核记录](../../examples/production/late-review.json)与摘要仅供合成的 `late` 场景演练。真实授权仍未接入。

```powershell
$intent = @("examples/production/task.json", "--case", "late",
  "--document", "docs/legacy/p5/production-case.md", "--caption", "Table 1-1-1")
python -B -m frontends.intent_review @intent --inventory
$intent += @("--review", "examples/production/late-review.json",
  "--expect-review", "428612537ebd00ba24d0142a2b5eab83f2f971321a7e5cf764d1d4ec7376fb1a")
$record = Join-Path ".tools" ("intent-" + [Guid]::NewGuid() + ".json")
python -B -m frontends.intent_review @intent --output $record
$expected = "另存的条款回执 id"
python -B -m frontends.intent_review @intent --replay $record --expect $expected
```

`inventory.rules` 保存责任人、解释、优先级、软硬属性、原文标识及定型条款。按 `inventory.terms` 和 `inventory.fields` 可从表达式或数据项反查规则。各建模形式的 `links` 和 `rows` 记录编码行与规则的双向联系。`pending` 与 `declined` 分列未确认与已拒绝的项目。重放只采用已保存的流证据，重新解码并核对原始条款。发布始终关闭。

**核对修复代价。** [采购入口](../../frontends/capacity_repair.py)只接收合成任务中的待批报价，并检查原任务不可行。先核对报价对应的原快照、采购限额和单价，再使用独立保存的 `id`。下列命令不会发起采购。

```powershell
$offer = @("examples/production/task.json", "--proposal", "repair2")
python -B -m frontends.capacity_repair @offer --inspect
$offer += @("--plan", "已核对的报价任务 id")
$record = Join-Path ".tools" ("procurement-" + [Guid]::NewGuid() + ".json")
python -B -m frontends.capacity_repair @offer --output $record
$expected = "另存的修复回执 id"
python -B -m frontends.capacity_repair @offer --replay $record --expect $expected
```

`before` 和 `after` 分别保留原任务和报价任务的网络证据与 Lean 公理清单。回执中的 `candidate` 仅申请实际使用的产能。换用 `repair1`、`late` 或 `reprice` 时重新检查计划，使用新回执路径。各例预期值见[采购对照](../examples/production.md#2-在授权的修复任务中比较方案)。

**逐项检查合成产能。** [记录清单](../../examples/production/capacities.json)给出四个桶的模拟读数。第二桶采用情景 `normal` 的预测。下列入口在历史时刻复核[合成快照](../../examples/production/task.json)，只接受没有采购提案的基础情形。

```powershell
$task = "examples/production/task.json"
$records = "examples/production/capacities.json"
$file = Join-Path ".tools" ("capacity-" + [Guid]::NewGuid() + ".json")
$when = "2026-12-20T07:00:00+08:00"
$r = python -B -m frontends.capacity $task $records --case base --now $when --scenario normal --output $file | ConvertFrom-Json
if ($LASTEXITCODE) { throw "未取得条件性分析结果" }
python -B -m frontends.capacity $task $records --case base --now $when --scenario normal --replay $file --expect $r.receipt
```

重放时另行保管并提供回执摘要。退出码 0 表示完成分析，1 表示有阻断记录，2 表示输入或回执无效。去掉 `--scenario normal` 或把时间改到当日东八区 07:30:00，分别另存新文件，在 `measurements.checks` 查看第二桶的原因。前者缺少预测情景，后者刚好到期。两次都应得到 `analysis=null`。重放同一阻断时仍返回 1。所有输出都禁止发布。

**按带生效期的生产速率换算。** 用[时长读数](../../examples/production/capacity-times.json)与[速率表](../../examples/production/capacity-rates.json)替换上例的直接读数。下列摘要对应仓库保存的 LF 原文。换行发生变化时，另取原文件并核对摘要，不要把待验文件自行计算出的摘要当成独立依据。

```powershell
$pin = "89093cc1f0b1ed3da9f3429f311d4eacccaf13e6a460d7462a1ed3b96359ab53"
$study = @("examples/production/task.json", "examples/production/capacity-times.json",
           "--rates", "examples/production/capacity-rates.json", "--expect-rates", $pin,
           "--case", "base", "--scenario", "normal", "--now", "2026-12-20T07:00:00+08:00")
$file = Join-Path ".tools" ("rates-" + [Guid]::NewGuid() + ".json")
python -B -m frontends.capacity @study --output $file
$expected = Read-Host "另存的 receipt"
python -B -m frontends.capacity @study --replay $file --expect $expected
```

第一桶为 $3/2$ 小时，每小时 2 件。第二桶为 90 分钟，每分钟 $1/30$ 件。两桶均为 3 件。第二桶仍为预测。将时刻改到 07:10:00，另存新文件时两项均应出现 `rate_expired`，整份向量和求解结果为空。换算版回执绑定三个文件，不能与直接读数版混用。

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

在仓库根目录按[局部改进契约](../language/proofs.md#19-局部改进的终止和早停)核对两种预算。每次使用新的报告路径。

```powershell
foreach ($b in 14,15) {
    $file = ".tools/two-opt-$b-$([guid]::NewGuid()).json"
    $raw = python -B -X utf8 -m library.two_opt --budget $b
    if ($LASTEXITCODE -ne 0) { throw "Run failed" }
    [IO.File]::WriteAllText($file, ($raw -join "`n"), [Text.UTF8Encoding]::new($false))
    $again = python -B -X utf8 -m library.two_opt --budget $b --replay $file
    if ($LASTEXITCODE -ne 0 -or ($again -join "`n") -cne ($raw -join "`n")) { throw "Replay failed" }
    ($again | ConvertFrom-Json).kernel.policy | Select-Object budget,evaluated,closed,sufficient
}
python -B -X utf8 -m unittest tests.test_descent tests.test_two_opt
```

两次费用均为 37、35、34。预算 14 时末轮只查 4 个动作，`closed=false`。预算 15 时查完 5 个动作，`closed=true`。充分预算 190 来自初始费用和邻域大小，数值可能偏大。

#### 2.18.1 核对邻域修订与早停

使用[原契约](../../examples/search/two_opt.json)及[修订计划](../../examples/search/neighborhood-edits.json)。按[本版清单](../legacy/README.md#170-跨问题结构迁移与引理复用)设置 `ORPROOF_BASELINE`。首版按字典序考虑所有合法反转。后续版本显式列出完整的保留动作表 `order` 和候选检查预算 `budget`。可以重排或永久删除动作，不能重复或重新引入已删动作。每版从相同起点重算。

```powershell
$report = ".tools/neighborhood-$([guid]::NewGuid()).json"
$opts = @("examples/search/two_opt.json", "--candidate", "examples/search/neighborhood-edits.json", "--baseline", $env:ORPROOF_BASELINE, "--report", $report)
$result = python -B -X utf8 -m frontends.neighborhood_revisions run @opts | ConvertFrom-Json
if ($LASTEXITCODE -ne 0) { throw "Revision check failed" }
$result.versions
python -B -X utf8 -m frontends.neighborhood_revisions replay @opts --expect $result.digest
python -B -m unittest tests.test_neighborhood_revisions
```

Table 2-18-1. 六次执行的最后中心与局优范围。

| 修改 | 预算 | 检查次数 | 费用 | 修订邻域 | 原邻域 |
| --- | --- | --- | --- | --- | --- |
| 原动作表 | 5 | 5 | 35 | 待证 | 待证 |
| 增加预算 | 7 | 7 | 35 | 待证 | 待证 |
| 增加预算 | 15 | 15 | 34 | 已证 | 已证 |
| 先检查第 2 到 4 位 | 15 | 15 | 34 | 已证 | 已证 |
| 恢复其余动作的字典序，删除第 3 到 4 位反转 | 15 | 8 | 35 | 已证 | 待证 |
| 只检查一项 | 1 | 1 | 37 | 已反驳 | 已反驳 |

在 `revisions[].run` 中查看每轮中心和费用 `frames`、末轮更优见证 `witness`、原邻域未查动作 `pending` 及两项局优结论。第五版末轮遗漏的唯一动作能把费用降至 34。[反例测试](../../tests/test_neighborhood_revisions.py)独立检查该动作，修订版执行没有为它付费。第六版发现了更优邻居，尚未提交。

入口支持 1 至 8 次修改，每版预算为 0 至 100000 的整数。原邻域至多 512 个动作，每版至多提交 512 次候选检查。超出入口限制会拒绝报告。[通用定理](../language/proofs.md#191-邻域修改与同一中心的剩余义务)适用于任意有限动作表和自然数预算。

#### 2.18.2 核对单坐标局部改进

[汉明半径一契约](../../examples/search/hamming.json)适用于有界整数标量与向量。选择[背包修订](../../examples/search/hamming-edits.json)或[库存调拨修订](../../examples/p7/rebalance/plan.json)，两者使用相同的契约与命令。按[本版清单](../legacy/README.md#170-跨问题结构迁移与引理复用)设置 `ORPROOF_BASELINE`。

```powershell
$plans = @("examples/search/hamming-edits.json", "examples/p7/rebalance/plan.json")
foreach ($plan in $plans) {
    $report = ".tools/hamming-$([guid]::NewGuid()).json"
    $opts = @("examples/search/hamming.json", "--candidate", $plan, "--baseline", $env:ORPROOF_BASELINE, "--report", $report)
    $result = python -B -X utf8 -m frontends.neighborhood_revisions run @opts | ConvertFrom-Json
    if ($LASTEXITCODE -ne 0) { throw "Revision check failed" }
    $result.versions
    python -B -X utf8 -m frontends.neighborhood_revisions replay @opts --expect $result.digest
    if ($LASTEXITCODE -ne 0) { throw "Replay failed" }
}
python -B -m unittest tests.test_hamming_descent
```

**如何换问题。** 在计划的 `imports` 中登记问题、实例和可行起点的路径及摘要。使用单个实例、`actions=all`、`stop=solution`、`steps=null` 和单项 `local` 保证。决策按名称排序，向量按下标展开。`[i,v]` 表示把从零计的第 $i$ 个坐标设为整数 $v$。首版包含所有坐标的全部允许值。保留原值、不可行提议均消耗一次检查。修订沿用上节的顺序、删除和预算规则。当前支持至多 64 个坐标，目标和约束须可按静态下标、求和范围及常数分母转成[整数表达式](../language/proofs.md#192-有约束的单坐标改进)。

**如何读结果。** 查看 `run.frames` 内的 `center`、`prices`、`feasible` 和 `chosen`。只有完整扫描才提交动作。末轮覆盖整个原动作表时，`run.certificate` 和 `run.exit` 记录原契约重验。局优范围以 `original_local` 与 `revised_local` 分别表示。`global_optimality` 仍为 `open`。[背包示例](../examples/knapsack.md#131-为什么局部收益-10-和全局收益-15-都正确)的五次执行分别检查 2、12、20、27、0 个候选。

**调拨示例。** [合成模型](../../examples/p7/rebalance/problem.json)有一个中心仓和两个分仓。变量依次为采购量 $q$ 和两项净调出量 $a,b$，负数表示分仓回运。三个地点的期末库存为 $(4+q-a-b,a,1+b)$，各项不得为负。目标是库存相对 $(1,2,2)$ 的偏差平方和，加上采购费 $q/2$ 和调拨费 $(|a|+|b|)/4$。

Table 2-18-2. 同一调拨模型的三个执行结果。

| 动作表 | 预算 | 检查次数 | 最后中心 | 费用 | 修订邻域 | 原邻域 |
| --- | --- | --- | --- | --- | --- | --- |
| 全部动作 | 8 | 8 | $(0,0,0)$ | 14 | 已反驳 | 已反驳 |
| 全部动作 | 65 | 39 | $(0,2,1)$ | $3/4$ | 已证 | 已证 |
| 删除赋值 `[1,2]` | 60 | 36 | $(0,1,1)$ | $5/2$ | 已证 | 待证 |

在另一进程运行以下标准库代码可逐点复查末行遗漏的动作。它能找到改进点。该动作没有计入删改版的费用和局优结论。

```python
from fractions import Fraction
from itertools import product

def cost(q, a, b):
    stock = (4 + q - a - b, a, 1 + b)
    if min(stock) < 0:
        return None
    loss = sum((s - t)**2 for s, t in zip(stock, (1, 2, 2)))
    return loss + Fraction(q, 2) + Fraction(abs(a) + abs(b), 4)

points = product(range(3), range(-2, 3), range(-2, 3))
feasible = {x: value for x in points if (value := cost(*x)) is not None}
center = (0, 1, 1)
better = {x: v for x, v in feasible.items() if v < feasible[center]
          and sum(a != b for a, b in zip(x, center)) <= 1}
assert len(feasible) == 36 and feasible[center] == Fraction(5, 2)
assert better == {(0, 2, 1): Fraction(3, 4)}
```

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

**在首次读取前锁定轮次。** 下列演练使用公开样本。先运行第一条命令，另存选型摘要 `pin`。将示例变量改为该摘要后继续。每次演练选一个新轮次，保留已有台账。

```powershell
python -B -m frontends.select freeze --single-open --round demo01
$pin = "独立保存的选型摘要"
python -B -m frontends.select evaluate --single-open --round demo01 --expect $pin
python -B -m frontends.select audit --single-open --round demo01 --expect $pin
python -B -m frontends.select replay --single-open --round demo01 --expect $pin
```

仅 `evaluate` 通过 `--held-out` 加载留出数据。进入 `opening` 后即消耗本轮机会。失败或中断后用 `audit` 核对阶段，禁止重新读取。成功后 `replay` 从台账中的输入重算结果。数据库含成功评价的输入，须由评估者控制访问。该模式禁用 `manifest`、`run` 和 `--full`。更换数据库或轮次不会自动继承限制，独立评估仍需另行登记全部尝试和访问记录。

**冻结程序后绑定配对样本。** [配对入口](../../frontends/paired.py)适用于同一输入族契约下的本地程序。首个 `--arm` 是对照。按[预算与接触记录](../../examples/synthesis/paired-policy.json)冻结程序、样本数和判据，随后绑定评估方保管的[有序实例标识](../../examples/synthesis/paired-panel.json)。评估方可用问题的 `bind(data).id` 逐项生成标识。只有 `evaluate` 读取[外部输入](../../examples/synthesis/paired-inputs.json)。请在每一步独立保留摘要，并使用新的轮次名。

```powershell
$study = @("--round", "public01", "--problem", "examples/two_machines.json",
  "--contract", "examples/analysis/b01.json", "--analysis", "examples/analysis/offline.json",
  "--policy", "examples/synthesis/paired-policy.json", "--arm", "greedy", "examples/program/greedy.orp",
  "--arm", "move_first", "examples/program/move_first.orp")
python -B -m frontends.paired freeze @study
$registration = "冻结时的 registration"
$study += @("--panel", "examples/synthesis/paired-panel.json", "--db", ".tools/paired.sqlite")
python -B -m frontends.paired assign @study --expect $registration
$study += @("--expect", "绑定时的 pin")
python -B -m frontends.paired evaluate @study --inputs examples/synthesis/paired-inputs.json
$result = "评价时的 result"
python -B -m frontends.paired audit @study
python -B -m frontends.paired replay @study --result $result
```

五个公开样本均在 `seen` 中，`population` 为 `public`。改为 `held_out` 后，与已登记样本重合的实例会被拒绝。评估方还需独立核实接触史、改名污染和登记时间。数据库保留完成轮次的原始参数，须限制访问。

各程序枚举允许的动作路径，无随机抽样。仅当一对程序在同一输入上均完整通过，才比较两者最差路径的目标值。损失为正表示退化，`worst_index` 从零开始。任一程序有反例或检查未完成时，评价与重放均返回 `incomplete` 和退出码 1。重放成功还须核对 `replayed` 为真且结果摘要相同。中断后用 `audit` 核对已记录与缺失的次数。中断前的记录不能用于宣称达标。

**限制整项调用次数。** 在上面的 `freeze` 之前，把 `"--calls", "50"` 加入初始 `$study`，所有后续命令保留这两个参数。换用新的轮次名和数据库文件。每个样本的每个程序最多进入解释器 50 次。分支探测、终点检查和终点重放各算一次。原先的路径数、单次执行和枚举上限继续生效。

核对 `work.spent` 等于 `forks`、`terminals` 和 `replays` 之和。五个公开样本应共使用 74 次。另开一轮设为 3 次时，10 项都超出可完成的预算，4 个终点未重放。两轮都返回 `incomplete`，前者含保证反例，后者没有可比较的目标值。省略 `--calls` 使用旧协议。

**跨轮核对接触史。** 在新数据库中使用计费协议。沿用上例最初的 `$study` 参数，去掉后来追加的清单、数据库和摘要。以下演练每轮只使用公开样本。正式评价时由评估者在冻结后选题，并在其受控环境单独制作和保管[样本清单](../../frontends/contact_panel.py)。样本清单和数据库都不能公开。

```powershell
$study += @("--calls", "50", "--history", "initial")
python -B -m frontends.paired freeze @study
$registration = Read-Host "冻结登记的 registration"
$panel = ".tools/panel-$([Guid]::NewGuid()).json"
$db = ".tools/contacts-$([Guid]::NewGuid()).sqlite"
python -B -m frontends.contact_panel --problem examples/two_machines.json --inputs examples/synthesis/paired-inputs.json --output $panel
$study += @("--db", $db, "--panel", $panel)
python -B -m frontends.paired assign @study --expect $registration
$pin = Read-Host "本轮 pin"
$head = Read-Host "独立保管的最新 head"
$study += @("--expect", $pin, "--head", $head)
python -B -m frontends.paired evaluate @study --inputs examples/synthesis/paired-inputs.json
$result = Read-Host "评价的 result"
python -B -m frontends.paired audit @study
python -B -m frontends.paired replay @study --result $result
```

**登记已见输入。** 跨轮模式下，`--training` 指向按策略 `seen` 顺序排列的已见输入数组。上例可在 `freeze` 前把 `three_equal.json`、`empty.json` 两条记录依次放在五个公开样本之前。用新的轮次和数据库执行上例，所有步骤均保留此参数。

```powershell
$known = ".tools/known-$([Guid]::NewGuid()).json"
$rows = @((Get-Content examples/analysis/three_equal.json -Raw | ConvertFrom-Json),
          (Get-Content examples/analysis/empty.json -Raw | ConvertFrom-Json))
$rows += Get-Content examples/synthesis/paired-inputs.json -Raw | ConvertFrom-Json
ConvertTo-Json -InputObject $rows -Depth 8 | Set-Content -Encoding ascii $known
$study += @("--training", $known)
```

`plan.training` 应有七行。缺项、多项、乱序或拿特征表替代输入都无法登记。若本轮或以往公开轮次只声明了已见标识，须在登记留出题之前补齐对应输入。未补齐或发现留出题与已见样本特征相同，`assign` 返回 `E_SPLIT`。普通配对模式只检查标识。已见输入与留出题须分开保管，不得把留出题传给 `--training`。

下一轮沿用同一数据库，换轮次名。将 `--history` 的值改成上一轮登记后的 `head`。原轮次重放仍用冻结时的 `--history` 和本轮的 `pin`，另通过 `--head` 给出整本台账的最新摘要。不要把旧轮次的 `--db` 和 `--panel` 传入新轮的 `freeze`。登记失败时保留原记录。已登记的留出样本在输入读取失败后仍不能再次分配。

**限制单项用时。** 在跨轮接触演练的 `freeze` 前另加 `$study += @("--slot-ms", "1000")`，各步都保留该参数。可用新轮次把时限改为 1 毫秒，沿用已登记的接触史。必须同时设置 `--history` 和 `--calls`，全轮登记的调用上限之和最多 100,000。旧计费器的登记按原清单重放。

核对 `work.expired` 的超时项数、`work.observed_ns` 的总观测时间和 `work.excess_ns` 的超出时间。时限只在解释器每次返回并完成本次记账后检查。超时项不参与目标比较，仍列入尝试总数。重放前先核对外存结果标识，再依照当时记录的时间点重算，不使用新机器的时钟替代历史读数。

### 2.25 联合搜索与原问题复验

运行 `python -B -m frontends.research` 可查看两条加权顶点覆盖路径。附加 `--withdraw round.0.optimal` 撤销松弛最优性前提，核对保留的下界和原始对偶路径重新生成的 Lean 证明。参见[联合搜索](../legacy/p5/joint-search.md)。

### 2.26 分配模型检索与重构

运行 `python -B -m frontends.reformulate --opening examples/production/opening.json --compare` 可检索费用流方法，对照开班分支和去掉固定费用的松弛，并独立核验原排程的两个目标。参见[分配模型检索与重构](../legacy/p5/reformulation.md)。

### 2.27 共享预算与协同求解

运行 `python -B -m frontends.cooperate --case repair1` 可查看启发式解与独立下界如何满足质量要求。用 `python -B -m frontends.cooperate --study --replay examples/portfolio/results.json` 重放三档规模试验。只有原始报告与登记过的任务模板可使用[历史来源绑定](../legacy/README.md#13-仿射模型变换开发基线)，新的实验使用当前规则来源。参见[协同求解与分级试验](../legacy/p5/portfolio.md)。

**双向有限盒协同。** 对同一份[计划](../../examples/portfolio/boxes.json)，按名册依次生成候选或全域覆盖。保存输出的 `digest`，在另一进程中用原问题、数据和计划重放。可改用 `examples/two_machines.json` 和 `legacy/models/five_jobs.json`，另建归档。

```powershell
$plan = "examples/portfolio/boxes.json"
$file = Join-Path ".tools" ("boxes-" + [Guid]::NewGuid() + ".json")
python -B -m frontends.exchange examples/knapsack.json $plan --data examples/items.json --save $file
$expected = Read-Host "独立保存的归档标识"
python -B -m frontends.exchange examples/knapsack.json $plan --data examples/items.json --replay $file --expect $expected
```

`quality` 表示达到约定误差，`optimal` 表示可行值与全域界相等。查看 `providers`、`attempts` 和 `pending` 分辨最佳来源、已用次数和未启动项。重放会重新生成所有已尝试的决策与证明，沿用记录的时刻。计时范围与限制见[证据合并接口](../detailed-design.md#117-证据合并接口和作用域)。

若要限制候选和覆盖证明的累计大小，将 `$plan` 改为[容量计划](../../examples/portfolio/boxes-limited.json)，用新路径重跑。第二版的 `payload_bytes` 限 1 至 4,194,304 字节。示例设置 1,024 字节。两题都应保留首个可行决策。查看 `payload` 核对已用额度和余额。第二次尝试应为 `payload_limit`，未核验该覆盖，后两项未启动。问题、参数、计划分别按 1 MiB 模块读取，完整报告按 16 MiB 重放。写出前核对完整编码，已有文件不能覆盖。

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

**核对扩展来源。** 在可信本地检出中从独立保存的[清单](../legacy/README.md)取得该版本的基线摘要。下列命令只生成待复核范围，检查文件来源、字节摘要、依赖、解释器与预算后，另行取得批准摘要。示例使用尚不存在的输出路径。

```powershell
$pin = Read-Host "受保护源码摘要"
$cover = "examples/p7/cover"
$task = @("--baseline", $pin, "--model", "$cover/model.json", "--data", "$cover/path.json",
          "--analysis", "$cover/offline.json", "--contract", "$cover/twice.json",
          "--program", "$cover/matching.orp", "--fuel", "100000", "--limit", "100000")
python -B -m checks.extension @task --review --save .tools/match-scope.json
$approval = Read-Host "独立复核后的范围摘要"
python -B -m checks.extension @task --expect $approval --save .tools/match-run.json
python -B -m checks.extension @task --expect $approval --replay .tools/match-run.json
```

用 `--withdraw` 逐项传入当前撤回的 SHA-256 摘要。撤回范围、基线、完整清单、解释器或任一输入都会在解析扩展前拒绝执行和重放。改跑精确法时用 `exact.orp` 和 `examples/contracts/family_optimal.json`，重新复核并另存回执。单次执行不证明全输入族。外部批准和撤回记录由宿主管理。

### 2.34 加权覆盖的两条证明路径

运行 `python -B -m tests.p7.weighted` 可核验原始对偶程序族、条件舍入定理及小图穷举。第三轮基线见[加权覆盖](../legacy/p7-public/p7.md#6-第三轮冻结与加权覆盖)。运行 `python -B -m tests.p7.rounding --witness examples/p7/rounding/triangle.json` 可直接复算[参数化舍入及原保证](../legacy/p7-public/p7.md#7-从-lp-证书到参数化舍入程序)。

### 2.35 公开作业车间基准与跨问题方法迁移

运行 `python -B -m tests.p7.jobs` 重放两种调度程序、窗口下界、B03 证书检索与消融。运行 `python -B -m tests.p7.dispatch_repair` 可重现失败后的 32 组参数搜索与分开记录的重测。运行 `python -B -m tests.p7.jsp_replay` 可从归档的两份报告独立复算 52 次执行。运行 `python -B -m tests.p7.jsp_audit` 可重算四组选型和公开留出评价。历史轨迹核对要求与原报告相同的解释器版本及基础模块，`trace_binding` 列出[当前和历史轨迹的对应关系](../legacy/README.md#40-m1-完整回归对照与历史调度轨迹)。参见[公开题目、验收门槛和失败记录](../legacy/p7-public/benchmarks.md)。

**跨环境核对观测。** 在同一解释器上新生成的两份报告可传给 `tests.p7.jsp_replay --primary <主报告> --repair <修复报告>`。核对历史观测时，从独立保管的原始字节和当前源码清单取得四个标识。前两项依次为 `tests/p7/receipts/jsp-report.json`、`jsp-repair.json` 的文件 SHA-256。后两项是本次 `checks.freeze` 已复核的 `baseline` 和 `current`，后者包括扩展。脚本按固定位置读取数据，输出到新文件。

```powershell
$primary = Read-Host "历史主报告 SHA-256"
$repair = Read-Host "历史修复报告 SHA-256"
$base = Read-Host "受保护清单标识"
$source = Read-Host "完整源码标识"
$file = Join-Path ".tools" ("jsp-" + [Guid]::NewGuid() + ".json")
$inputs = @("--primary", $primary, "--repair", $repair, "--baseline", $base, "--source", $source)
python -B -m checks.jsp_platform @inputs --create $file
$expected = Read-Host "独立保存的对照标识"
python -B -m checks.jsp_platform @inputs --replay $file --expect $expected
```

[复核器](../../checks/jsp_platform.py)重做主试验、追加预算、全部调参和重测，再次执行每条轨迹以核对两个运行时下的摘要。另核对 B03 的两条执行和证明，Lean 发布版与提交必须一致。两个运行时的标识各自保留。历史计时、隔离顺序及未见题能力待独立验证，旧平台的严格重放要求不变。

### 2.36 OR-Library 容量选址

按[数据获取与重放](../legacy/p7-public/facility.md#6-复现和负例)准备 `cap41.txt`。运行 `python -B -m tests.p7.facility .tools/cap41.txt` 生成主试验报告。`--extended` 使用追加预算，`--replay` 只检查对应预算的已有报告。运行 `python -B -m unittest tests.test_p7_facility` 可离线复查小实例。运行 `python -B -m tests.p7.opening .tools/cap41.txt .tools/cap41-primary.json` 可用 Lean 重放主试验的[开仓费用](../legacy/p7-public/facility.md#5-lean-核验了哪些命题)。

### 2.37 分支规则对照与下界合成

按照[九题对照](../legacy/p7-public/facility.md#73-再现实验)下载数据，运行 `python -B -m tests.p7.facility_pair .tools` 比较按编号与费用差分支的规则。三份流报告备齐后，运行 `python -B -m tests.p7.facility_audit .tools` 复算归档摘要。单独核验分支覆盖可运行 `python -B -m tests.p7.branch_cover .tools .tools/paired-location-results.json --paired`。

### 2.38 网络证书、原整数模型定理和跨算法合并

先按[选址复现步骤](../legacy/p7-public/facility.md#6-复现和负例)准备两份流报告。运行 `python -B -m tests.p7.flow_proof .tools` 核验不同网络的流最优性。运行 `python -B -m tests.p7.shipping .tools --replay tests/p7/receipts/ship-cap41.json` 从原模型重建 40 个叶子证明并核对回执。使用[九题报告](../legacy/p7-public/facility.md#73-再现实验)运行 `python -B -m tests.p7.facility_merge .tools .tools/paired-location-results.json` 可合并两份完整预算的不同证据。

### 2.39 固定预算选型与费用变化的评价

按[固定预算对照说明](../legacy/p7-public/facility-selection.md#4-如何重放)准备输入和已冻结的选型回执。运行 `python -B -m tests.p7.facility_results .tools` 对比完整试验证据与归档摘要。该命令只使用已保存的流报告。运行 `python -B -m unittest tests.test_p7_facility_holdout` 可离线复查预算、前缀和失败记录。

### 2.40 固定决策与语义对应

在仓库根目录使用已安装 Lean 工具链的 Python 环境。下列命令分别检查最小化、情景扩展、最大化与共同排程。每条命令重建 Lean 模块，输出 JSON。

```powershell
python -B -m frontends.semantics examples/semantics/production.json
python -B -m frontends.semantics examples/semantics/expanded.json --prior examples/semantics/production.json
python -B -m frontends.semantics examples/semantics/knapsack.json
python -B -m frontends.semantics --allocation A B
python -B -m frontends.semantics --allocation B C
```

原需求的最优值为 15，扩展后为 18。`transfer` 中旧下界有效、旧点失败，仍需更紧的界。背包的最大值为 15。A 与 B 不能共用排程，B 与 C 有一个共同排程。本节旧入口的 `projection` 保存原模型上的检查，`receipt` 仅证明简化任务。若需原分配上的存在或无解结论，使用[统一任务入口](#261-核对共同排程)。

```powershell
python -B -m frontends.semantics examples/semantics/expanded.json --candidate examples/semantics/production.json
python -B -m frontends.semantics examples/semantics/production.json --require-proved-translation
python -B -m unittest tests.test_semantics
```

前两条预期退出码为 1。首条返回 `E_WITNESS`，在 `diagnostic.path` 指出 `/scenarios/1`，`reason` 为 `missing`。在可信进程内查看异常的 `expected`，可见旧点在 `d12` 的供给 10 小于 12。若将原文件第一行约束的 `sense` 从 `ge` 改为 `le` 后作为候选提交，`path` 指向 `/scenarios/0/rows/0/sense`，`target` 指向 `/constraints/0`，`relation` 为 `reversed`。

`E_PROVENANCE` 表示数值对照未发现差异但缺少一致的规则来源。`E_TRUST` 表示输入翻译仍有待证环节。内核拒绝产生 `E_KERNEL`。文件或工具链不可用、超时等返回 2。成功返回 0，包括已证不可行。

把成功输出保存为 UTF-8 JSON，原命令追加 `--replay 文件路径` 即可重建并逐字段比对。重放时仍须给出相同的原输入与 `--prior` 参数。

```powershell
$receipt = Join-Path $env:TEMP "orproof-fixed.json"
python -B -m frontends.semantics examples/semantics/production.json | Set-Content -Encoding ascii -Path $receipt
python -B -m frontends.semantics examples/semantics/production.json --replay $receipt
```

**定位不可约冲突。** 在原固定决策任务后加 `--conflict`。重放时保留该选项。命令沿用原变量域、情景和规则名称，输出 `conflict.members` 中的每个决策只为移除对应条款后的子集作证。完整任务可行时只报告 `feasible`，原任务结论见 `status`。

```powershell
$inputFile = "examples/tasks/periods-ab-model.json"
$file = Join-Path ".tools" ("conflict-" + [Guid]::NewGuid() + ".json")
python -B -m frontends.semantics $inputFile --conflict | Set-Content -Encoding ascii -Path $file
python -B -m frontends.semantics $inputFile --conflict --replay $file
python -B -m frontends.semantics examples/tasks/periods-bc-model.json --conflict
```

**核对前后快照。** 主参数为当前文件，`--transition` 指向前一份原文。两份文件必须是变量声明、顺序和单位相同的固定决策最优任务。该选项可和 `--conflict` 一起使用，不能和 `--prior` 混用。

```powershell
$before = "examples/semantics/production.json"
$now = "examples/semantics/expanded.json"
$file = Join-Path ".tools" ("transition-" + [Guid]::NewGuid() + ".json")
python -B -m frontends.semantics $now --transition $before | Set-Content -Encoding ascii -Path $file
python -B -m frontends.semantics $now --transition $before --replay $file
python -B -m frontends.semantics $before --transition $now
```

查看 `transition.changed_rules` 和 `changed_objective` 定位变化。`lost` 是旧可行而新不可行的决策，`gained` 反之。查看 `recheck` 核对原方案的当前费用和违规条款，查看 `retained` 确认哪些原结论可以保留。此入口不会发布或回退方案。

`transition.prior_status.status` 描述前一版最优方案在当前任务上的表现。`still_optimal` 表示仍然最优，即使当前返回了另一组并列决策。`dominated` 表示仍可行，但能由 `witness` 改善 `gap` 个目标单位。例如反向放宽需求后，从 $[6,0]$ 改为 $[5,0]$ 可节约 3 元。`infeasible` 表示原方案违反当前约束，`unavailable` 表示前一版无解。

**从外部检查点恢复。** 以下[合成事件](../../examples/semantics/production-events.json)绑定仓库中 LF 版本的初始文件。先核对 `production.json` 的原始字节 SHA-256 与事件流 `origin` 一致。如果检出时自动转为 CRLF，应在新路径取出 Git 保存的原始文件，保留旧输入与旧摘要。下列命令只在新目录写入本机记录。

```powershell
$folder = Join-Path ".tools" ("events-" + [Guid]::NewGuid())
New-Item -ItemType Directory -Path $folder
$task = "examples/semantics/production.json"
$events = "examples/semantics/production-events.json"
python -B -m frontends.fixed_events $task $events --stop 2 --state "$folder/log.db" --output "$folder/prefix.json"
$checkpoint = Read-Host "另存的前缀 checkpoint"
python -B -m frontends.fixed_events $task $events --state "$folder/log.db" --expect-state $checkpoint --output "$folder/full.json"
$expected = Read-Host "另存的完整报告 id"
python -B -m frontends.fixed_events $task $events --replay "$folder/full.json" --expect $expected
```

`--stop` 指累计消费条数，含重试。恢复非空日志须提供外存检查点。最后一条命令从初始输入重建全过程，无需读取数据库。诊断见各项 `outcome.receipt`，重试项只列首次处理位置。该命令仅支持可信本地合成输入，不能发出业务指令。

### 2.41 按反例增补情景

宿主输入保留全部情景。默认启用第一个情景，每轮加入首个违规情景。`--seed` 可指定其他非空初始子集，`--budget` 限制最多增加几个情景，`--max-cost` 为最小化最优任务增加不可变的费用上限。

```powershell
python -B -m frontends.separation examples/semantics/expanded.json --seed d10
python -B -m frontends.separation examples/semantics/expanded.json --max-cost 15
python -B -m frontends.separation --allocation A B
python -B -m frontends.separation --allocation B C
python -B -m unittest tests.test_separation
```

第一条先给出费用 15 的点，发现其违反 `d12`，修订后得到费用 18 的原任务最优点。第二条返回 `conflict` 及 `limitConflict` 的公理依赖。第三条判定不可行，第四条给出可行点。排程输出的 `trace` 针对简化模型，`projection` 保留原模型的 Python 对照。

Agent 可先查询未解义务，再把一条合法动作交给宿主重建。以下首条命令的预期退出码为 2。`--actions` 接受 JSON 数组，按顺序消费动作，剩余预算按默认规则执行。要让 Agent 每次只走一步，可将预算设为累计动作数。

```powershell
$task = "examples/semantics/expanded.json"
$frontier = python -B -m frontends.separation $task --budget 0 | ConvertFrom-Json
$actions = Join-Path $env:TEMP "orproof-actions.json"
$trace = Join-Path $env:TEMP "orproof-trace.json"
ConvertTo-Json -InputObject @($frontier.steps[0].allowed[0]) -Depth 8 | Set-Content -Encoding ascii -Path $actions
python -B -m frontends.separation $task --budget 1 --actions $actions | Set-Content -Encoding ascii -Path $trace
python -B -m frontends.separation $task --budget 1 --actions $actions --replay $trace
```

退出码 0 代表已核验的终局，包含费用冲突和不可行。1 表示拒绝，2 表示仍开放。`open` 时不运行全展开对照。`steps` 保存受限候选和界，供后续修订使用。只有 `answer` 能作为当前宿主的返回决策，采用仍须授权。`work` 记录搜索的目标求值、约束行判定、候选核验和修订次数。`reference` 是全展开对照，`proof.checked_solves` 另记 Lean 逐轮检查次数。以上计数不能直接推断运行时间。

### 2.42 仿射重构与单向松弛

使用含需求 10 和 12 的[整数例](../../examples/semantics/expanded.json)。默认后端为有限枚举，`--backend z3` 使用项目环境内的外部求解器提供候选。下面的命令保存并重放含原始求解记录的回执。

```powershell
$task = "examples/semantics/expanded.json"
$exact = "examples/semantics/complement.json"
$weak = "examples/semantics/relax.json"
$receipt = Join-Path $env:TEMP "orproof-map.json"
python -B -m frontends.fixed_map $task $exact --backend z3 --goal optimal | Set-Content -Encoding ascii -Path $receipt
python -B -m frontends.fixed_map $task $exact --backend z3 --goal optimal --replay $receipt
python -B -m frontends.fixed_map $task $weak --goal lower
python -B -m frontends.fixed_map $task $weak --goal optimal
```

最后一条预期退出码为 1，返回 `E_TRANSFER`。前一条允许传回下界 15。`refused` 保存解码点 $(5,0)$ 在需求 12 下的违反记录。精确路线用 $u=y$、$v=10-x$，目标改为最大化 $3v-5u$。目标解 $(0,4)$ 的收益为 12，原费用为 $30-12=18$，原解为 $(6,0)$。

- `--project` 接收按原变量命名的 JSON 对象。先验证其满足全部原规则，再将指定决策和编码写入 `reference.projection`。未指定时取原问题独立枚举的一个最优点作对照。
- `--candidate` 接收待核对的目标任务文件。与宿主重建结果有任何字段差异时返回 `E_TRANSLATION`。`--goal` 的可选值为 `inspect`、`lower`、`upper`、`feasible`、`optimal` 和 `infeasible`。
- `transfer` 保存可传回的结论，`proof.host_claims` 列出原问题声明。`observation` 保留后端记录。回放使用相同的宿主参数，重新检查证据。退出码 0 为核验通过，1 为拒绝，2 为求解、工具或预算问题仍开放。

```powershell
python -B -m unittest tests.test_fixed_map tests.test_transform tests.test_backend tests.test_reformulation
```

### 2.43 程序草稿与路径证明

核验时逐项比对声明名、公理表和审计输出。若报告自称成功但证据不一致，命令返回 `rejected` 和 `E_KERNEL`，退出码为 1。若后端超时，命令返回 `unknown` 和 `backend_timeout`，退出码为 2。文件、环境或其他运行错误导致无法核验时，原因为 `review_unavailable`。处理错误后可用相同参数重新核验。

固定[容量任务](../../examples/step_capacity.json)，依次检查同一个程序的五个版本。`--data` 给出运行回归输入。族定理量化全部合法容量。第二条命令从原始参数重建报告并与第一条的文件核对。

```powershell
$d = "examples/program/obligations"
$paths = @("$d/base.orp", "$d/unfilled.orp", "$d/prefer_two.orp", "$d/guard.orp", "$d/missing.orp")
$task = @("examples/step_capacity.json", "--contract", "examples/contracts/family_optimal.json",
          "--analysis", "examples/analysis/increments.json", "--data", "$d/inputs.json")
$save = Join-Path $env:TEMP "orproof-paths.json"
python -B -m frontends.obligations @task --program @paths --audit | Set-Content -Encoding ascii -Path $save
python -B -m frontends.obligations @task --program @paths --audit --replay $save
```

Table 2-43-1. 以首个程序为基准的检查结果。

| 程序 | 预期状态 | 可核对的结果 |
| --- | --- | --- |
| `base.orp` | `proved` | 10 个路径和选择器目标通过，容量 4 时默认动作序列为 1、1 |
| `unfilled.orp` | `blocked` | 评分 `?order` 未填，全路径定理保留，跳过执行 |
| `prefer_two.orp` | `proved` | 9 个目标保留，只重验选择器，容量 4 时默认动作变为 2 |
| `guard.orp` | `open` | 保留初始化、度量非负及两个出口目标，容量 2 时出现 `E_NO_ACTION` |
| `missing.orp` | `open` | 缺少 `else`，容量 4 时默认执行通过，但动作 2 导致 `E_RANK` |

`--fuel` 控制每条具体执行的宿主工作预算，默认 1000。每个输入最多探索 64 条执行，出口检查使用 1000 的枚举限制。运行预算耗尽时查看 `cases` 中的 `unknown` 及见证。族定理仍单独报告，不能据此声称具体执行已完成。

报告中的 `revisions` 按参数顺序排列。[字段含义](../language/proofs.md#5-分开核验路径与选择器)区分数学声明、证据复用和具体执行。这里只要一个版本尚未完成，整组就返回 2，所以两条命令均预期返回 2。仅传入 `base.orp` 和 `prefer_two.orp` 时预期返回 0。报告不匹配时返回 1 和 `E_REPLAY`。

```powershell
python -B -m unittest tests.test_obligations
```

#### 2.43.1 核验单循环执行路径与步数

[任务清单](../../examples/program/obligations/execution.json)绑定问题、合同、分析、回归输入和原程序。从独立保管的[源码清单](../legacy/README.md#153-从契约生成近似保证)取得 `ORPROOF_BASELINE`，在仓库根目录选择空闲路径。首次执行后另存标准输出中的 `digest`，重放时将其设为 `ORPROOF_EXPECT`。

```sh
d=examples/program/obligations
report=.tools/prefer-two-paths.json
python -B -m frontends.path_execution run "$d/execution.json" --candidate "$d/prefer_two.orp" --baseline "${ORPROOF_BASELINE:?}" --report "$report"
python -B -m frontends.path_execution replay "$d/execution.json" --candidate "$d/prefer_two.orp" --baseline "${ORPROOF_BASELINE:?}" --report "$report" --expect "${ORPROOF_EXPECT:?}"
```

两条命令同时去掉 `--candidate` 和参数并换用新报告路径，可核验原程序。核对 `study.revisions` 中的增量与冷启动审查，再对照 `cases` 的全部路径和首选执行。容量 4 时，换评分前后都有两条路径，默认执行从 12 步变为 8 步。[程序族上界](../language/proofs.md#51-单循环执行路径与步数)均为 34 步、18 次写入，容量 4 的默认写入次数从 6 降为 4。换用 `guard.orp`、`missing.orp` 或 `unfilled.orp` 时，当前版本仍有未闭合的目标，返回 `E_PROOF`。未覆盖所有具体路径时也不签发回执。

### 2.44 从比例保证反推程序和证明

[容量例](../../examples/gap/capacity.json)的原算法选取 24 个单位，每个单位费用为 5。三条需求分别至少为 10、11、12。原点可行，初始下界只使用需求 10。[加权覆盖例](../../examples/gap/cover.json)有两条相邻边，初始程序选择两个端点。下面两条命令对每项任务运行全部默认路线。

```powershell
python -B -m frontends.gap examples/gap/capacity.json
python -B -m frontends.gap examples/gap/cover.json
```

下面先用 3 次规则尝试查询基线。第一条 Python 命令预期退出码为 2。取容量例的第四个动作，同时加强下界并修改程序。保存和重放预期退出码均为 0，原始费用 120 降到 110，下界由 50 升到 55。

```powershell
$model = "examples/gap/capacity.json"
$inspect = python -B -m frontends.gap $model --budget 3 | ConvertFrom-Json
$actions = Join-Path $env:TEMP "orproof-gap-actions.json"
$receipt = Join-Path $env:TEMP "orproof-gap-result.json"
ConvertTo-Json -InputObject @($inspect.allowed[3]) -Depth 12 | Set-Content -Encoding ascii -Path $actions
python -B -m frontends.gap $model --actions $actions | Set-Content -Encoding ascii -Path $receipt
python -B -m frontends.gap $model --actions $actions --replay $receipt
```

- `--actions` 接收按优先顺序排列的数组，空数组只检查原方案。`--withdraw initial` 撤销初始界证据，仍能用增加需求 12 的独立证据核验原程序。详见[补丁格式和权限](agent.md#7-选择比例搜索动作)。
- `--budget` 默认允许 64 次研究规则尝试。`work` 单列程序执行、补丁、语句步数、松弛模型枚举点、约束行判定和比较次数。`graph.frontier` 保留预算不足时尚可执行的规则。`--replay` 从原输入重新构建并核对完整报告。
- 退出码 0 表示至少一条路线的原保证通过 Lean 核验。1 表示输入、授权、重放或核验被拒。2 表示仍开放。`proof.comparisons` 区分已证比例与当前证据不足。`scan_checks` 单列自动扫描的结果与定理。默认选择首个达标方案，所有比较结果仍可查看。

```powershell
python -B -m unittest tests.test_gap tests.test_research
```

### 2.45 中断和恢复比例研究会话

[示例客户端](../../examples/agent/gap.py)通过 `frontends.agent --gap` 收发 JSON Lines。以下两次调用使用不同进程。第一次检查基线、提交候选列表并执行一步，第二次带上第一次输出的检查点恢复，继续到队列耗尽。

```powershell
$db = Join-Path $env:TEMP ("orproof-gap-" + [guid]::NewGuid().ToString() + ".sqlite")
$task = "examples/gap/capacity.json"
$first = python -B examples/agent/gap.py $task --state $db --budget 13 --pause | ConvertFrom-Json
$last = python -B examples/agent/gap.py $task --state $db --budget 13 --resume $first.checkpoint | ConvertFrom-Json
$last.routes | Select-Object name, status, saved_cost, raised_lower
```

`$first.spent` 应为 4，`$last.spent` 应为 13，`$last.remaining.rules` 应为 0。换成 `examples/gap/cover.json` 时新建状态库，并将两条命令中的预算都改成 9。两例均应得到 `proved`。完整报告的 `digest` 可用于与另一份连续运行结果比较。`checkpoint` 绑定命令历史，分段方式不同时可以不同。

手动接入时使用[协议指南](agent.md#8-中断恢复与累计预算)。恢复需要原数据库和相同的宿主设置。检查点应和数据库分开保存。重复提交旧游标、已消费票据或跨任务日志都会被拒绝。

```powershell
python -B -m unittest tests.test_gap_session
```

### 2.46 比较算法和证明成本

使用相同输入运行三组算法。每组分别运行完整配置、关闭知识检索、关闭跨路线证明复用、关闭情景增补四种配置。两道题共 24 次独立核验。报告需要新文件名，建议保存在仓库之外。默认每次最多 64 次规则尝试、120 秒、每进程 4 GiB。可通过 `--rules`、`--wall-ms`、`--memory-bytes` 统一调整。

```powershell
$report = Join-Path $env:TEMP ("orproof-ablation-" + [guid]::NewGuid().ToString() + ".json")
$tasks = @("examples/gap/capacity.json", "examples/gap/cover.json")
python -B -m frontends.gap_ablation @tasks --output $report
$r = Get-Content -LiteralPath $report -Raw -Encoding utf8 | ConvertFrom-Json
$r.evidence.summary.arms
$r.evidence.summary.contrasts.'parameter/full -> structure/full'
python -B -m frontends.gap_ablation @tasks --replay $report --output "$report.replay.json"
python -B -m unittest tests.test_gap_ablation
```

`evidence.cells` 与 `observations` 按下标对应。先读 `status` 和 `evidence.result.best`，再从 `rows` 对照每条路线的节约费用、下界增量和执行步数。`trace.graph` 保存失败位置和工作记录，`plan.lookups` 保存实际检索。运行中断可能只有部分记录。`times.curve` 是搜索时的可行费用，`certified_ns` 是整组通过证明的时刻。各计时单位为纳秒。

配对差值按箭头右侧减左侧，费用差为负表示更便宜。没有共同达标题时 `deltas` 为 `null`。退出码 0 表示所有实验完成，允许有未达标的题。退出码 1 表示输入或重放被拒绝，2 表示中断或读写失败。参见[实验定义](../detailed-design.md#85-比例保证下的受控实验)。

### 2.47 比较自动重构与直接求界

使用 `--reformulation` 运行独立对照。每题对原程序、仅调参数、允许结构编辑三组分别开启和关闭自动重构。其他研究动作相同。下例共 12 次独立核验。重放需要再次提供两道原题、相同预算和同一开关。

```powershell
$report = Join-Path $env:TEMP ("orproof-map-" + [guid]::NewGuid().ToString() + ".json")
$tasks = @("examples/gap/capacity.json", "examples/gap/cover.json")
python -B -m frontends.gap_ablation @tasks --reformulation --output $report
$r = Get-Content -LiteralPath $report -Raw -Encoding utf8 | ConvertFrom-Json
$r.evidence.summary.reformulation | Format-Table mode, agreement, target_points, direct_points, extra_declarations
$r.observations[0].times.reformulation_ns
python -B -m frontends.gap_ablation @tasks --reformulation --replay $report --output "$report.replay.json"
python -B -m unittest tests.test_gap_reformulation
```

`agreement` 核对同一题每条路线的结论，双方都未达标时也可能一致。中断时该值为 `null`。发现差异或中断时命令以退出码 2 结束。报告中的 `target_points` 只计目标模型的枚举点，`overhead` 另列映射往返、回传检查和原题复算。`reformulation_ns` 是 `generation_ns` 中的分段耗时，不能再次加到总耗时。详细证明范围见[自动重构设计](../detailed-design.md#86-自动重构与原费用下界)。

### 2.48 重放生产决策事件

[42 条合成事件](../../examples/production/events.json)覆盖正常采用、承诺与反馈、产能变化、修复、撤销、时限和重复提交。先连续执行，再在第 17 条后停止，用外部检查点恢复。最后一次命令会将完整重算结果与第一份报告逐项比较。

```powershell
$files = @("examples/production/task.json", "examples/production/events.json")
$prefix = Join-Path $env:TEMP ("orproof-dispatch-" + [guid]::NewGuid().ToString())
python -B -m frontends.dispatch @files --output "$prefix-cold.json"
$first = python -B -m frontends.dispatch @files --state "$prefix.sqlite" --stop 17 --output "$prefix-first.json" | ConvertFrom-Json
python -B -m frontends.dispatch @files --state "$prefix.sqlite" --expect-state $first.checkpoint --replay "$prefix-cold.json" --output "$prefix-resume.json"
$r = Get-Content -LiteralPath "$prefix-resume.json" -Raw -Encoding utf8 | ConvertFrom-Json
$r.results | Select-Object id, at, @{Name="status";Expression={$_.outcome.status}}
python -B -m unittest tests.test_dispatch
```

`--stop` 给出累计消费条数。`--state` 保存逐条提交的 SQLite 日志。`--expect-state` 绑定上次外部保存的检查点。`--output` 只写新文件。输入或回放不符时退出码为 1，文件或工具链失败时为 2。退出码 0 表示本次重放通过核验。`release` 始终为 `withheld`。收到 `manual` 或 `withheld` 时，读取 `outcome.reasons` 及 `audit.failed_rules`。合成数据及审批均不能用于真实发布。各项结论见[生产示例](../examples/production.md#4-按事件重放一次产能变化)。

### 2.49 多种子分级规模实验

[预先登记的计划](../../examples/portfolio/repeated.json)包含三档规模、三个种子、三次重复和六种配置。先查看计划摘要，再重放[完整报告](../../examples/portfolio/repeated-results.json)。重放在本机重新核验证据，不启动原求解进程。

```powershell
$plan = "examples/portfolio/repeated.json"
$archive = "examples/portfolio/repeated-results.json"
$schedule = python -B -m frontends.cooperate --study --plan $plan --schedule | ConvertFrom-Json
python -B -m frontends.cooperate --study --plan $plan --expect-schedule $schedule.id --replay $archive
$r = Get-Content -LiteralPath $archive -Raw -Encoding utf8 | ConvertFrom-Json
$r.summary.tiers[1].contrasts.'flow -> cooperative'
$r.summary.tiers[2].arms.cooperative.within
python -B -m unittest tests.test_replication
```

重新测量时指定新路径。`--schedule --full` 可列出全部运行位置。`--expect-schedule` 要求计划摘要仍与预览一致。每次最多 2500 毫秒，其中 300 毫秒预留给核验。工作进程上限为 128 MiB。每次独立启动，完整执行需要数分钟。

```powershell
$output = Join-Path $env:TEMP ("orproof-scale-" + [guid]::NewGuid().ToString() + ".json")
python -B -m frontends.cooperate --study --plan $plan --expect-schedule $schedule.id --save $output
```

`calibrated` 表示小档穷举与费用流的最优值配对校准是否通过。`admitted` 表示时限内达标或最优的次数，`feasible` 包括超时前得到的可行解。配对差值为箭头右侧减左侧，`worse` 表示共同达标中的字典序退化。`first_feasible_ns`、`elapsed_ns` 等以纳秒计。参见[计费与配对规则](../detailed-design.md#119-分级规模实验与重复测量)。

**核对历史分母。** [独立入口](../../frontends/scale_review.py)要求另行保管的计划标识和测量摘要。下例使用仓库中的旧档，核对结果只能标记为 `historical_only`。

```powershell
$planId = "855993a3c45591162d5d5ecc7ecd9cb7fa818f2cd480cdd7ca9bb04cd538ed2a"
$observed = "ff7d7c42e617e3eba580a8971390ba18b560512c906a536ac80c104458669c7d"
$h = python -B -m frontends.scale_review history --plan $plan --expect $planId --archive $archive --digest $observed | ConvertFrom-Json
$h.contrasts.'flow -> cooperative'.worst_regression
$h.contrasts.'cooperative -> no_rewrite'.lost
```

**登记新实验。** 先保存登记文件和标识。正式评估时交由独立保管方记录标识与时间，再启动测量。使用支持原工作进程限额的环境。已有路径不覆盖。

```powershell
$base = Join-Path $env:TEMP ("scale-" + [guid]::NewGuid().ToString())
python -B -m frontends.scale_review register --plan $plan --output "$base-plan.json"
$pin = Read-Host "测量前另存的登记 id"
python -B -m frontends.scale_review run --registration "$base-plan.json" --expect $pin --output "$base-results.json"
$digest = Read-Host "测量后另存的 digest"
python -B -m frontends.scale_review review --registration "$base-plan.json" --expect $pin --archive "$base-results.json" --digest $digest --output "$base-review.json"
python -B -m unittest tests.test_registered_scale tests.test_replication
```

`rechecked` 表示核对完成。检查 `calibrated`、`outcomes` 和 `admitted` 判定校准和达标情况。配对中的 `worst_regression` 给出共同达标时最差的两级增量。没有共同达标或没有退化时为 `null`，须结合 `counts` 与 `lost` 判断。旧版报告不能补登为新实验。

### 2.50 核对有界整数 MPS 输入

首次验收采用 MIPLIB 3.0 的 `p0033`。从[登记文件](../../examples/miplib/p0033.json)读取[官方归档](https://miplib2010.zib.de/miplib3/miplib3.html)所列文件的地址。选择时要求纯二元、整数系数、至多 64 列和 64 条约束。归档索引未列明实例的再分发许可，仓库只提供获取说明、摘要和本地求出的见证。

```powershell
$entry = Get-Content -LiteralPath examples/miplib/p0033.json -Raw -Encoding utf8 | ConvertFrom-Json
$dir = Join-Path $env:TEMP ("orproof-mps-" + [guid]::NewGuid().ToString())
New-Item -ItemType Directory -Path $dir | Out-Null
$env:ORPROOF_P0033 = Join-Path $dir "p0033.mps.gz"
$receipt = Join-Path $dir "receipt.json"
curl.exe --fail --location --output $env:ORPROOF_P0033 $entry.url
if ($LASTEXITCODE) { throw "MIPLIB download failed" }
python -B -m frontends.mps --p0033 $env:ORPROOF_P0033 --save $receipt
python -B -m frontends.mps --p0033 $env:ORPROOF_P0033 --replay $receipt
python -B -m unittest tests.test_mps
```

预期结果为 `feasible_cost`，给定解的费用为 3089。最优性仍为 `open`。没有设置 `ORPROOF_P0033` 时，测试仅跳过需要外部数据的用例。其余测试使用自建文本，覆盖负下界、目标常数、最大化和错误翻译。

自备[整数 MPS 文件](../language/modeling.md#6-有界整数-mps-输入)时，执行 `python -B -m frontends.mps model.mps` 可只检查模型。`--candidate projected.json` 指定要核对的 `orproof.fixed.v1` 投影。`--witness point.json` 读取形如 `{"point":[2,0],"value":15}` 的给定解，坐标按 MPS 中的列顺序排列。`--require-proved-translation` 要求解码器与项提取都已证明，目前会被拒绝。

#### 2.50.1 复核 MIPLIB 2017 开发样本

先按上节准备 `p0033` 和临时目录。以[官方清单](https://miplib.zib.de/download.html)和[结构表](https://miplib.zib.de/tag_benchmark.html)为准，按[预登记规则](../../examples/p7/miplib/selection.json)复算名单。只在本地使用[六份指定模型](../../examples/p7/miplib/inputs.json)。仓库不分发模型或参考答案。测试程序本身不联网。

```powershell
$env:ORPROOF_MIPLIB_2017 = $dir
$selection = Get-Content examples/p7/miplib/selection.json -Raw -Encoding utf8 | ConvertFrom-Json
$files = Get-Content examples/p7/miplib/inputs.json -Raw -Encoding utf8 | ConvertFrom-Json
curl.exe --fail --location --output (Join-Path $dir "benchmark-v2.test") $selection.listing
if ($LASTEXITCODE) { throw "MIPLIB index unavailable" }
curl.exe --fail --location --output (Join-Path $dir "tag.html") $selection.metadata
if ($LASTEXITCODE) { throw "MIPLIB metadata unavailable" }
foreach ($item in $files.entries) {
    curl.exe --fail --location --max-filesize 5000000 --output (Join-Path $dir $item.filename) $item.url
    if ($LASTEXITCODE) { Write-Warning $item.filename }
}
$batch = Join-Path $dir "batch.json"
python -B -m tests.p7.miplib $dir --p0033 $env:ORPROOF_P0033 --save $batch
python -B -m tests.p7.miplib $dir --p0033 $env:ORPROOF_P0033 --expect $batch
python -B -m unittest tests.test_p7_miplib tests.test_mps
```

批次要求清单原始摘要、结构列、实例名集合和分层名单一致。压缩包或原文摘要错误、缺文件均记入 `unavailable`，保留六例分母并返回非零状态。原入口拒绝记入 `rejected`。命令正常结束只表示复核过程完成，须另看 `correspondence` 计数。对照例 `p0033` 单列。报告写入新文件，重放逐字段比较，包括当前源码和 Lean 版本。

在 `85fca7e` 上预期六例拒绝、零例缺失。[稀疏行换算](../language/modeling.md#65-精确换算稀疏行)的 53 项核验只覆盖宿主提交的算术。更换环境或版本请重建报告，保留原结果。未设置 `ORPROOF_MIPLIB_2017` 时跳过需要六份外部文件的单测。

#### 2.50.2 复核整数变量的隐含界

先按第 2.50.1 节取得输入。复用其中含非二元变量的纯整数组，保留原始入口的六例结果。用[已有候选](../../examples/p7/miplib/implied-box.json)重放时，Lean 从两份当前投影重新计算，不启动求解器。下列单测另行调用 Z3，直接从原文构造有理线性松弛，逐列检查能否超过上界至少一个单位。

```powershell
$proposal = "examples/p7/miplib/implied-box.json"
$receipt = Join-Path $dir "implied-box-receipt.json"
python -B -m tests.p7.implied_box $dir --replay $proposal --save $receipt
python -B -m tests.p7.implied_box $dir --replay $proposal --expect $receipt
python -B -m unittest tests.test_p7_implied_box tests.test_p7_miplib tests.test_mps
```

`gen-ip002` 的 `all_feasible` 覆盖全部可行点。`gen-ip054` 的 `no_worse_than_incumbent` 只约束不劣于给定点的可行点。后者的第 7 列没有全域上界。候选中 `coordinate` 从零开始，回执中的 `unbounded_column` 从一开始。详见[隐含界的条件](../language/modeling.md#66-从约束推出有限搜索范围)。

要重新寻找乘子和可行点，可把 `--replay $proposal` 换为 `--propose (Join-Path $dir "new-proposal.json")`，并为回执指定新路径。允许不同候选通过同一套证明。无证据时保留未决状态。不能用新候选覆盖旧回执。

#### 2.50.3 从稀疏整数原文重放定型任务

用第 2.50.1 节的六份模型和第 2.50.2 节的候选。下列开发命令把支持的输入编入原有定型任务，独立重读原文并核对[原始目标与定型语义](../detailed-design.md#11101-从稀疏整数约束到定型任务)。前两条命令关闭 Python 第三方包加载，不运行求解器。

```powershell
$proposal = "examples/p7/miplib/implied-box.json"
$fixed = Join-Path $dir "sparse-fixed.json"
python -B -S -m tests.p7.sparse_fixed --batch $dir --replay $proposal --save $fixed
python -B -S -m tests.p7.sparse_fixed --batch $dir --replay $proposal --expect $fixed
python -B -m unittest tests.test_p7_sparse_input tests.test_p7_sparse_fixed tests.test_p7_implied_box tests.test_p7_miplib tests.test_mps
```

`selected` 应为 6。两例通过给定点和对应检查，四例在 `unsupported` 中保留原因。缺少文件或摘要错误会使批次失败。无法证明的候选不能记为格式不支持。第 2.50.1 节的原始入口仍须独立复核。

对照[同版记录](../development-status.md#15-m2-同版运行记录)时分别读取 `results`、`unsupported` 和 `trust.optimum`。前两项应覆盖全部六例，互不重叠。当前只有 `gen-ip054` 和 `gen-ip002` 进入定型任务。两者都核对了最优解如何在两种表示间传递。要断言给定点最优，仍须在一侧证明没有更好的可行点。

对自己的[非负整数 MPS](../language/modeling.md#67-将整数搜索范围编入定型任务)可按以下方式生成候选和导出定型输入。将 `model.mps` 换成未压缩文件。生成候选需要 Z3。输出路径必须尚未使用。

```powershell
$one = Join-Path $dir "one-proposal.json"
$record = Join-Path $dir "one-receipt.json"
$task = Join-Path $dir "one-task.json"
python -B -m tests.p7.sparse_fixed --mps model.mps --propose $one --save $record --export $task
python -B -S -m tests.p7.sparse_fixed --mps model.mps --replay $one --expect $record
```

单文件回执的 `results.model.exported` 是导出文件的 SHA-256。`scaled_value` 除以 `scale` 即原目标值，`value` 按分子和正分母保存。请一起保留原文、候选、回执及导出文件。导出文件单独使用时只携带定型任务的可行性契约。

### 2.51 在 MPS 模型间传递界并恢复原解

先按[第 2.50 节](#250-核对有界整数-mps-输入)取得原始文件并设置 `ORPROOF_P0033`。下面的命令直接使用[给定点和有理乘子](../../examples/miplib/p0033-map.json)，只运行核验器和 Lean。省略 `--proposal` 和 `--replay` 时会调用 Z3 生成候选。

```powershell
$mapReceipt = Join-Path $env:TEMP ("orproof-map-" + [guid]::NewGuid().ToString() + ".json")
python -B -m frontends.symbolic_map --p0033 $env:ORPROOF_P0033 --goal recover --proposal examples/miplib/p0033-map.json --save $mapReceipt
python -B -m frontends.symbolic_map --p0033 $env:ORPROOF_P0033 --goal recover --replay $mapReceipt
python -B -m unittest tests.test_symbolic_map
```

两次输出的 `id` 应相同。`p0033` 的目标可行值为 4187，目标上界为 4755。映射回原问题时用 7276 分别减去这两个值，得到原可行费用 3089 和原下界 2521。`absolute_gap` 为 568。使用同一份乘子并将 `--goal` 改为 `optimal` 会得到 `E_GAP`。要重放不同的目标、输入或映射，需为对应任务另行生成回执。

自备未压缩文件时用 `model.mps` 替换 `--p0033 $env:ORPROOF_P0033`。`--plan` 可传入仿射映射，`--candidate` 可提供待比较的目标投影。只需要界时可在 `--proposal` 文件中只保留 `weights`，使用 `--goal bound`。具体格式见[变换与界证据](../language/modeling.md#61-变换与界证据)。

### 2.52 按原目标选择整数分支

先按[第 2.50 节](#250-核对有界整数-mps-输入)取得 p0033。以下命令用原始输入、根节点证据和[请求](../../examples/miplib/p0033-branch.json)核对[整棵证明树](../../examples/miplib/p0033-tree.json)，不启动求解器。

```powershell
$full = "examples/miplib/p0033-branch.json"
$proposal = "examples/miplib/p0033-map.json"
$history = "examples/miplib/p0033-tree.json"
python -B -m frontends.branch_bound --p0033 $env:ORPROOF_P0033 --proposal $proposal --request $full --replay $history
python -B -m unittest tests.test_branch_bound
```

预期 `required_target` 为上界 4676，最终 `original_bound` 为下界 2551，`gap` 为 538，`stop` 为 `budget_exhausted`。重放成功只说明已声明的证据成立。`met` 为假，原下界 2600 尚未证得。

**换平台后重新核验。** 上述严格重放要求 Lean 的完整版本文本一致。换到同一 Lean 发布版本和提交的其他目标平台后，用下列命令重建本机证据。保留上段的三个文件变量。原回执标识与本机[基线摘要](../legacy/README.md#170-跨问题结构迁移与引理复用)分别来自独立保存的记录。目录须为新路径。

```powershell
$parent = "f70a4e4286fbb17973bce3ca00d41ed07ef150648a5346061909415bb5fbaa40"
$core = "b0fec8e39a7537e424b3e98194c54e5fc23c8a88a271e1e036d8345cb4865de9"
$folder = Join-Path ".tools" ("rederived-" + [Guid]::NewGuid())
$inputs = @("--p0033", $env:ORPROOF_P0033, "--proposal", $proposal, "--request", $full)
$proof = python -B -m checks.branch_platform @inputs --archive $history --expect $parent --baseline $core --create $folder | ConvertFrom-Json
if ($LASTEXITCODE) { throw "本机重建失败" }
python -B -m checks.branch_platform @inputs --archive $history --expect $parent --baseline $core --replay $folder --expect-link $proof.link
python -B -m frontends.branch_bound @inputs --replay (Join-Path $folder "local.json")
```

`local.json` 是新生成的严格回执。`link.json` 记录两个平台的来源、工具链、模块和摘要。重放时从独立保管处提供 `--expect-link`。只有目标平台一项可改变，回执标识随之重新计算。版本、提交、证明模块或任一其他字段改变均拒绝。原回执的严格重放结论单独保留。

若已安装 Z3，可先执行第一个动作，再以新进程延续。沿用上段的三个文件变量。`--resume` 重验证据并执行新增动作，`--save` 只创建新文件。若求解器超时或返回了不同的乘子，新记录可能有不同的摘要。

```powershell
$job = Join-Path $env:TEMP ("orproof-branch-" + [guid]::NewGuid().ToString())
New-Item -ItemType Directory -Path $job | Out-Null
$first = Join-Path $job "first.json"
$prefix = Join-Path $job "prefix.json"
$last = Join-Path $job "last.json"
$r = Get-Content -LiteralPath $full -Raw -Encoding utf8 | ConvertFrom-Json
$r.actions = @($r.actions[0])
[IO.File]::WriteAllText($first, ($r | ConvertTo-Json -Depth 8), [Text.UTF8Encoding]::new($false))
python -B -m frontends.branch_bound --p0033 $env:ORPROOF_P0033 --proposal $proposal --request $first --save $prefix
python -B -m frontends.branch_bound --p0033 $env:ORPROOF_P0033 --proposal $proposal --request $full --resume $prefix --save $last
```

要让 Agent 从头选择，把请求的 `actions` 改为空数组。查看 `frontier` 中每个未完成叶节点的 `path`、`current`、`required` 与 `cuts`。向请求末尾追加动作，以前次 `--save` 保存的回执作为 `--resume` 输入。每次最多使用 `remaining_splits` 个动作。新证据不足时保留原有全域界。详见[请求字段与停止条件](../language/modeling.md#62-整数分支请求)。

### 2.53 增量核验整数分支

按[第 2.50 节](#250-核对有界整数-mps-输入)设置 `ORPROOF_P0033`。下面的[四条修订](../../examples/miplib/p0033-review.jsonl)来自相同的两层分支树，依次构建基线、清零右侧乘子、修改原费用要求、加强子界取整规则。每行都提供完整乘子，无需 Z3。

```powershell
$proposal = "examples/miplib/p0033-map.json"
$edits = "examples/miplib/p0033-review.jsonl"
$answers = Get-Content -LiteralPath $edits -Encoding utf8 |
    python -B -m frontends.branch_review --p0033 $env:ORPROOF_P0033 --proposal $proposal --compare --full |
    ForEach-Object { $_ | ConvertFrom-Json }
if ($LASTEXITCODE) { throw "branch review failed" }
$answers | ForEach-Object {
    [pscustomobject]@{
        Revision = $_.revision
        Lower = $_.result.original_bound.value
        Checked = $_.proof.checked_declarations
        Total = $_.proof.total_declarations
        Same = $_.proof.cold_match
    }
}
python -B -m unittest tests.test_branch_review
```

四次 `Same` 应均为真。重验的声明数依次为 70、12、5、23。第二次的下界低于第一次，表示旧证据已失效。目标是否达到要检查 `result.met`。`--compare` 对每个候选再做一次完整核验。省略该选项可只使用会话路径，此时 `cold_match` 为空。

要单独重放最后一条结果，导出完整回执和请求。新进程只读取数学候选与记录，重新生成证明。

```powershell
$dir = Join-Path $env:TEMP ("orproof-review-" + [guid]::NewGuid().ToString())
New-Item -ItemType Directory -Path $dir | Out-Null
$proof = Join-Path $dir "receipt.json"
$req = Join-Path $dir "request.json"
$last = $answers[-1].receipt
$utf8 = [Text.UTF8Encoding]::new($false)
[IO.File]::WriteAllText($proof, ($last | ConvertTo-Json -Depth 40), $utf8)
[IO.File]::WriteAllText($req, ($last.request | ConvertTo-Json -Depth 40), $utf8)
python -B -m frontends.branch_bound --p0033 $env:ORPROOF_P0033 --proposal $proposal --request $req --rule ceiling.v2 --replay $proof
```

[请求与返回字段](../language/modeling.md#63-整数分支证据的逐次修订)说明版本和预算。[证明依赖](../detailed-design.md#541-整数分支证明的增量核验)说明移除、失效与复用范围。

### 2.54 按权限修复分支证明

按[第 2.50 节](#250-核对有界整数-mps-输入)设置 `ORPROOF_P0033`。运行[示例客户端](../../examples/agent/branch.py)前选一个全新的日志路径。它通过 JSON Lines 与宿主交互，最后在另一个进程中恢复同一份日志。

```powershell
$state = Join-Path $env:TEMP ("orproof-branch-" + [guid]::NewGuid().ToString() + ".sqlite")
python -B -m examples.agent.branch --p0033 $env:ORPROOF_P0033 --state $state
if ($LASTEXITCODE) { throw "branch repair failed" }
python -B -m unittest tests.test_branch_agent
```

[宿主契约](../../examples/miplib/p0033-policy.json)固定下界目标 2600，允许修改 `R` 的行乘子。两次切分已在初始树中用完。客户端故意提交空数组，按诊断中的维数补入[第一条已知候选](../../examples/miplib/p0033-review.jsonl)的右侧乘子，再完整复验和撤销。六次输出的下界依次为 2521、2521、2551、2551、2521、2521。所有 `met` 均为假。最后两次的 `checkpoint` 相同。

自建客户端可用下面的命令读回当前结果。实际部署应由宿主在数据库外保管最近确认的 `checkpoint`，恢复时加上 `--expect-state` 和该值。修改契约不能续用原日志。

```powershell
$proposal = "examples/miplib/p0033-map.json"
$policy = "examples/miplib/p0033-policy.json"
'{"schema":"orproof.agent.v1","op":"inspect"}' |
    python -B -m frontends.branch_agent --p0033 $env:ORPROOF_P0033 --proposal $proposal --policy $policy --state $state
```

[宿主配置](../language/modeling.md#64-固定契约和叶节点权限)规定任务范围。[分支修订协议](agent.md#10-固定契约下的分支修订)说明如何读取待证目标、修改乘子、申请切分、核对预算和导出回执。

### 2.55 比较自主分支搜索

需要 Lean 和 Z3。使用[两变量整数模型](../../examples/agent/fork.mps)、[根证据](../../examples/agent/fork-proposal.json)和[固定策略](../../examples/agent/fork-trial.json)演示两组在一次切分后中断，再恢复并脱离原数据库重放。运行时保管登记摘要和各份报告摘要。输出文件必须是新路径。

```powershell
function Invoke-BranchTrial {
    $reply = python -B -m frontends.branch_trial @args
    if ($LASTEXITCODE) { throw ($reply -join " ") }
    $reply | ConvertFrom-Json
}
$dir = Join-Path $env:TEMP ("orproof-trial-" + [guid]::NewGuid().ToString())
New-Item -ItemType Directory -Path $dir | Out-Null
$base = @("--source", "examples/agent/fork.mps", "--registration", "$dir/plan.json")
$plan = Invoke-BranchTrial register @base --policy examples/agent/fork-trial.json --proposal examples/agent/fork-proposal.json
$base += @("--pin", $plan.pin)
$first = Invoke-BranchTrial run @base --state "$dir/state" --steps 1 --report "$dir/first.json"
$done = Invoke-BranchTrial run @base --state "$dir/state" --resume "$dir/first.json" --expect-report $first.digest --report "$dir/done.json"
$done.comparison
Invoke-BranchTrial replay @base --report "$dir/done.json" --expect-report $done.digest
```

预期 `first` 的比较状态为 `incomplete`，恢复后只有 `fractional` 达标，`original_gain` 为 6。`replay` 使用全新的临时日志，返回 `solver_calls` 为 0，性能观测单列为 `not_verified`。若非计划中断导致没有最新报告，在确认两组原始数据库都由宿主保管时，可用 `run` 的 `--recover` 代替 `--resume` 和 `--expect-report`。此方式无法识别整库回滚。日志不全时不要创建同名空库续跑。

按[第 2.50 节](#250-核对有界整数-mps-输入)准备 p0033。复用上面的函数与目录，用[另一份契约](../../examples/agent/p0033-trial.json)从空树开始。该例验证未改善和重复乘子被拒绝时的行为。

```powershell
$base = @("--p0033", $env:ORPROOF_P0033, "--registration", "$dir/min-plan.json")
$plan = Invoke-BranchTrial register @base --policy examples/agent/p0033-trial.json --proposal examples/miplib/p0033-map.json
$base += @("--pin", $plan.pin)
$done = Invoke-BranchTrial run @base --state "$dir/min-state" --report "$dir/min.json"
$done.comparison
Invoke-BranchTrial replay @base --report "$dir/min.json" --expect-report $done.digest
python -B -m unittest tests.test_branch_trial
```

两组的规则、预算和停止原因见[选择与报告字段](agent.md#11-自主选择分支与证明动作)。仅在两组都独立核验后解释差异。超时和后端版本可能影响新一轮候选。复核旧报告时使用登记的代码版本和原始输入。

### 2.56 从局部取等条件选择分支

先按[第 2.55 节](#255-比较自主分支搜索)运行原对照。这里复用它的 `$dir`、两份原登记及两份完成报告。登记和报告的摘要应由宿主在生成时分别保管。下例从刚运行的可信本地文件取回摘要，不能用于判断外部文件是否被替换。

```powershell
function Invoke-FaceTrial {
    $reply = python -B -m frontends.face_trial @args
    if ($LASTEXITCODE) { throw ($reply -join " ") }
    $reply | ConvertFrom-Json
}
function Get-StudyDigest($kind, $path) {
    python -B -c "import sys; from core.math import identity,load; print(identity(sys.argv[1],load(sys.argv[2])))" $kind $path
}
foreach ($case in "fork", "p0033") {
    if ($case -eq "fork") {
        $source = @("--source", "examples/agent/fork.mps")
        $parent = "$dir/plan.json"
        $old = "$dir/done.json"
    } else {
        $source = @("--p0033", $env:ORPROOF_P0033)
        $parent = "$dir/min-plan.json"
        $old = "$dir/min.json"
    }
    $parentPin = Get-StudyDigest "orproof.branch-trial.v1" $parent
    $base = $source + @("--registration", "$dir/$case-face.json")
    $reg = Invoke-FaceTrial register @base --parent $parent --parent-pin $parentPin
    $base += @("--pin", $reg.pin)
    $report = "$dir/$case-forced.json"
    $new = Invoke-FaceTrial run @base --state "$dir/$case.sqlite" --report $report
    $oldPin = Get-StudyDigest "orproof.branch-comparison.v1" $old
    $check = Invoke-FaceTrial replay @base --report $report --expect-report $new.digest --reference $old --reference-pin $oldPin
    $check.against
}
python -B -m unittest tests.test_face
```

`register` 固定原任务和新增代码，不读取旧结果。`run` 为新组单独建立数据库。若需要分段，在首次运行加 `--steps 1`。随后使用同一登记和数据库，传 `--resume`、上次报告路径、`--expect-report` 和上次返回的摘要，另用 `--report` 指向新文件。`replay` 省略 `--reference` 与 `--reference-pin` 时只重放第三组，加上两项时再重放原两组并比较。

按[理由字段](agent.md#12-从部分确定的坐标选择切点)查看取等证据。以 p0033 为例，首个 `choice.edit.column` 为 22，`choice.reason.analysis.rank` 为 20。核对结果时要区分“得到更强的界”和“达到所需保证”。两组对比见 `against` 中的 `original_gain` 与 `qualified`。

### 2.57 核验叶节点与坐标证明

沿用[第 2.56 节](#256-从局部取等条件选择分支)的 `$dir`、`Get-StudyDigest` 和两份本地可信报告。以下命令用原始输入重建编辑前的叶节点，保存[独立回执](../language/proofs.md#7-叶节点与坐标证明的对应)，再从头重放一次。保存时使用尚不存在的文件。自定义仿射方案须在两次调用中都传入原 `--plan` 文件。

```powershell
foreach ($case in "fork", "p0033") {
    if ($case -eq "fork") {
        $source = @("--source", "examples/agent/fork.mps")
    } else {
        $source = @("--p0033", $env:ORPROOF_P0033)
    }
    $reg = "$dir/$case-face.json"
    $report = "$dir/$case-forced.json"
    $receipt = "$dir/$case-link.json"
    $pin = Get-StudyDigest "orproof.face-trial.v1" $reg
    $digest = Get-StudyDigest "orproof.face-report.v1" $report
    $base = $source + @("--registration", $reg, "--pin", $pin,
        "--report", $report, "--expect-report", $digest)
    python -B -m frontends.face_link @base --save $receipt
    if ($LASTEXITCODE) { throw "生成回执失败" }
    python -B -m frontends.face_link @base --replay $receipt
    if ($LASTEXITCODE) { throw "重放回执失败" }
}
python -B -m unittest tests.test_face_link
```

若使用已解包的重放包，可直接运行 `--replay`。登记和报告分别在 `forced/<case>-reg.json` 和 `forced/<case>-result.json`，回执在 `links/<case>.json`。使用宿主保管的登记与报告摘要核对 `forced/<case>-pin.txt` 和 `forced/<case>-digest.txt`。仅从待查文件重算摘要不能确认来源。包内不含原始 MPS 输入，仍需提供与实验一致的原文。

预期 `status` 为 `checked`，`solver_calls` 为零。两变量例的根节点有 2 个坐标结论。p0033 的根节点与修复后的左子节点各有 13 个。命令只输出摘要，完整证明依赖见保存的 JSON。若历史中没有条件切分，返回 `E_EMPTY`。遇到 `open` 时保留未完成状态，不能把核验中断解释为反例。

### 2.58 检索研究方法与追踪撤销影响

沿用[第 2.56 节](#256-从局部取等条件选择分支)在本机生成的登记、报告、`$dir` 和 `Get-StudyDigest`。下面先保存方法实例，再用撤销定理的清单重放。输出文件须使用新路径。自定义仿射方案须提供原 `--plan`。核验外来文件时使用独立保管的摘要。

```powershell
$changes = "$dir/withdraw-rule.json"
'{"withdrawn":["integer_exclusion@1"],"replace":{}}' | Out-File -LiteralPath $changes -Encoding ascii -NoClobber
foreach ($case in "fork", "p0033") {
    if ($case -eq "fork") {
        $source = @("--source", "examples/agent/fork.mps")
        $reference = "$dir/done.json"
    } else {
        $source = @("--p0033", $env:ORPROOF_P0033)
        $reference = "$dir/min.json"
    }
    $reg = "$dir/$case-face.json"
    $report = "$dir/$case-forced.json"
    $saved = "$dir/$case-methods.json"
    $pin = Get-StudyDigest "orproof.face-trial.v1" $reg
    $digest = Get-StudyDigest "orproof.face-report.v1" $report
    $refPin = Get-StudyDigest "orproof.branch-comparison.v1" $reference
    $base = $source + @("--registration", $reg, "--pin", $pin,
        "--report", $report, "--expect-report", $digest,
        "--reference", $reference, "--reference-pin", $refPin)
    python -B -m frontends.branch_methods @base --save $saved
    if ($LASTEXITCODE) { throw "方法核验失败" }
    python -B -m frontends.branch_methods @base --replay $saved --changes $changes
    if ($LASTEXITCODE) { throw "撤销核验失败" }
}
python -B -m unittest tests.test_branch_methods
```

两次命令均在新会话重放三组历史行为，要求 `solver_calls` 为零。`--changes` 只计算当前清单对旧实例的影响。`--replay` 同时要求保存的完整回执与重新生成的内容一致。撤销 `integer_exclusion@1` 会使两变量例的一个实例和 p0033 的两个实例失去依据。原报告仍可重放。字段解释见[方法实例与撤销](agent.md#13-方法实例与撤销)。

若使用已解包的重放包，沿用[第 2.57 节](#257-核验叶节点与坐标证明)的登记和报告。原两组报告使用 `baseline/<case>-result.json` 及对应的 `-digest.txt`。直接用 `--replay methods/<case>.json` 和 `--changes methods/<case>-changes.json` 检查包内的两项变更。两变量例移除第一行，p0033 以根乘子替换左侧乘子。原始 MPS 输入仍需另行提供。

### 2.59 在切分前核验严格整数界

沿用[第 2.56 节](#256-从局部取等条件选择分支)的 `$dir`、`Get-StudyDigest`、两份登记和第三组完成报告。新组单独登记，原目录中的既有文件不变。只从本地已确认的原始文件取摘要，外部报告需要独立保管的摘要。

```powershell
function Invoke-StrictStudy {
    $result = python -B -m frontends.strict_bound @args
    if ($LASTEXITCODE) { throw ($result -join " ") }
    $result | ConvertFrom-Json
}
foreach ($case in "fork", "p0033") {
    $source = if ($case -eq "fork") {
        @("--source", "examples/agent/fork.mps")
    } else {
        @("--p0033", $env:ORPROOF_P0033)
    }
    $parent = "$dir/$case-face.json"
    $reference = "$dir/$case-forced.json"
    $parentPin = Get-StudyDigest "orproof.face-trial.v1" $parent
    $refPin = Get-StudyDigest "orproof.face-report.v1" $reference
    $base = $source + @("--registration", "$dir/$case-strict-plan.json")
    $reg = Invoke-StrictStudy register @base --parent $parent --parent-pin $parentPin
    $base += @("--pin", $reg.pin, "--report", "$dir/$case-strict.json")
    $done = Invoke-StrictStudy run @base --state "$dir/$case-strict.sqlite"
    $done.conclusion
    $check = Invoke-StrictStudy replay @base --expect-report $done.digest --reference $reference --reference-pin $refPin
    $check.against
    $check.strict
}
python -B -m unittest -v tests.test_strict_bound
```

可以先用 `--steps 1` 暂停。在同一登记和数据库上用 `--resume` 及 `--expect-report` 指定前次报告与摘要，另选新的 `--report` 路径。独立重放不需要原数据库。两变量例应在根节点得到上界 13。p0033 两次排除取等都不能把旧整数界再次提高。核对[回执字段](../language/proofs.md#8-严格整数界回执)时分别查看数学结论、求解调用和严格界核验时间。未设置 `ORPROOF_P0033` 或缺少 Z3 时，测试会跳过公开实例，不能据此确认完整对照。

### 2.60 编译修订和重放统一任务

在可信本地环境中，`frontends.task` 成功时仍返回完整任务结果。失败诊断只包含 `code`、`path` 和 `redacted`。未知键、重复键和自定义标识符不会作为定位信息返回。按结构前缀在本地原文中排查，例如 `/imports` 表示检查导入清单。文件或运行时错误返回 `open` 和异常类别。非法参数以退出码 2 在标准错误中返回 `E_ARGUMENT`。进程内调用仍能得到完整的 `Diagnostic`，不得把原始异常或成功报告直接转发到外部系统。

[输入限额](../../core/wire.py)按每份 UTF-8 文件或每条消息分别计算，根值深度为 1。对象键不计节点，容器及其每个值各计 1 个。超过限额返回 `E_BUDGET`。请按诊断路径缩小对应输入，保留原契约和证书内容。

**检查模型定义域。** 在可信本地环境运行以下命令。首次保管返回的 `digest`，重验时用 `--expect` 传入该摘要。更换实例、契约或修订须另存结果。

```powershell
python -B -m frontends.task domains examples/tasks/schedule.json
python -B -m frontends.task domains examples/tasks/pack.json
python -B -m frontends.task domains examples/tasks/pack.json --changes examples/tasks/pack-changes.json
```

`goals` 中每条[义务](../language/mathematics.md#2-定义域也是证明目标)给出参数位置、上下文和到达次数。调度检查 8 个决策，背包检查 32 个。命令限直接模型、4,096 个决策和 1,000,000 次表达式求值观察回调。超限返回 `E_BUDGET`。这些限额不包括任务编译，也不代表进程资源隔离。成功时 `instance_checked` 仅覆盖给定输入的模型和契约参照，`family` 保持 `open`。

**使用 Mathlib 复核整数向量任务。** 在可信本地工作区按[扩展说明](../../formal/README.md#4-可选-mathlib-扩展)准备桥接依赖。下列命令核验最后一次修订的返回点与最优值，普通的任务重放仍须逐版运行。新建回执时，先从独立保存的[开发基线](../legacy/README.md#153-从契约生成近似保证)取得源码摘要。复核另一版本时相应更换基线。

```powershell
$pin = "3577145a964ddbe99d1658bae0aa9bceca997d1af97da10f413956a262a60555"
$receipt = Join-Path ".tools" ("order-" + [Guid]::NewGuid() + ".json")
$task = "examples/tasks/schedule.json"
$check = python -B -m checks.vector_order $task --baseline $pin --output $receipt | ConvertFrom-Json
if ($LASTEXITCODE) { throw "极值核验失败" }
python -B -m checks.vector_order $task --baseline $pin --replay $receipt --expect $check.id
python -B -m unittest tests.test_named tests.test_reachability tests.test_vector_order tests.mathlib_order
```

重放时从独立保管处取得 `--expect`。改用 `examples/tasks/pack.json` 核对最大值。核对授权修订时，两次调用均附 `--changes examples/tasks/pack-changes.json`。改用 `examples/tasks/schedule-longest.json` 时，最优值仍为 2，`decision.contract_met` 为假。命令不覆盖旧文件。依赖缺失、工作区漂移、声明不符或回执被替换时返回失败。

`orproof.vector-order.v4` 和 `orproof.source-order.v2` 在每份任务记录里新增 `host_claims`。用 `producer` 与相同任务和修订的 `proof.module` 对照，再逐项核对 `host_claims` 和 `proof.source_check.host_claims`。核对十条 `host_source` 开头的声明及 `ORProof.Expected` 的导入。旧回执须用原清单重放。

第四版继续核对[归约变量的作用域](../detailed-design.md#551-从二元向量模型重建实例命题)。检查 `decision.binding` 为 `named_fold_resolution`，在 `axioms` 中查看 `reviewBinding`、`reviewMeaning` 和 `reviewBenchmark`。这一步保留解码和程序执行的信任假设。

第四版保留定义域记录。相同任务和修订下，将 `decision.domain_report` 与上述 `domains` 返回的 `digest` 比较。检查 `decision.decisions` 和 `decision.sites`，前者是声明域内的决策数，后者是义务位置数。Lean 核对每个位置的路径、规则、条件和到达次数。旧版极值回执只能在相应旧版上重放。

**从锁定源码重建依赖。** [重建入口](../../checks/source_order.py)使用上文的 `$pin`。需安装含 `src/lean` 的 Lean 工具链，并保留桥接依赖的完整 Git 检出。每个 `--case` 指定一个任务，可跟一个授权修订文件。一次最多提交 16 个不同修订，须共用同一组导入模块。生成和重放均在新目录中编译。

```powershell
$batch = @("--baseline", $pin,
  "--case", "examples/tasks/schedule.json",
  "--case", "examples/tasks/schedule.json", "examples/tasks/schedule-changes.json",
  "--case", "examples/tasks/pack.json",
  "--case", "examples/tasks/pack.json", "examples/tasks/pack-changes.json",
  "--case", "examples/tasks/schedule-longest.json")
$sourceReceipt = Join-Path ".tools" ("source-order-" + [Guid]::NewGuid() + ".json")
python -B -m checks.source_order @batch --output $sourceReceipt
$sourcePin = "另行保管的源码复核回执 id"
python -B -m checks.source_order @batch --replay $sourceReceipt --expect $sourcePin
```

`rebuilt` 是重新编译的模块数，`bundled` 是仍由工具链提供的模块数。查看各项的 `contract_met`，最后一项应为假。回执包含编译对象摘要，跨平台或更换工具链后须另建记录。

在 macOS 上，若 Mathlib 缓存程序不能加载动态库，可在 `formal/bridge` 中运行以下命令，通过 Lean 解释执行同一个缓存入口。

```sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Data.Int.Order.Basic Mathlib.Order.Bounds.Basic
```

Table 2-60-1. 统一入口使用的输入上限。

| 输入 | 字节数 | 最大深度 | 最多节点 |
| --- | --- | --- | --- |
| Agent 单帧，含行末换行 | 65,536 | 64 | 8,192 |
| 任务声明、每个导入、修订、迁移映射和候选 | 1,048,576 | 64 | 65,536 |
| 任务重放报告 | 16,777,216 | 128 | 1,048,576 |

整数不含负号最多 4,096 位。文本程序还限制为 65,536 个词法单元，并检查括号、语句嵌套和解析后的结构。报告内的修订仍按独立修订限额核对。报告在创建前按重放限额检查。受限宿主另有[准入规则](#263-在受限环境中核验实例)。可用 `python -B -m unittest tests.test_wire` 复核边界和失败后恢复。

[调度声明](../../examples/tasks/schedule.json)与[背包声明](../../examples/tasks/pack.json)使用相同入口。从项目根目录运行，使用 `--root` 可显式指定宿主允许的导入根。`compile` 只读声明。`run` 以新文件保存回执。`replay` 在独立进程中重建原始任务、每次修订及最终结果。保管运行返回的摘要，避免从待验证的报告反推可信摘要。

```powershell
$dir = Join-Path ".tools" ("tasks-" + [Guid]::NewGuid())
New-Item -ItemType Directory -Path $dir | Out-Null
foreach ($name in "schedule", "pack", "schedule-longest", "pack-swapped") {
    $task = "examples/tasks/$name.json"
    $edits = @()
    if ($name -in "schedule", "pack") {
        $edits = @("--changes", "examples/tasks/$name-changes.json")
    }
    $index = python -B -m frontends.task compile $task | ConvertFrom-Json
    if ($LASTEXITCODE) { throw "装配失败" }
    $index.goal_refs.Count
    $report = "$dir/$name.json"
    $run = python -B -m frontends.task run $task @edits --prove --report $report | ConvertFrom-Json
    if ($LASTEXITCODE) { throw "运行失败" }
    $run.digest | Set-Content -Encoding ascii "$dir/$name.digest"
    $cold = python -B -m frontends.task replay $task --prove --report $report --expect $run.digest | ConvertFrom-Json
    if ($LASTEXITCODE -or $cold.digest -ne $run.digest) { throw "重放失败" }
    $cold | Select-Object status, execution, output
    $cold.proof | Select-Object status, scope, objective, benchmark, checked_points, family, translation
    $cold.proof.source_check | Select-Object syntax, semantics, reference, optimum, exit
    $cold.proof.local | Select-Object status, proved, pending, coverage, family
    $run.local_work | ForEach-Object {
        Write-Output "$name reused=$($_.reused.Count) rechecked=$($_.rechecked.Count)"
    }
    foreach ($step in $cold.local_work) {
        if (!$step.cold -or $step.reused.Count) { throw "冷重放读取了缓存" }
    }
}
python -B -m frontends.task transfer examples/tasks/pack.json --target examples/tasks/pack-swapped.json --map examples/tasks/columns.json
python -B -m unittest -v tests.test_revision tests.test_local_proofs
```

首两项分别修改评分与递归过程。后两项更换参照和数据。`schedule-longest` 应返回 `refuted`，此处重放成功表明原违例得到复核。`transfer` 核对新的决策顺序并报告 `unchanged_feasible=false`。`--prove` 核验单个实例的决定，省略后只运行解释器及其出口检查。四份声明都应返回 `lean_vector_instance`。检查[源输入回执](../language/proofs.md#9-统一任务的源输入回执)中的输入摘要、`sourceExit` 及 `host_sourceExit`。完整的程序族结论仍待证明。详见[编辑接口](agent.md#14-用任务声明提交修订)与[核验范围](../detailed-design.md#271-现行任务装配接口)。

**重放时撤回引理。** 使用上一步新建的调度报告及单独保存的摘要。第一条重放命令撤回无关的最优性引理，仍应通过。第二条撤回实际使用的比例引理，应在 `/imports/library` 返回 `E_WITHDRAWN`。

```powershell
$task = "examples/tasks/schedule.json"
$report = "$dir/schedule.json"
$digest = (Get-Content -Raw "$dir/schedule.digest").Trim()
python -B -m frontends.task replay $task --report $report --expect $digest --withdraw close@1
python -B -m frontends.task replay $task --report $report --expect $digest --withdraw ratio_of_lower@1
```

`--withdraw` 可重复指定不同版本，只用于含证明的直接模型重放。宿主重新读取已绑定的库并核对完整修订链。重放成功时 `withdrawal_check.id` 绑定原报告与撤回集合。撤回只对本次核验生效。未知条目或重复版本均被拒绝，原报告保持不变。

**定位重放差异。** 外置摘要不符时先检查 `/report`。摘要相符但重算结果不符时，查看 `diagnostic.path` 和 `reason`。例如 `/execution/trace/1/op` 指第二步操作。若有 `origin`，按其中的模块和路径或行列查原文。命令行会隐藏表中的自定义键、额外字段名和实际值。核对这些内容需在可信环境内查看原件。

**核对实际复用。** 调度的第二次运行应复用 14 条引理，重验 1 条。背包应复用 24 条，重验 2 条。冷重放每次分别重验 15 条和 26 条。检查保存的 `history[0].local.changed` 可定位变化的路径和所依赖的源码。`proof.local.status=local_only` 只覆盖[列明的局部命题](../language/proofs.md#10-局部引理与失效范围)。

**重算执行事件。** 对表格和贪心扫描任务使用 [`--require-trace-proof`](../examples/knapsack.md#8-执行正确的程序也可能给出次优解)。该选项包含 `--prove`。必须同时查看 `proof.structured_trace.guarantee` 与 `proof.status`。扫描示例的执行证明通过，最优契约被反驳。超出[支持范围](../language/proofs.md#14-执行事件与求解保证)或漏审声明时命令失败。

**比较同一修订的两种核验成本。** [观测入口](../../checks/task_cost.py)适用于可信本地环境中的直接整数向量任务，需要访问本次工作进程及其子进程的内存统计。依赖只用于观测。先构建 Lean 库，减少首次构建对测量的影响。

```powershell
python -m pip install --only-binary=:all: psutil==7.2.2
python -B -c "from formal import kernel; kernel.lake(kernel.ROOT, 'build', 'ORProof.VectorTask').check_returncode()"
foreach ($name in "schedule", "pack") {
    $file = Join-Path ".tools" ("cost-$name-" + [Guid]::NewGuid() + ".json")
    python -B -m checks.task_cost "examples/tasks/$name.json" --changes "examples/tasks/$name-changes.json" --output $file
    Get-Content -Raw $file | ConvertFrom-Json | Select-Object status, comparisons, attempts
}
```

`comparisons` 从初始任务开始，依次比较每次修订的程序、执行轨迹、完整证明、工具链和判定。`attempts` 保留各次耗时、目标复用、求解与核验次数、采样数及漏采数。按[成本口径](../detailed-design.md#542-统一任务的局部引理)解释各字段。没有观测到必要进程时仍保留数学比对，整份报告为 `incomplete`。数学结果冲突时为 `mismatch`。测量报告不授予证明或发布资格。

**定位中断。** 先看 `status`，再看两组 `attempts`。`worker_failures` 仅在进程启动失败、退出异常或输出不完整时出现。`retained` 为该模式已经接收的完整行数。`stage=worker` 的下标是第一条无法确认的记录，不能据此断言已开始执行。即使所有比较均为 `equal`，进程异常也会阻止出具完整观测。保留失败报告，重跑时换用新路径。

**重算证明和成本计数。** 在上段循环中，对每份完整报告执行下列命令。先从[开发清单](../legacy/README.md#153-从契约生成近似保证)取得与测量版本相符的 `$pin`。复核已有报告时从独立保管处取得报告标识。

```powershell
$observed = Get-Content -Raw $file | ConvertFrom-Json
$review = Join-Path ".tools" ("review-$name-" + [Guid]::NewGuid() + ".json")
python -B -m checks.cost_review "examples/tasks/$name.json" --changes "examples/tasks/$name-changes.json" --report $file --expect $observed.id --baseline $pin --output $review
```

[复核器](../../checks/cost_review.py)从任务文件重建两组证明，逐次核对实际生成的决策和启动的 Lake 命令。失败、部分观测、版本变化或配对不全时不出具成功回执。耗时核对分项之和。第二版报告的 `memory.scans` 逐次记录相对起止纳秒、宿主、子孙和其中 Lean 进程的 RSS 字节数。漏采行只有起止时刻。复核报告的 `reductions` 列出每步首个合计峰值的位置 `peak_scan`、字节数、有效次数、漏采次数及与核验阶段重叠的 Lean 采样次数。位置从零开始，包含漏采行。第一版报告只有摘要，不能复算各轮之和。两版均无法证明观测来源和两次采样之间的实际峰值。

**归档原文与逐版证明。** 仅用于允许留存全部原文的可信本地任务。对上文每份完整测量报告，从独立记录取得报告标识。下列命令在新文件中保存原文、原测量、两种复核的工作记录和逐版重建结果。指定外部输入目录时，归档命令另传 `--root`。重放只接受归档、独立保存的归档标识及源码基线。

```powershell
$archive = Join-Path ".tools" ("archive-$name-" + [Guid]::NewGuid() + ".json")
$measured = Read-Host "测量报告标识"
python -B -m checks.revision_archive --task "examples/tasks/$name.json" --changes "examples/tasks/$name-changes.json" --report $file --expect $measured --baseline $pin --output $archive
$expected = Read-Host "另行保存的归档标识"
python -B -m checks.revision_archive --replay $archive --expect $expected --baseline $pin
```

检查每版 `compiled.origin_map`、`execution`、`proof` 和 `work`。`order` 给出复核时二元决策的枚举顺序。重放仍需与归档匹配的源码、依赖和工具链。含完整程序及输入的归档不应进入受限接口的公开日志。原观测不完整时保留原报告，不生成成功归档。

**从修订归档重建决策证明。** 配置上文从锁定源码重建依赖所需的 Lean 与 Mathlib。用[逐版复核器](../../checks/revision_source.py)在同一基线上重验两条成本路径，再编译依赖并检查每个版本的决策证明。导入文件全部来自归档。按需重复传入 `--archive`、文件路径和外存标识。一次最多 8 份归档，含初始版共计不超过 16 个不同修订。

```powershell
$chain = @("--baseline", $pin, "--archive", $archive, $expected)
$rebuilt = Join-Path ".tools" ("rebuilt-" + [Guid]::NewGuid() + ".json")
python -B -m checks.revision_source @chain --output $rebuilt
$rebuiltId = Read-Host "独立保存的逐版复核标识"
python -B -m checks.revision_source @chain --replay $rebuilt --expect $rebuiltId
```

按 `links` 顺序核对归档、测量、修订位置和判定。每行对应 `rebuild.cases` 中相同位置的一份内核审计。用 [schedule-longest](../../examples/tasks/schedule-longest.json) 与[修订](../../examples/tasks/schedule-longest-changes.json)重复成本采样、归档和逐版复核。两版都应为 `refuted`。复核成功只说明反例经重算一致。

### 2.61 核对共同排程

[情景 A、B](../../examples/tasks/periods-ab.json)和[情景 B、C](../../examples/tasks/periods-bc.json)引用同一份订单。两组都要求先作决定，再观察产能。运行前按本指南配置 Lean。

```powershell
$dir = ".tools/projection-$([DateTimeOffset]::UtcNow.ToUnixTimeMilliseconds())"
New-Item -ItemType Directory -Path $dir | Out-Null
foreach ($name in "periods-ab","periods-bc") {
    $task = "examples/tasks/$name.json"
    $report = "$dir/$name.json"
    $run = python -B -m frontends.task run $task --prove --report $report | ConvertFrom-Json
    if ($LASTEXITCODE) { throw "核验失败 $name" }
    $run.digest | Set-Content -Encoding ascii "$dir/$name.digest"
    $check = python -B -m frontends.task replay $task --prove --report $report --expect $run.digest | ConvertFrom-Json
    if ($LASTEXITCODE -or $check.digest -ne $run.digest) { throw "重放失败 $name" }
    $check.proof | Select-Object status, scope, source_relation
    $check.proof.original | Select-Object conclusion, domain, exit, decision
    $check.projection | Select-Object status, decision, observed_scores, publication
}
```

两组的 `proof.status` 均应为 `proved`。前者的 `projection.status` 为 `no_common_decision`，表示投影后无共同解。后者为 `common_witness`，表示同一份排程通过两种产能的检查。两份报告均应返回 `lean_exact_projection`。在 `proof.original.axioms` 的 22 条声明中，核对 `originalExit` 和 `host_originalExit` 对应的原排程，另核对 `actualPoint` 和 `host_actualPoint` 中的投影点或不可行结论。费用和变更量仍由 Python 计算，发布保持关闭。详见[推导与计数](../theory/decision-safety.md#32-在-b14-上区分事前承诺和事后重排)和[核验范围](../detailed-design.md#272-从原分配核对共同决策)。

**按原条款核对交付表。** [入口](../../frontends/delivery_review.py)用宿主另存的审核摘要核对[合成记录](../../examples/production/periods-bc-review.json)。先查看条款和坐标，再提交[完整分配表](../../examples/production/periods-bc-submission.json)。无共同决策时提交 `null`，核验器仍要求无解证明。

```powershell
$task = "examples/tasks/periods-bc.json"
$source = @($task, "--document", "docs/legacy/p5/production-case.md", "--caption", "Table 1-1-1")
python -B -m frontends.delivery_review @source --inventory
$review = @("--book", "examples/production/periods-bc-review.json", "--expect-book", "d83aa93929ed0216bc4316ef8c94732cd5cd997e875f45bd00671d07cfa94b6d")
$review += @("--submission", "examples/production/periods-bc-submission.json")
$report = ".tools/delivery-$([Guid]::NewGuid()).json"
python -B -m frontends.delivery_review @source @review --output $report
$expected = Read-Host "另存的报告 id"
python -B -m frontends.delivery_review @source @review --replay $report --expect $expected
```

B、C 应返回 `common_witness`，采购仍待确认。把表格副本中第二行换成 $[1,1,0,0]$ 再核对，应返回 `E_DECISION`。更换情景、版本或签核对象须另行复核。命令仅供合成演练。

**从原文归档重放。** 沿用上面的 `$report`、`$expected`、`$source` 和 `$review`。[归档入口](../../checks/delivery_archive.py)要求外部保存的源码清单、审核记录、交付报告和归档标识。此处的审核摘要只适用于上例。切换版本时从对应的[清单记录](../legacy/README.md)取得正确的基线。

```powershell
$baseline = Read-Host "该版本的源码清单 id"
$archive = ".tools/delivery-archive-$([Guid]::NewGuid()).json"
python -B -m checks.delivery_archive --task @source @review --report $report --expect-report $expected --baseline $baseline --output $archive
$archiveId = Read-Host "另存的归档 id"
python -B -m checks.delivery_archive --replay $archive --expect $archiveId --expect-report $expected --baseline $baseline --expect-book d83aa93929ed0216bc4316ef8c94732cd5cd997e875f45bd00671d07cfa94b6d
```

重放只从归档取任务输入。缺少任一模块会被拒绝。仍需匹配版本的仓库、工具链和依赖。归档包含完整文档、程序、审核表和提交表，应由评估方保管。

#### 2.61.1 核对决策时点

上述两份报告的 `proof.correspondence.information` 固定在第 0 阶段承诺。另假设一个信号会揭示情景名，A、B 最早可在阶段 1 分别选解，B、C 最早可在阶段 0 选共同解。该假设只用于比较。

下面换用[两次观测](../../examples/semantics/signals.json)和[逐情景动作](../../examples/semantics/actions.json)。删除 `--policy` 参数及其路径可让系统自行构造最早可行策略。

```powershell
$task = "examples/tasks/periods-ab-model.json"
$signals = "examples/semantics/signals.json"
$actions = "examples/semantics/actions.json"
$argsList = @($task, "--information", $signals, "--policy", $actions)
$receipt = python -B -m frontends.semantics @argsList
if ($LASTEXITCODE) { throw "时点核验失败" }
($receipt | ConvertFrom-Json).information
$saved = New-TemporaryFile
$receipt | Set-Content -Encoding ascii $saved.FullName
python -B -m frontends.semantics @argsList --replay $saved.FullName
```

原任务仍为 `instance_infeasible`，附加检查的 `earliest` 为 2、`feasible` 为真。只看见 `normal` 时不能同时满足 A、B。将信号文件副本中的 `decision_stage` 改为 1 后仍提交相同动作，应得到 `E_FUTURE`。保留新时点并去掉动作，核验器会证明该时点不可行。详见[信号与策略契约](../language/proofs.md#17-一次决策的最早可行时点)。

此入口的拒绝信息只报告代码和受限位置。读取失败和运行时故障仅报告异常类型。成功回执含动作和可能阻止提前决策的信号前缀，应按输入的授权范围保管。

#### 2.61.2 按不同时间承诺库存决策

[两天库存](../../examples/semantics/inventory-model.json)要求每天累计供应恰好等于当时的累计需求。初始库存、第一天补货和第二天加急量各为 0 或 1。第一天需求为 1 或 2，第二天新增 0 或 1。[信号清单](../../examples/semantics/inventory-signals.json)列出四条历史。[宿主时点表](../../examples/semantics/inventory-commitments.json)把三个承诺分别锁在阶段 0、1、2，整条执行最多读两次信号。

```powershell
$base = "examples/semantics/inventory"
$inputs = @("$base-model.json", "--information", "$base-signals.json", "--commitments", "$base-commitments.json")
$result = python -B -m frontends.semantics @inputs
if ($LASTEXITCODE) { throw "库存策略构造失败" }
($result | ConvertFrom-Json).recourse
$saved = New-TemporaryFile
$result | Set-Content -Encoding ascii $saved.FullName
python -B -m frontends.semantics @inputs --replay $saved.FullName
python -B -m frontends.semantics @inputs --program "$base-selector.json"
```

省略 `--program` 时系统搜索每个变量可在承诺时点确定的策略。指定[选择器](../../examples/semantics/inventory-selector.json)时独立验证所交程序。两次的来源标识不同。提前一次定完三个数量无解，统一等待的最早可行阶段为 2。分阶段时 `recourse.status` 为 `feasible`。初始备货 1 件，第一天只在高需求时补货，第二天只在加急时补货。

将时点表副本中 `order` 的阶段改为 0，省略程序时应得到 `recourse.status=infeasible`。仍提交旧程序时应得到 `E_FUTURE`。只把原表的 `max_reads` 改为 1 时，两种调用均报告 `E_BUDGET`，不能据此宣称不存在更节省读取的策略。成功回执含程序和读记录，按原任务授权范围保管。见[证明与信任范围](../language/proofs.md#18-分阶段承诺与读取权限)。

#### 2.61.3 核验排程承诺与产能观察

从独立保存的[源码清单](../legacy/README.md#153-从契约生成近似保证)取得 `ORPROOF_BASELINE`。在仓库根目录使用空闲报告路径。首次输出的 `digest` 需另存，重放时用它设置 `ORPROOF_EXPECT`。

```sh
name=ab
model=examples/tasks/periods-$name.json
policy=examples/production/periods-$name-policy.json
report=.tools/periods-$name-timing.json
python -B -m frontends.timing run "$model" --candidate "$policy" --baseline "${ORPROOF_BASELINE:?}" --report "$report"
python -B -m frontends.timing replay "$model" --candidate "$policy" --baseline "${ORPROOF_BASELINE:?}" --report "$report" --expect "${ORPROOF_EXPECT:?}"
```

将 `name` 改为 `bc` 可复核另一份承诺。两条命令同时去掉 `--candidate` 及其路径并使用新报告路径，可核对自动见证。重放会从原始导入重新运行程序与两组证明。报告路径、输入和首次输出的摘要应成套保留。

观察 [A、B 候选](../../examples/production/periods-ab-policy.json)的 `stage` 为 2，最早可行阶段为 1。将候选复制到新路径并把阶段改成 0，两个相同观察下的动作互异，返回 `E_FUTURE`。[B、C 候选](../../examples/production/periods-bc-policy.json)在阶段 0 使用同一矩阵。`actual` 始终指原合同的事前结论，[时点对照](../language/proofs.md#24-排程承诺与产能观察)不产生发布许可。

### 2.62 检查七类扩展的语义

分别读取[问题和候选](../../examples/scopes/)。改变候选时保留原任务，可以检验信息泄漏、前沿不全、重复使用物品或跨子问题超出总容量等错误。

```powershell
foreach ($name in "quartic","quadratic","expected","online","inventory","single-item","facility") {
    $model = "examples/scopes/$name.json"
    $candidate = "examples/scopes/$name-candidate.json"
    $record = python -B -m frontends.task inspect $model --candidate $candidate | ConvertFrom-Json
    if ($LASTEXITCODE -or $record.status -ne "inspected") { throw "语义检查失败 $name" }
    $record | ConvertTo-Json -Depth 12
}
python -B -m unittest tests.test_scopes
```

对照[最小验收例](../detailed-design.md#74-跨领域的最小验收例)阅读输出。四次函数在零点导数为零，比较点 1 的目标更好。库存例的三个固定决策期望损失相同，向量目标却互不支配。查看 `gaps` 判断哪些结论仍然开放。`inspect` 不接受 `--prove`。

#### 2.62.1 核验实区间多项式

[证明范围](../language/proofs.md#20-实区间多项式的全局界)限于单变量有理系数的实数问题。使用[锁定的 Mathlib 桥接环境](../../formal/README.md#4-可选-mathlib-扩展)。从仓库根目录运行下列命令，macOS 原生缓存不可用时使用[解释器方式](#11-在新电脑恢复工作区)获取同一批模块。

```sh
(cd formal/bridge && MATHLIB_CACHE_DIR="$PWD/../../.tools/mathlib-cache" lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Analysis.Calculus.Deriv.Add Mathlib.Analysis.Calculus.Deriv.Mul Mathlib.Analysis.Convex.Function)
python -B -m unittest tests.test_polynomial tests.mathlib_polynomial
```

从独立记录取得与源码匹配的[基线摘要](../legacy/README.md#153-从契约生成近似保证)，设为 `ORPROOF_BASELINE`。用空闲路径保存报告，首次输出中的 `digest` 须另行保存。换为 `quadratic` 可检查凸二次问题。

```sh
name=quartic
model=examples/scopes/$name.json
candidate=examples/scopes/$name-candidate.json
report=.tools/$name-real.json
python -B -m frontends.polynomial run "$model" --candidate "$candidate" --baseline "${ORPROOF_BASELINE:?}" --report "$report"
```

将独立保存的摘要设为 `ORPROOF_RECEIPT`，用同一组原文件在新进程中执行

```sh
python -B -m frontends.polynomial replay "$model" --candidate "$candidate" --baseline "${ORPROOF_BASELINE:?}" --report "$report" --expect "${ORPROOF_RECEIPT:?}"
```

两条命令均可省略 `--candidate` 及其参数，由求解器自行提议可行点。核对 `conclusion` 和 `bounds`。只有 `global_optimum` 同时给出取等点与全局界。若仅有 `feasible_point`，即使重放成功也不能声称最优。候选结果 `candidate` 与整体求解结果分别记录。

#### 2.62.2 核验有限历史上的策略

按[策略和前沿的证明范围](../language/proofs.md#21-有限历史上的策略与前沿)核对承诺时点。将独立保管的[基线摘要](../legacy/README.md#153-从契约生成近似保证)设为 `ORPROOF_BASELINE`，报告使用新路径。

```sh
name=two-stage
model=examples/scopes/$name.json
candidate=examples/scopes/$name-candidate.json
report=.tools/$name-histories.json
python -B -m frontends.histories run "$model" --candidate "$candidate" --baseline "${ORPROOF_BASELINE:?}" --report "$report"
```

将首次输出的 `digest` 单独保存并设为 `ORPROOF_RECEIPT`。在新进程中用相同的原始文件核验。

```sh
python -B -m frontends.histories replay "$model" --candidate "$candidate" --baseline "${ORPROOF_BASELINE:?}" --report "$report" --expect "${ORPROOF_RECEIPT:?}"
python -B -m unittest tests.test_histories
```

两条命令同时省略 `--candidate` 及其参数，可以核验自动选出的策略。报告的 `answers` 保存动作表、逐条历史的决策和分数形式的目标值。`proof.keys` 给出列的含义。两阶段采购的表为 `[0,0,2]`，最优期望费用为 $16/3$。将 `name` 换成 `expected`、`online` 或 `inventory`，分别核对并列最优、最坏情景和完整前沿。改变模型或候选后需另建报告。

#### 2.62.3 核验有限阶段的递推

从独立记录取得[基线摘要](../legacy/README.md#153-从契约生成近似保证)并设为 `ORPROOF_BASELINE`。在仓库根目录用空闲路径创建报告。将 `name` 换为 `single-item` 可检查单件背包。

```sh
name=maintenance
model=examples/scopes/$name.json
candidate=examples/scopes/$name-candidate.json
report=.tools/$name-bellman.json
python -B -m frontends.bellman run "$model" --candidate "$candidate" --baseline "${ORPROOF_BASELINE:?}" --report "$report"
```

单独保存首次输出的 `digest` 并设为 `ORPROOF_RECEIPT`，在新进程中重放。自动求解时创建和重放均省略 `--candidate` 及其参数。

```sh
python -B -m frontends.bellman replay "$model" --candidate "$candidate" --baseline "${ORPROOF_BASELINE:?}" --report "$report" --expect "${ORPROOF_RECEIPT:?}"
python -B -m unittest tests.test_bellman
```

设备维护应给出 `service`、`run`、`repair` 和费用 $7/3$。在报告 `answers[0]` 中查看完整策略表 `rows`、实际路径 `path` 和单位分母 `scale`。每个表项形如 `[状态名,[整数值,动作名]]`，终端行的动作名为空。逐项解释见[递推与策略恢复](../language/proofs.md#22-有限阶段的递推与策略恢复)。`E_BOUND` 表示至少一个动作违反所报界，`E_RECOVERY` 表示动作或取等值不符。基线不匹配时检查 `/baseline`，更换源码后另建报告。

**独立对照较长的时域。** 把三个维护阶段重复七次，中途不结算残值。下面直接枚举路径，费用以 $1/6$ 为单位。只在最后计入终端值。

```python
import json
from fractions import Fraction
from pathlib import Path
task = json.loads(Path("examples/scopes/maintenance.json").read_bytes())
model = task["model"]
model["stages"] *= 7
with Path(".tools/maintenance-21.json").open("x") as out:
    json.dump(task, out)

def units(x):
    q = 6 * (x if type(x) is int else Fraction(*x["rat"]))
    assert q.denominator == 1
    return int(q)

stages = [[(e["state"], e["next"], units(e["reward"])) for e in layer]
          for layer in model["stages"]]
terminal = {s: units(v) for s, v in model["terminal"].items()}

def totals(i, state, cost):
    if i == len(stages):
        yield cost + terminal[state]
        return
    for s, dest, gain in stages[i]:
        if state == s:
            yield from totals(i + 1, dest, cost + gain)

n = 0
best = None
for cost in totals(0, model["initial"], 0):
    n += 1
    if best is None or cost < best:
        best = cost
print(n, Fraction(best, 6))
assert n == 2**21 and Fraction(best, 6) == Fraction(55, 3)
```

用新文件核验同一结论。命令使用 84 条转移和 22 行表。另存摘要后可按上文方法重放。

```sh
python -B -m frontends.bellman run .tools/maintenance-21.json --baseline "${ORPROOF_BASELINE:?}" --report .tools/maintenance-21-report.json
```

#### 2.62.4 核验共享容量分解

从独立记录取得[基线摘要](../legacy/README.md#153-从契约生成近似保证)并设为 `ORPROOF_BASELINE`。在仓库根目录选择空闲路径。将 `name` 换成 `facility` 可检查两设施原例。

```sh
name=depots
model=examples/scopes/$name.json
candidate=examples/scopes/$name-candidate.json
report=.tools/$name-decomposition.json
python -B -m frontends.decomposition run "$model" --candidate "$candidate" --baseline "${ORPROOF_BASELINE:?}" --report "$report"
```

首次输出中 `candidate_claim` 为 `feasible`，`candidate_value` 为 $30$，求解得到的 `value` 为 $15$。独立保存首次 `digest` 并设为 `ORPROOF_RECEIPT`，在新进程中重放。自动求解时两条命令均省略 `--candidate` 及其参数。

```sh
python -B -m frontends.decomposition replay "$model" --candidate "$candidate" --baseline "${ORPROOF_BASELINE:?}" --report "$report" --expect "${ORPROOF_RECEIPT:?}"
python -B -m unittest tests.test_decomposition
```

[割与恢复](../language/proofs.md#23-共享容量分解的割与恢复)的证据保存在 `answers[0]`。先核对设施及客户名，再按下列顺序阅读。

1. `plan` 给出开设和运输方案。`value` 是包含固定费用的约分结果。若证明全局不可行，两者都为空。
2. `cuts` 的首项是各客户最低运价产生的界，其余每项保留需求价格、容量价格和取等方案 `origin`。价格的单位分母是 `scale`。
3. `cover` 的二元数组按 `proof.sites` 顺序表示下一设施的关闭支和开设支。叶子 `capacity` 表示容量不足，整数表示从零起算的割下标。三设施例中，第 2 号割可同时用于两处。把整棵树替换成 2 会因界不足而收到 `E_BOUND`。

**检查容量价格的作用。** 从仓库根目录执行下列命令。模型含 24 个容量为 1、固定费用为 3 的设施，12 单位需求的每单位运费均为 2。每个可行方案至少开 12 处，总费用至少为 60。报告在根节点以第 1 号割取得这个界。

```sh
python -B - <<'PY'
import json
from tests.test_decomposition import interchangeable
with open(".tools/equal-sites.json", "x") as out:
    json.dump(interchangeable(24), out)
PY
python -B -m frontends.decomposition run .tools/equal-sites.json --baseline "${ORPROOF_BASELINE:?}" --report .tools/equal-sites-report.json
```

### 2.63 在受限环境中核验实例

[受限宿主](../../frontends/guarded.py)仅接受[示例策略](../../examples/guarded/policy.json)已批准的 `schedule` 或 `pack`。两题运行的都是带修订的原始声明。Agent 只提供[请求](agent.md#15-请求受限核验)。宿主负责认证、保管独立基线与密钥、提供受信的安装和数据目录。普通 `frontends.task` 不提供这些进程限制。

在 Linux x86-64 仓库根目录执行。实测环境为 WSL 2 的 Ubuntu、系统 Python 3.10、bubblewrap 0.6.1、libseccomp2、prlimit 和 Lean 4.19.0。要求可用的用户、挂载、进程和网络命名空间。宿主先将 `ORPROOF_LINUX_LEAN` 设为包含 `bin/lean` 和 `lib/lean` 的 Linux SDK 根目录，并将 `ORPROOF_BASELINE` 设为独立保管的第 1 节摘要。不要从待验收的工作副本自动接纳新摘要。

```bash
set -eu
: "${ORPROOF_LINUX_LEAN:?}" "${ORPROOF_BASELINE:?}"
export ORPROOF_LINUX_LEAN
/usr/bin/python3 -B -S -m unittest -v tests.test_guarded tests.guarded_linux
(
  key=$(mktemp)
  trap 'rm -f -- "$key"' EXIT
  /usr/bin/python3 -c 'import os,sys; sys.stdout.buffer.write(os.urandom(32))' > "$key"
  verify_case() {
    /usr/bin/python3 -B -S -m frontends.guarded --root . --actor research \
      --policy examples/guarded/policy.json --key-file "$key" \
      --sdk "$ORPROOF_LINUX_LEAN" --baseline "$ORPROOF_BASELINE"
  }
  request() {
    printf '{"schema":"orproof.guarded-request.v1","case":"schedule","purpose":"verify_instance","operation":"%s","expect":%s}\n' "$1" "$2"
  }
  first=$(request run null | verify_case)
  printf '%s\n' "$first"
  evidence=$(printf '%s\n' "$first" | /usr/bin/python3 -c 'import json,sys; print(json.dumps(json.load(sys.stdin)["evidence"]))')
  request replay "$evidence" | verify_case
)
```

测试应执行 13 项且无跳过。示例创建一次性密钥，退出子进程后删除，仅在本次演示中重放。跨次重放须另行安全保管同一密钥。成功时两次输出的 `evidence` 和 `case_ref` 相同，`request_ref` 不同。`status` 依次为 `verified` 和 `replayed`。`claim` 仅适用于这个决策，`family` 仍为 `open`，`publication` 始终为 `withheld`。

授权过期、额外字段、文件或清单变更及回执不符均返回非零状态。保留拒绝码和可用的请求标识，禁止改用无隔离入口绕过。受限接口不写完整报告。可信宿主负责记录脱敏输出。常规回归执行四项原有跨平台准入测试和五项授权复查测试。九项 Linux 集成测试须单独执行，缺少环境会报错。详见[执行边界](../detailed-design.md#993-受限实例核验)。

**共享数据目录。** 上述示例使用单独的数据根目录。若宿主为多个项目提供同一根目录，在宿主参数中另传 `--shared-project orproof`。宿主独立核实项目与主体后，把合成输入放在 `<root>/orproof/research/` 下，保留原相对路径。任务声明、六项导入和修订均从该目录读取。目录须区分大小写且由宿主管理。不得混用共享和独占模式的回执。授权文件与密钥保存在数据根目录之外。

在核验中更改本项授权或撤销本项时，宿主在下一次读取、通信或交付检查时拒绝继续。已启动的单次调用可能仍在运行。执行以下命令分别核对模拟通信与 POSIX 文件访问。两组测试不启动原生隔离进程。

```bash
python -B -m unittest tests.test_live_grant
python -B -m unittest tests.shared_storage
```

**宿主停机与恢复。** 默认使用宿主的 `~/.local/state/orproof`，仅所有者可访问。可由宿主用 `--state-dir` 指定固定的私有目录，核验、查询和复位须使用同一路径，不能按请求临时换目录。测试用例使用独立临时目录。部署时请将状态目录放在源码、数据和 SDK 之外，并确认父目录受信。

```bash
/usr/bin/python3 -B -S -m core.guard_state
```

首次查询可能返回 `null`。`ready` 只表示可以重新提交。若查询时无法取得锁或读取记录，先核对活跃进程和目录权限。读到 `stopped` 或上次中断遗留的 `running` 时，暂停提交，核对工具链、设备、资源与临时文件。仅在故障已处理并确认旧进程结束后，宿主将刚复核的 `incident` 填入 `REVIEWED_INCIDENT` 并执行复位。不得自动取值重试。

```bash
/usr/bin/python3 -B -S -m core.guard_state --reset "${REVIEWED_INCIDENT:?}"
```

复位不清除 Windows 的 WSL 转储，不更改系统转储配置。停机状态只保留最近一次记录，复位前由宿主按保管要求保存必要的脱敏证据。若复位失败，保留停机状态并排查原因。

**开发版暂存回收与撤回。** 在 Linux 上，查询、复位和接收新请求都会先清理已登记的残留暂存目录。查询也会修改磁盘，回收不会解除停机。宿主应在恢复服务前及保留期限内安排检查。发生中断且无人检查时，残留会一直保留。不要将暂存目录纳入备份，也不要用旧备份覆盖当前授权、密钥和撤回记录。旧版遗留的临时目录须另行核查。

授权责任人撤回已发回执时，使用原宿主状态目录和回执的 `case_ref`，核对返回的全部受影响标识，并通知结果保管人停止使用。撤回后不能通过恢复旧策略重放。重新使用需有新的有效授权。不要用复位代替撤回。

```bash
/usr/bin/python3 -B -S -m core.guard_state --state-dir "${STATE:?}" --withdraw "${CASE_REF:?}"
```

[回收与撤回测试](../../tests/retention.py)使用独立临时目录。在 POSIX 上执行 `python -B -m unittest tests.retention`，不访问部署目录。

**到期和备份恢复演练。** 宿主在授权到期前须独立执行检查。恢复备份后先保持入口关闭，核对当前状态目录和授权记录，执行检查并确认清理成功，再按上文复核停机原因。过期请求在授权阶段被拒，不能依靠它触发清理。不得用旧备份覆盖撤回记录。本程序不安装定时服务。

在 Linux 的普通用户下，将 `ORPROOF_LINUX_LEAN` 指向同版本 SDK，按下列命令复测文件和宿主行为。测试使用合成输入、六秒授权和真实时钟，独立子进程中断后由测试宿主检查，再从临时副本恢复已登记的目录。它不启动隔离核验器，也不读取部署备份。

```sh
python3 -B -m unittest tests.retention_linux tests.retention tests.shared_storage tests.test_guarded tests.test_live_grant tests.guarded_linux.LinuxGuard.test_host_interruption_and_exclusion tests.guarded_linux.LinuxGuard.test_guard_state_is_private_and_fail_closed
```

### 2.64 汇总 M1 核验记录

可先执行 `python -B -m unittest tests.test_audit tests.test_backend_gate tests.test_m1` 核对[公理审查](../language/proofs.md#11-lean-公理审查)。需要固定的 Lean 工具链。测试包含类型依赖、占位证明、原生计算、重复审计、伪造后端状态、缓存拒绝和隔离协议。新增模块检查入口时也须更新调用清单测试并补上失败用例。真实隔离运行仍须单独采集 Linux 记录。

[用例清单](../../checks/m1.json)将九层的正反例、主责需求和关联工作包分别登记，另列 17 项安全要求的测试。运行[核验器](../../checks/m1.py)前按第 1 节核对冻结摘要。使用同一干净副本，或内容一致的两个干净副本。把 `ORPROOF_BASELINE` 设为独立保存的摘要。报告保存在 `.tools` 或仓库之外的空闲路径，已有报告不会被覆盖。以下两组命令只面向可信测试环境。

**通用用例。** 在具备项目依赖及 Lean 工具链的环境执行。预计运行 132 项，包含旧入口对照、两题修订与冷重放、七类扩展、共同排程、单位、公理审查、撤销及重验失败。

```powershell
New-Item -ItemType Directory -Force -Path .tools | Out-Null
python -B -X utf8 -m checks.m1 portable --expect $env:ORPROOF_BASELINE --output .tools/m1-portable.json
```

**Linux 专用用例。** 在第 2.63 节环境执行。预先导出 `ORPROOF_LINUX_LEAN`，确认九项均实际运行。

```bash
mkdir -p .tools
/usr/bin/python3 -B -S -m checks.m1 linux --expect "$ORPROOF_BASELINE" --output .tools/m1-linux.json
```

**合并。** 保留各次标准输出的 `digest`，经可信渠道分别放入 `ORPROOF_PORTABLE_DIGEST` 和 `ORPROOF_LINUX_DIGEST`。如在两台机器上执行，将两个报告复制到同一副本的 `.tools` 下。报告中的内容不能自行充当外部凭据。

```powershell
python -B -X utf8 -m checks.m1 combine --expect $env:ORPROOF_BASELINE --portable .tools/m1-portable.json $env:ORPROOF_PORTABLE_DIGEST --linux .tools/m1-linux.json $env:ORPROOF_LINUX_DIGEST --output .tools/m1-evidence.json
```

每个套件只运行一次相同标识的测试。每次启动和结束时都检查冻结清单与文档。合并时须核对回执摘要、版本、用例集合、状态和运行数量。`observed` 表示所选测试按预期完成。`failed` 保留失败、异常、跳过或未运行的记录。`rejected` 表示输入不满足核对条件。合并只核验已有记录的内容与绑定，独立复现需要重新运行两个套件。

`layers` 单列九格的用例和缺口，`safety` 单列 17 项的用例和缺口。所有分数保持 `null`，验收保持 `open`。报告不能替代[验收要求](../implementation-plan.md#54-交付与复核)中的完整回归、独立评估和适用性复核。

**附完整回归。** 在与合并时文件字节一致的干净副本中运行。需要第 1 节的 Python、Z3 和 Lean 环境。使用新的回归输出路径，运行中的文件只用于查看进度。在可信运行端确认退出成功，并将输出文件的 SHA-256 单独保存，复核时通过 `ORPROOF_REGRESSION_SHA256` 提供该值。

```powershell
python -B -X utf8 -m checks.regression --require-current --by-module --expect $env:ORPROOF_BASELINE --output .tools/regression.json
if ($LASTEXITCODE) { throw "Regression failed" }
(Get-FileHash -Algorithm SHA256 -LiteralPath .tools/regression.json).Hash.ToLowerInvariant()
```

```powershell
python -B -X utf8 -m checks.m1 combine --expect $env:ORPROOF_BASELINE --portable .tools/m1-portable.json $env:ORPROOF_PORTABLE_DIGEST --linux .tools/m1-linux.json $env:ORPROOF_LINUX_DIGEST --regression .tools/regression.json $env:ORPROOF_REGRESSION_SHA256 --output .tools/m1-with-regression.json
```

核验器从当前源码重新发现主测试、历史原型和 F0 测试，逐个比对测试标识，复查 Z3 与 Lean 的版本记录、需求与工作包映射及两份 F0 回执。版本不符、遗漏测试、报告未结束或有失败时拒绝合并。通过后仅从 `remaining` 移除 `full_regression`，保留 `requirements_and_packages` 等复核项。`regression.scope` 为 `record_consistency_only`，核对记录不等于重跑测试。两份专项回执若有失败，合并结果仍为失败。

#### 2.64.1 独立核对回归顺序

需要核对 S34、S35 时，按以下方式运行完整回归。与上面的普通回归二选一。可信宿主事先提供独立保存的基线和一个非敏感的运行主体标识 `ORPROOF_RUNNER_ID`，标识使用 64 个小写十六进制字符。使用新的日志路径和报告路径。两者应分开，日志已存在时拒绝运行。

```powershell
python -B -X utf8 -m checks.regression --require-current --by-module --expect $env:ORPROOF_BASELINE --output .tools/checked.json --audit-log .tools/events.jsonl --runner-id $env:ORPROOF_RUNNER_ID
```

在可信运行端保存退出码和标准输出，成功时把 `sha256` 与 `audit_head` 分开保管。需要复核失败记录时也应保留末端摘要。复核端使用事先登记的运行主体标识和独立取得的 `ORPROOF_AUDIT_HEAD`，不能从正在检查的日志自行取值。

```powershell
python -B -m checks.audit_log .tools/events.jsonl --runner-id $env:ORPROOF_RUNNER_ID --head $env:ORPROOF_AUDIT_HEAD
```

退出码 0 表示日志完整且记录了完成事件。退出码 1 表示日志完整但执行中止或最终报告未写入。查看 `failed`、`interrupted` 和 `last_finished` 定位异常。退出码 2 表示日志、运行主体或摘要未通过检查。日志只含标识、事件和摘要。回归报告仍可能含失败用例的原始输出，需要单独限制读取权限。

完整回归成功且日志检查通过时，复核端还需提供独立取得的 `ORPROOF_REGRESSION_SHA256`。提交带日志的报告时必须同时给出日志与末端摘要。

```powershell
python -B -X utf8 -m checks.m1 combine --expect $env:ORPROOF_BASELINE --portable .tools/m1-portable.json $env:ORPROOF_PORTABLE_DIGEST --linux .tools/m1-linux.json $env:ORPROOF_LINUX_DIGEST --regression .tools/checked.json $env:ORPROOF_REGRESSION_SHA256 --audit-log .tools/events.jsonl $env:ORPROOF_AUDIT_HEAD --output .tools/m1-checked.json
```

合并会从当前源码和结果重建每个模块的记录。保留 `independent_review` 和安全验收等未决项。失去独立摘要、日志不完整或进程被强制中断时不得签收。不要用旧报告继续签发结果。使用新路径重新执行，保留失败记录。

#### 2.64.2 独立复核 M1 候选

在复核分支 `review/m1-9ab37ba` 使用[验收入口](../../checks/acceptance/__main__.py)。需要 Git 中的提交 `9ab37baf35e97cd51e5ef05742549eae224521b9` 和第 2.64 节的测试环境。入口将该提交解包到临时目录，按候选自身的清单重建专项记录。工作区中正在编辑的文件不会进入候选。复核工具的源码摘要单独绑定，工具变更后须重新核对复核记录。

以下命令都在新路径输出。首次运行前创建 `.tools` 目录。查看 `items` 能区分机器已核对的项目和缺证项目，`observed` 只记录用例执行情况。使用 `--rerun` 另起进程执行六份任务的编译、证明和冷重放，需要 Lean，并使用全新的输出目录。

```powershell
python -B -X utf8 -m unittest checks.acceptance.test_acceptance
python -B -X utf8 -m checks.acceptance inspect M1 --output .tools/m1-inspection.json
python -B -X utf8 -m checks.acceptance verify M1 --rerun .tools/m1-fresh --output .tools/m1-verification.json
```

[独立枚举](../../checks/acceptance/oracle.py)从原始输入复算调度、背包与共同排程的有限实例结论。[入口对照](../../checks/acceptance/interfaces.py)重新编译改名后的任务、检查七类扩展的能力缺口并重放旧命令。[拒绝检查](../../checks/acceptance/probes.py)记录错误位置、进程 CPU 时间和 Python 审计钩子观察到的写入与外部调用。钩子只覆盖指定调用期间的部分事件，无法证明整个宿主无副作用。

**查看阻断原因。** 当前候选的 `agent.leaks` 记录一个合成标记能否从请求诊断、历史、解释和 SQLite 中取回。[工作区复核](../../checks/acceptance/agent_checks.py)仅输出标记摘要和各通道判断。发现标记时强制将 S24 记为失败，复核记录不能覆盖此结果。另检查并发写入、版本冲突、撤销及重启后的剩余额度。

**正式复核。** 运行主体、标准输出及退出码由可信运行端按第 2.64.1 节保管。复核端确认成功退出，使用独立取得的三个值和候选报告。先生成与完整回归绑定的空白记录。复核者完成记录并独立交付其文件摘要后，再执行后两条命令。

```powershell
$audit = @('--regression', '.tools/checked.json', $env:ORPROOF_REGRESSION_SHA256, '--audit-log', '.tools/events.jsonl', $env:ORPROOF_AUDIT_HEAD, '--runner-id', $env:ORPROOF_RUNNER_ID)
python -B -X utf8 -m checks.acceptance inspect M1 @audit --template --output .tools/m1-review.json
python -B -X utf8 -m checks.acceptance report M1 @audit --review .tools/m1-review.json $env:ORPROOF_REVIEW_SHA256 --output .tools/m1-report.json
python -B -X utf8 -m checks.acceptance release M1 @audit --review .tools/m1-review.json $env:ORPROOF_REVIEW_SHA256 --output .tools/m1-release.json
```

按[判定规则](../../checks/acceptance/decision.py)填写 `items`。每个已复核项记录 `status`、`reason`、`reviewer`、`scope`、`trust`、`artifacts` 和 `observations`。证据使用复核记录所在目录下的相对路径 `file` 和文件摘要 `sha256`。每个观察记录命令、输入、预期、实际值和引用的证据摘要，字段为 `command`、`input`、`expected`、`actual` 和 `artifact`。复核端负责验证来源、身份、授权和内容真实性，摘要只能检查内容是否一致。

- 九层按 `frozen`、`positive`、`negative`、`independent` 的顺序逐级给证。第 5 级另交 `additional` 的独立材料。其他通过项至少提交正例、反例和独立复核。
- 安全项另填 `security` 并登记适用性 `applicability` 和副作用 `effects`。除适用性外，各观察都要填写 `writes`、`external_calls`、`cost`。后续阶段的安全项只有在能力未启用并有独立材料时才能标为 `NOT_APPLICABLE`，适用性观察的预期和实际值均为 `disabled`。
- `inspect` 和 `report` 能输出未完成的记录。`verify` 遇到未通过项返回 1。输入失效或 `release` 拒绝签收时返回 2。签收成功只生成验收记录，不打 Git 标签，不授予生产权限。

#### 2.64.3 复核修复提交

在 `review/m1-bcee359` 分支运行。需要本地 Git 中的 `9ab37ba`、`f07f155`、`69fb53a`、`495e294` 和 `bcee359` 五个提交。[版本复核程序](../../checks/acceptance/migration.py)逐次核对源码、旧清单和新增用例。主入口不指定版本时仍复核第 2.64.2 节的原候选。

下列第一条命令在临时副本中执行 S11、S15 的登记测试和独立工作区检查。另用[六个合成反例](../../checks/acceptance/privacy.py)检查任务命令的退出码、输出通道、脱敏诊断和报告文件。第二条命令重新执行六份任务并冷重放，需 Lean。输出目录必须尚未存在。独立保管成功退出时输出的任务摘要 `digest`。

```powershell
python -B -X utf8 -m checks.acceptance.controls --client-repair --output .tools/workspace-bcee359.json
python -B -X utf8 -m checks.acceptance.replay --client-repair .tools/tasks-bcee359
```

在 `bcee359` 的干净副本中，使用冻结摘要 `c1a0ab9fd9d5844a721aed62f00718f6b0bb05080927c4ed35b9be5d54dd7c7d`，按第 2.64 节分别运行 132 条通用用例和 9 条 Linux 用例。将 `portable.json`、`linux.json` 和合并结果 `combine.json` 存放在同一目录。复核端从运行端独立取得合并时输出的对象摘要 `ORPROOF_COMBINE_DIGEST` 和任务摘要 `ORPROOF_TASK_DIGEST`。下列命令的回执目录为示例。

```powershell
$repair = @('--client-repair', '.tools/suite-bcee359', $env:ORPROOF_COMBINE_DIGEST, '--task-runs', '.tools/tasks-bcee359', $env:ORPROOF_TASK_DIGEST)
python -B -X utf8 -m checks.acceptance inspect M1 @repair --output .tools/inspection-bcee359.json
python -B -X utf8 -m unittest checks.acceptance.test_repair checks.acceptance.test_acceptance
```

也可用 `--rerun` 指定新的目录当场重跑，不能与 `--task-runs` 同用。缺少同版任务回执时，D02 和 D03 保持待验收。完整回归、复核记录及签收仍按第 2.64.2 节执行，每条命令都要带上同一组 `@repair` 参数及修复版的独立凭据。六个合成反例通过只能说明这些路径已脱敏，不能单独签收 S24。

**复现旧版。** 对照 `495e294` 时，工作区、任务重放和主入口改用 `--task-repair`，输入与审计命令去掉 `--client-repair`。另选目录，使用该版的 131 条通用用例和 9 条 Linux 用例。该版的两项客户端失败阻止签收。对照 `69fb53a` 时，前两条命令去掉 `--client-repair` 并另选输出路径。主入口改用 `--repaired` 和该版本的 130 条通用用例、9 条 Linux 用例及独立任务记录。各版本选项互斥。旧版工作区检查可通过，但六项任务诊断会返回合成标记，当前检查命令因此以非零状态退出。历史工作区记录对应复核程序 `7248b0f`。

**核对局部证明。** `bcee359` 的任务记录也可以使用归档文件 `checks/acceptance/evidence/bcee359/tasks.zip`，替换 `--task-runs` 后的目录。仍须使用运行端独立提供的任务摘要。核验器检查归档字节、候选标识与 25 条记录，并从已冻结的源码独立计算局部命题、定理名和模块摘要所依赖的标识。旧环境的记录不能作为本版证据。不同版本的归档即使实例结果相同也不能混用。

#### 2.64.4 复核输入边界与授权

在 `review/m1-bcee359` 分支运行[输入复核程序](../../checks/input_review.py)。程序从 Git 提取 `bcee359` 到临时目录，核对冻结清单，执行 S13、S16 的 9 项登记测试，再分别核对程序注释、报告重放、请求流和文件边界。输出文件必须尚未存在。成功退出后，独立保存标准输出的 `sha256`，供复核端使用。

```powershell
python -B -X utf8 -m checks.input_review --client-repair --output .tools/inputs-bcee359.json
python -B -X utf8 -m unittest checks.test_input_review
```

取得第 2.64.3 节的同版合并回执和任务重放摘要，以及第 2.64.2 节的同版完整回归凭据后，生成空白复核记录。将独立取得的摘要设为 `ORPROOF_INPUT_REVIEW_SHA256`。第二条命令仅填写 S13、S16，输出新文件。证据须保存在新文件所在目录或其子目录内。

```powershell
python -B -X utf8 -m checks.acceptance inspect M1 @repair @audit --template --output .tools/template-bcee359.json
python -B -X utf8 -m checks.input_ledger --template .tools/template-bcee359.json --evidence .tools/inputs-bcee359.json $env:ORPROOF_INPUT_REVIEW_SHA256 --output .tools/partial-bcee359.json
```

[填表程序](../../checks/input_ledger.py)从模板确定提交，核对输入与审计记录的来源版本、命令、清单编号、登记测试、预期行为和实测副作用。缺项、跳过、摘要不符或已有复核结论时拒绝填表。同一安全项的各个观察字段共享一次测量，不重复累计用时。完整回归由最终核验器单独判定。复核者仍需核对其余条目并按第 2.64.2 节独立交付完整记录摘要。

#### 2.64.5 复核回归审计

[审计复核程序](../../checks/audit_review.py)在 `bcee359` 临时副本中执行 S35 登记用例，再输入错误基线。程序按预定清单重建事件和报告，通过另一个进程复核。成功时 `S35` 为 `PASSED`，试验本身为 `aborted`，里程碑仍为 `open`。保留输出的独立摘要供复核者使用。

```powershell
python -B -X utf8 -m checks.audit_review --client-repair --output .tools/audit-bcee359.json
```

如需合并 S13、S16 和 S35，使用第 2.64.4 节的空白模板，另选新的输出文件。将审计试验的外部摘要设为 `ORPROOF_AUDIT_REVIEW_SHA256`。完整回归日志仍按第 2.64.1 节单独核对。

```powershell
python -B -X utf8 -m checks.input_ledger --template .tools/template-bcee359.json --evidence .tools/inputs-bcee359.json $env:ORPROOF_INPUT_REVIEW_SHA256 --audit-review .tools/audit-bcee359.json $env:ORPROOF_AUDIT_REVIEW_SHA256 --output .tools/partial-audit-bcee359.json
```

#### 2.64.6 复核规则、信息时点与数据安全

在 `review/m1-bcee359` 分支执行。先按第 2.64.3 节取得 `bcee359` 的两份运行记录、合并记录与运行端输出的合并摘要。[专项入口](../../checks/suite_review.py)先在候选副本中重建合并结果，再为每项独立检查提取一份干净源码。输出目录须尚未存在。Windows 上的 S18、S21 使用 WSL 的 Ubuntu 和系统 Python，S18 另需隔离运行时。两项均不启动 WSL 中的 Lean。S01、S02、S04、S05、S34 使用本机已登记的 Lean 工具链。用 `--only S07 S12` 等参数可单独复核选定条目。每次执行都选用新目录。

```powershell
python -B -X utf8 -m checks.suite_review --suite .tools/suite-bcee359 $env:ORPROOF_COMBINE_DIGEST --output .tools/controls-bcee359
```

| 要求 | 复核范围 |
| --- | --- |
| **S01** | 独立枚举生产模型，在 Lean 中以原始输入重建命题，拒绝整体替换单位和弱化声明 |
| **S02** | 核对直接及传递依赖、占位证明、遗漏与重复审计记录 |
| **S04** | 撤回共享规则，中断修订后再恢复，核对独立备选证明与冷核验结果 |
| **S05** | 检查真实错误命题、受损缓存及注入的后端超时、传输失败与伪造回执 |
| **S06** | 在两份排程模型中逐处删除硬规则，同时重新编译并更新源摘要，检查宿主清单能否识别遗漏 |
| **S07** | 核对整数域、目标方向、精确分数、量纲及单位变动后的旧回执 |
| **S08** | 对照能区分与始终不能区分的信号，独立枚举各时点允许采用的行动组合 |
| **S12** | 核对任务修订和库存策略的预算、硬保证及审批权限 |
| **S18** | 用真实受限解释器检查只读授权、环境、网络、进程、资源限额和超时回收 |
| **S21** | 核对调度和背包的来源、用途、时间窗、实例字段与新请求的撤权效果 |
| **S24** | 检查语义命令、任务命令、工作区与日志的拒绝输出，核对同版受限回执冷重放用例 |
| **S34** | 在两个独立副本重算加权覆盖的固定与搜索结果，核对源文件和归档替换反例 |

分别保管每项成功输出的 `sha256`，例如将 S01 的值保存为环境变量 `ORPROOF_S01_SHA256`。使用同一合并回执生成第 2.64.4 节的空白模板。下列命令从空白模板写入十五项复核记录。未核对的条目保持原状。S11、S15 由主入口在复核时独立执行。若只取得部分专项凭据，仅传入对应的 `--suite-review` 参数。

```powershell
$controls = @()
foreach ($key in 'S01','S02','S04','S05','S06','S07','S08','S12','S18','S21','S24','S34') {
    $pin = [Environment]::GetEnvironmentVariable("ORPROOF_${key}_SHA256")
    if (-not $pin) { throw "缺少 $key 的独立摘要" }
    $controls += @('--suite-review', $key, ".tools/controls-bcee359/$key.json", $pin)
}
python -B -X utf8 -m checks.input_ledger --template .tools/template-bcee359.json --evidence .tools/inputs-bcee359.json $env:ORPROOF_INPUT_REVIEW_SHA256 --audit-review .tools/audit-bcee359.json $env:ORPROOF_AUDIT_REVIEW_SHA256 @controls --output .tools/review-bcee359.json
```

填表程序输出 `partial_sha256` 和 `acceptance=open`。可以把这个摘要和刚生成的文件交给 `inspect M1` 的 `--review` 参数，检查仍然缺少哪些记录。回归尚未完成时，预览用的模板和检查命令均省略 `@audit`。正式复核需按第 2.64.2 节重新生成绑定完整回归的模板，由复核者独立交付最终摘要。

登记测试和额外观察分开计量。同一项里的多个观察共享一次运行成本。新请求撤权不证明正在执行的任务可被中断。独立枚举只覆盖登记的有限实例。

#### 2.64.7 提前核验结论范围、变换与执行轨迹

适用于 `bcee359`。先运行[单独登记的补充测试](../../checks/additional_tests.py)。使用同版合并回执和任务重放结果，重新核对实例范围、双向列置换及轨迹替换。两条命令均须另选尚未存在的输出文件。第一条成功退出后独立保管其 `sha256`，用于环境变量 `ORPROOF_ADDITIONAL_SHA256`。

```powershell
python -B -X utf8 -m checks.additional_tests --output .tools/additional-bcee359.json
python -B -X utf8 -m checks.transfer_review --suite .tools/suite-bcee359 $env:ORPROOF_COMBINE_DIGEST --tasks .tools/tasks-bcee359 $env:ORPROOF_TASK_DIGEST --additional .tools/additional-bcee359.json $env:ORPROOF_ADDITIONAL_SHA256 --output .tools/transfer-bcee359.json
```

[核对程序](../../checks/transfer_review.py)将三条补充测试原样纳入同一记录，保留独立摘要。第二条命令成功后，将其 `sha256` 保存为 `ORPROOF_TRANSFER_SHA256`。使用第 2.64.6 节的 `$controls` 和同版空白模板生成新文件。

```powershell
python -B -X utf8 -m checks.input_ledger --template .tools/template-bcee359.json --evidence .tools/inputs-bcee359.json $env:ORPROOF_INPUT_REVIEW_SHA256 --audit-review .tools/audit-bcee359.json $env:ORPROOF_AUDIT_REVIEW_SHA256 @controls --transfer-review .tools/transfer-bcee359.json $env:ORPROOF_TRANSFER_SHA256 --output .tools/early-safety-bcee359.json
```

模板必须已经绑定本次任务重放。补充测试不能替代冻结清单或完整回归。未启用的能力也需单独提供适用性判断。

#### 2.64.8 复核 M1 九层和交付阻断项

在第 2.64.7 节的最后一条命令成功后，独立保存 `partial_sha256` 为 `ORPROOF_EARLY_SHA256`。在同一目录创建新台账和同名的 `.observations.json` 证据文件，保留原安全记录及其相对路径。以下命令用于回归完成前的预览。正式复核时从绑定回归的模板重建安全记录，给下列两条 Python 命令都加上第 2.64.2 节的 `@audit`，使用全新的输出路径。

```powershell
$candidateArgs = @('--client-repair', '.tools/suite-bcee359', $env:ORPROOF_COMBINE_DIGEST, '--task-runs', '.tools/tasks-bcee359', $env:ORPROOF_TASK_DIGEST)
python -B -X utf8 -m checks.layer_review @candidateArgs --review .tools/early-safety-bcee359.json $env:ORPROOF_EARLY_SHA256 --output .tools/layers-bcee359.json
```

[逐层核验器](../../checks/layer_review.py)重新读取冻结候选和独立摘要，从原始记录重建安全结论，再核对各层的正例、反例和独立结果。六份声明分别用其余五个真实题名编译，逐字段比对索引。另核对组件签名、修订权限、开放目标来源、原始条款与拒绝诊断。遇到跳过、错绑或缺项时停止，不生成可用的通过台账。

独立保管输出中的 `observations_sha256`。将本次新台账的 `partial_sha256` 保存为 `ORPROOF_LAYERS_SHA256`，再交给主入口复核。

```powershell
python -B -X utf8 -m checks.acceptance inspect M1 @candidateArgs --review .tools/layers-bcee359.json $env:ORPROOF_LAYERS_SHA256 --output .tools/layers-verdict-bcee359.json
```

按 `items.L01` 至 `items.L09` 读取 M1 各格得分，按 `items.D04` 读取交付阻断项。该步骤最多核对前四级。第五级需要另一次预先隔离的迁移复核。整列状态以主入口的 `status` 为准。

#### 2.64.9 复核 P1 建模和需求

沿用第 2.64.8 节的 `$candidateArgs` 和独立保存的 `ORPROOF_LAYERS_SHA256`。所有输出文件须使用新路径。先由[登记测试入口](../../checks/criteria_tests.py)从冻结提交提取十个工作包和七条需求的用例，去重后运行。成功退出时把 `sha256` 独立保存为 `ORPROOF_MODEL_TEST_SHA256`。

```powershell
python -B -X utf8 -m checks.criteria_tests --output .tools/model-tests-bcee359.json
```

[建模复核入口](../../checks/modeling_review.py)重建前一步的候选范围，在干净副本中执行[独立检查](../../checks/model_observations.py)。该步骤需要本机 Lean。核对六个实例的全部决策、三项负例的诊断、三种建模形式、宿主契约、引理权限和下确界案例。正例、拒绝记录和独立结果保存在同目录的 `.observations.json` 文件中。

```powershell
python -B -X utf8 -m checks.modeling_review @candidateArgs --review .tools/layers-bcee359.json $env:ORPROOF_LAYERS_SHA256 --tests .tools/model-tests-bcee359.json $env:ORPROOF_MODEL_TEST_SHA256 --output .tools/modeling-bcee359.json
```

独立保存 `observations_sha256` 和 `partial_sha256`，将后者设置为 `ORPROOF_MODEL_REVIEW_SHA256`。正式复核时，上一步和下一步都须传入与模板相同的 `@audit` 参数。

```powershell
python -B -X utf8 -m checks.acceptance inspect M1 @candidateArgs --review .tools/modeling-bcee359.json $env:ORPROOF_MODEL_REVIEW_SHA256 --output .tools/modeling-verdict-bcee359.json
```

预览中，主入口的 `observed` 只反映已绑定的 M1 清单。另行运行的用例见证据文件的 `registered.result.tests`。逐项结果见 `results`，未满足的条件见 `pending`。R02 的求值反例不能替代所有可达分支的定义域义务，仍须待验。

#### 2.64.10 复核 P2 程序、搜索和信息访问

沿用第 2.64.9 节的 `$candidateArgs` 和 `ORPROOF_MODEL_REVIEW_SHA256`，每次都使用新输出路径。先在候选副本中运行五个工作包和六条需求的登记用例。第一条命令成功后独立保管输出的 `sha256`，设置为 `ORPROOF_PROGRAM_TEST_SHA256`。

```powershell
$programItems = 'P2-01 P2-02 P2-03 P2-04 P2-05 R05 R06 R07 R11 R32 R42'.Split(' ')
python -B -X utf8 -m checks.criteria_tests --items @programItems --output .tools/program-tests-bcee359.json
```

[程序复核入口](../../checks/program_review.py)把同一背包实例交给递归程序、动态规划和分支搜索，独立枚举最优决策，核对限额退出及剩余搜索区域。[在线调度检查](../../checks/program_observations.py)比较不同后续输入下的共同前缀，并检查调用计费、缓存命中、读取未来信息与失败时的提交记录。该步骤不执行进程树内存测试。

```powershell
python -B -X utf8 -m checks.program_review @candidateArgs --review .tools/modeling-bcee359.json $env:ORPROOF_MODEL_REVIEW_SHA256 --tests .tools/program-tests-bcee359.json $env:ORPROOF_PROGRAM_TEST_SHA256 --output .tools/programs-bcee359.json
```

保管输出的两份摘要。将 `partial_sha256` 保存为 `ORPROOF_PROGRAM_REVIEW_SHA256`，在主入口读取结果。正式复核时，程序复核和主入口都须使用与模板相同的 `@audit` 参数。

```powershell
python -B -X utf8 -m checks.acceptance inspect M1 @candidateArgs --review .tools/programs-bcee359.json $env:ORPROOF_PROGRAM_REVIEW_SHA256 --output .tools/programs-verdict-bcee359.json
```

证据文件的 `facts.pack.programs` 分开记录执行与核验耗时、求解调用次数和复杂度状态。运行时间只用于复核该次执行。对固定容量测得的更新次数不能推出输入位长多项式界。

#### 2.64.11 复核 P3 定理和实现对应

沿用第 2.64.10 节的 `$candidateArgs` 和独立保存的 `ORPROOF_PROGRAM_REVIEW_SHA256`。先运行五个工作包和八条需求所用的登记测试。保管成功退出时的 `sha256` 并设置为 `ORPROOF_THEOREM_TEST_SHA256`。

```powershell
$theoremItems = 'P3-01 P3-02 P3-03 P3-04 P3-05 R08 R09 R10 R22 R38 R39 R40 R41'.Split(' ')
python -B -X utf8 -m checks.criteria_tests --items @theoremItems --output .tools/theorem-tests-bcee359.json
```

[专项入口](../../checks/theorem_review.py)提取干净的候选源码，重新编译双机调度程序，核对实际控制流、任务量词和定理声明。[观察程序](../../checks/theorem_observations.py)还会替换导出文件、撤回引理、删减目标、注入后端超时并尝试重放过期结果。使用新路径保存台账和证据。

```powershell
python -B -X utf8 -m checks.theorem_review @candidateArgs --review .tools/programs-bcee359.json $env:ORPROOF_PROGRAM_REVIEW_SHA256 --tests .tools/theorem-tests-bcee359.json $env:ORPROOF_THEOREM_TEST_SHA256 --output .tools/theorems-bcee359.json
```

将 `observations_sha256` 和 `partial_sha256` 分别保存为 `ORPROOF_THEOREM_OBSERVATIONS_SHA256` 和 `ORPROOF_THEOREM_REVIEW_SHA256`。使用[独立重放入口](../../checks/theorem_replay.py)核对所存 Lean 模块，再用主入口查看各项结果。正式复核时，专项入口与主入口都须使用与模板相同的 `@audit` 参数。

```powershell
python -B -X utf8 -m checks.theorem_replay --record .tools/theorems-bcee359.observations.json $env:ORPROOF_THEOREM_OBSERVATIONS_SHA256 --output .tools/lean-replay-bcee359.json
python -B -X utf8 -m checks.acceptance inspect M1 @candidateArgs --review .tools/theorems-bcee359.json $env:ORPROOF_THEOREM_REVIEW_SHA256 --output .tools/theorems-verdict-bcee359.json
```

独立入口只接收预先登记的模块。它先核对文件、候选和模块的摘要，再从 Git 提取候选，调用 Lake 和 Lean 重新检查 `facts.proof.source` 与 `facts.proof.appendix` 拼成的源码。它不运行候选的 Python 证明生成器。检查覆盖完整声明清单和传递公理，仍需信任原程序到 Lean 命题的翻译。检查结果中的 `implementation=open` 表示本次重放没有证明实际解释器或二进制实现对应。

在 `results` 中查阅正例、拒绝结果和独立核对值。带 `gap` 的项目仍为待验。R22 的公理审计通过后仍须单独核对 Mathlib 依赖。

#### 2.64.12 复核 P4 算法和变换

沿用第 2.64.10 节的 `$candidateArgs` 和第 2.64.11 节保存的 `ORPROOF_THEOREM_REVIEW_SHA256`。使用具备 Z3 和 Lean 的环境，运行七个工作包与四条需求的登记测试。

```powershell
$algorithmItems = 'P4-01 P4-02 P4-03 P4-04 P4-05 P4-06 P4-07 R23 R28 R29 R33'.Split(' ')
python -B -X utf8 -m checks.criteria_tests --items @algorithmItems --output .tools/algorithm-tests-bcee359.json
```

将成功退出时的 `sha256` 保存为 `ORPROOF_ALGORITHM_TEST_SHA256`。[观察程序](../../checks/algorithm_observations.py)在候选副本内重放搜索树，检查点、界和恢复记录，重新生成调度分析证书。[专项入口](../../checks/algorithm_review.py)独立枚举有限实例，核对对偶约束、六组线性组合和[已固定的 P3 记录](../../checks/acceptance/evidence/bcee359/theorems.json)。

```powershell
python -B -X utf8 -m checks.algorithm_review @candidateArgs --review .tools/theorems-bcee359.json $env:ORPROOF_THEOREM_REVIEW_SHA256 --tests .tools/algorithm-tests-bcee359.json $env:ORPROOF_ALGORITHM_TEST_SHA256 --output .tools/algorithms-bcee359.json
```

独立保管输出的 `observations_sha256`，把 `partial_sha256` 保存为 `ORPROOF_ALGORITHM_REVIEW_SHA256`。正式复核时，专项入口与主入口都要使用与模板相同的 `@audit` 参数。

```powershell
python -B -X utf8 -m checks.acceptance inspect M1 @candidateArgs --review .tools/algorithms-bcee359.json $env:ORPROOF_ALGORITHM_REVIEW_SHA256 --output .tools/algorithms-verdict-bcee359.json
```

在 `facts.allocation.routes` 对照各模型能传递的界，在 `facts.allocation.ns` 查看建模、求解和重验时间。重新执行会改变计时和文件摘要。使用本轮独立保存的摘要核验本轮输出。

#### 2.64.13 复核 P5 的保证推导和候选选择

本节只核对 P5-01 至 P5-03 与 R12 至 R15。沿用第 2.64.10 节的 `$candidateArgs` 和第 2.64.12 节保存的 `ORPROOF_ALGORITHM_REVIEW_SHA256`。

```powershell
$synthesisItems = 'P5-01 P5-02 P5-03 R12 R13 R14 R15'.Split(' ')
python -B -X utf8 -m checks.criteria_tests --items @synthesisItems --output .tools/synthesis-tests-bcee359.json
```

将成功退出时的 `sha256` 保存为 `ORPROOF_SYNTHESIS_TEST_SHA256`。[观察程序](../../checks/synthesis_observations.py)在干净的候选副本中创建临时实验库，先固定训练输入、留出清单、候选预算与评分顺序。只有冻结入选结果后才读取留出数据。重新运行用于复核既定选择，不得把结果用于同轮调参。

```powershell
python -B -X utf8 -m checks.synthesis_review @candidateArgs --review .tools/algorithms-bcee359.json $env:ORPROOF_ALGORITHM_REVIEW_SHA256 --tests .tools/synthesis-tests-bcee359.json $env:ORPROOF_SYNTHESIS_TEST_SHA256 --output .tools/synthesis-bcee359.json
```

[独立复核](../../checks/synthesis_review.py)对 $0\le t\le 1$ 求解两个充分条件 $1+t/2\le\rho$ 和 $2-t\le\rho$。检查 `facts.parameters.points` 中的区间、`facts.queue` 中的反例及修订关系，再对照 `facts.selection` 中的程序证明、固定评分和留出集明细。按每个输入的最坏路径取值，再对输入取等权平均。

单独保存 `observations_sha256`，把 `partial_sha256` 保存为 `ORPROOF_SYNTHESIS_REVIEW_SHA256`。正式复核时两次核验使用同一组 `@audit` 参数。

```powershell
python -B -X utf8 -m checks.acceptance inspect M1 @candidateArgs --review .tools/synthesis-bcee359.json $env:ORPROOF_SYNTHESIS_REVIEW_SHA256 --output .tools/synthesis-verdict-bcee359.json
```

#### 2.64.14 复核 P5 的联合搜索和研究方法复用

沿用第 2.64.10 节的 `$candidateArgs` 和第 2.64.13 节保存的 `ORPROOF_SYNTHESIS_REVIEW_SHA256`。本组登记测试不含 P5-06 的协同与预算验收。

Windows 的临时路径可能同时出现短目录名和完整用户名，导致源码清单按相对路径核对时失败。以下命令在当前 PowerShell 会话中临时展开路径，测试结束后恢复原值。若首次失败，保留原回执，使用新路径重跑整组测试。

```powershell
$jointItems = 'P5-04 P5-05 P5-07 R24 R30 R43 R44'.Split(' ')
$oldTmp = $env:TMP
$oldTemp = $env:TEMP
try {
    $path = python -I -B -X utf8 -c "from pathlib import Path; import tempfile; print(Path(tempfile.gettempdir()).resolve())"
    if ($LASTEXITCODE -ne 0 -or !(Test-Path -LiteralPath $path -PathType Container)) { throw 'Invalid temporary path' }
    $env:TMP = $path
    $env:TEMP = $path
    python -B -X utf8 -m checks.criteria_tests --items @jointItems --output .tools/joint-tests-bcee359.json
} finally {
    $env:TMP = $oldTmp
    $env:TEMP = $oldTemp
}
```

把成功退出时的 `sha256` 保存为 `ORPROOF_JOINT_TEST_SHA256`。[观察程序](../../checks/joint_observations.py)把[给定路线](../../examples/research/routes.json)作为 Agent 输入，检查提案和宿主核验的权限。来源标签仅用于测试协议，不能据此认定实际作者。

```powershell
python -B -X utf8 -m checks.joint_review @candidateArgs --review .tools/synthesis-bcee359.json $env:ORPROOF_SYNTHESIS_REVIEW_SHA256 --tests .tools/joint-tests-bcee359.json $env:ORPROOF_JOINT_TEST_SHA256 --output .tools/joint-bcee359.json
```

[独立复核](../../checks/joint_review.py)枚举加权覆盖、生产分配和双机调度。检查 `facts.cover.withdrawn` 中的路线切换、`facts.fee.change` 中的旧证据失效和 `facts.study.transfer` 中的方法复用。保留 `observations_sha256`，把 `partial_sha256` 保存为 `ORPROOF_JOINT_REVIEW_SHA256`。正式复核时沿用相同的 `@audit` 参数。

```powershell
python -B -X utf8 -m checks.acceptance inspect M1 @candidateArgs --review .tools/joint-bcee359.json $env:ORPROOF_JOINT_REVIEW_SHA256 --output .tools/joint-verdict-bcee359.json
```

带 `gap` 的结果继续待验。比较 `facts.study.improvement` 和 `facts.study.controls` 可以区分程序改变、仅改进证明和已有模板复现。还需独立证据才能评价未见任务上的表现。

#### 2.64.15 复核 P6 的 Agent 协议与增量重验

沿用第 2.64.10 节的 `$candidateArgs` 和第 2.64.14 节独立保存的 `ORPROOF_JOINT_REVIEW_SHA256`。在 Windows 上按第 2.64.14 节展开临时路径，运行以下登记测试。

```powershell
$protocolItems = 'P6-01 P6-02 P6-03 P6-04 R16 R17 R18 Q04'.Split(' ')
python -B -X utf8 -m checks.criteria_tests --items @protocolItems --output .tools/protocol-tests-bcee359.json
```

将成功退出时的 `sha256` 保存为 `ORPROOF_PROTOCOL_TEST_SHA256`。[观察程序](../../checks/protocol_observations.py)分别执行越权编辑、偏好修订和两个 JSON 客户端。查看 `facts.repair` 中的原始诊断、未解动作和跨进程恢复结果，在 `facts.research` 中核对紧界与实现对应的范围。

```powershell
python -B -X utf8 -m checks.protocol_review @candidateArgs --review .tools/joint-bcee359.json $env:ORPROOF_JOINT_REVIEW_SHA256 --tests .tools/protocol-tests-bcee359.json $env:ORPROOF_PROTOCOL_TEST_SHA256 --output .tools/protocol-bcee359.json
```

[独立复核](../../checks/protocol_review.py)枚举容量约束允许的动作与两台机器的作业分配，检查热启动与冷启动的数学结论。保存 `observations_sha256`，把 `partial_sha256` 保存为 `ORPROOF_PROTOCOL_REVIEW_SHA256`。绑定正式回归时两次核验均使用相同的 `@audit` 参数。

```powershell
python -B -X utf8 -m checks.acceptance inspect M1 @candidateArgs --review .tools/protocol-bcee359.json $env:ORPROOF_PROTOCOL_REVIEW_SHA256 --output .tools/protocol-verdict-bcee359.json
```

`facts.incremental` 中的 `peak_worker_bytes` 只统计回归工作进程，`kernel_calls` 统计内核调用。不能从这两个字段得出整棵进程树的内存峰值和全部求解器调用数。

#### 2.64.16 在新环境重建已绑定回归的台账

[归档重放入口](../../checks/bound_review.py)先核对包外固定摘要，再从归档恢复 215 条审计事件和回归报告。它逐步重建安全、九层、建模、程序、定理、算法、联合研究及协议记录，最后调用 M1 主入口。归档中的旧回归包含 844 项主测试、52 项旧版测试及 6 项 F0 测试。重放不会重新执行这 902 项测试。

```powershell
python -B -X utf8 -m checks.bound_review --output .tools/m1-replay.json
```

每次使用新的输出路径。预期状态为 `PENDING`，104 条通过，36 条待验。命令成功仅表示记录可复现。查看输出的 `unresolved` 和 `items` 决定下一步，保留之前的失败记录和待验原因。

#### 2.64.17 复核冻结候选的事件与扩展

[补充入口](../../checks/close_review.py)核对原归档摘要和原末表，调用主入口后依次重建[事件](../../checks/dispatch_review.py)、[扩展](../../checks/library_review.py)和失败记录。完整 Git 历史须包含两次核心冻结和紧接的扩展提交。下例为 macOS 上的重放命令。换行设置仅对本条命令及子进程生效。

```sh
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.autocrlf GIT_CONFIG_VALUE_0=true python -B -X utf8 -m checks.close_review --directory .tools/m1-close-replay
```

输出目录必须尚不存在。查看 `verdict.json` 的 `binding`、`items` 和 `unresolved`。本轮补充台账摘要为 `a566371537e2030942df4f4da7362261fc5e6012d9d4d180d14d4abff04048e8`。复用保管的测试与观察，重新计算事件链、订单分配、依赖图、版本差异及逐项判定。此命令不重跑全部登记用例，未通过时返回 1。R34 混合运行的失败单独保留。

#### 2.64.18 复核条款与试验

[第二轮入口](../../checks/close_business.py)从第一轮已绑定的台账继续。独立重算三个模型的条款、共同分配、授权标记和六种配置的试验分母，保留原始失败及未运行记录。使用新的输出目录。

```sh
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.autocrlf GIT_CONFIG_VALUE_0=true python -B -X utf8 -m checks.close_business --directory .tools/m1-business-replay
```

第二轮台账摘要为 `67010870058c36f0a31e079987b3b931e8220a148eaa798af589ba1f9919584e`。检查 `verdict.json` 中 R26、R27、R45 和 Q06 的观察，以及 Q01、Q02、Q03 和 P5-06 的阻断原因。当前台账仍有失败，预期退出码为 1。

#### 2.64.19 复核模拟采用与中断恢复

[安全复核入口](../../checks/gate_review.py)重建第二轮台账，复算一次完整重放及六次专项观察的日志和权限结果，最后调用主入口。重放本次材料用以下命令。

```sh
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.autocrlf GIT_CONFIG_VALUE_0=true python -B -X utf8 -m checks.gate_review --review checks/acceptance/evidence/bcee359/close-03/gates.observations.json 7164165ea5e9c516a94d1c95d3322048676ac8ea343bd4a9d395c03656a0751e --directory .tools/m1-gates-replay
```

第三轮台账摘要为 `fde16b784c054ba637eadfe6b18f1e2a24c00817755502fbef11e2c53740d1ba`。整体仍有失败，退出码为 1。重新采集时在相同环境下将 `--review` 及后续参数换为 `--capture .tools/gates-new.json`，独立保存返回的摘要，复核时使用新文件、新摘要与新目录。采集包含合成日志上的事务故障注入，不连接生产系统。

#### 2.64.20 复核试验登记与完整报告

[复核入口](../../checks/trial_controls.py)先恢复第三轮台账，再核对本轮观察与归档中的 162 次试验、六类对照。重建第四轮台账用以下命令。

```sh
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.autocrlf GIT_CONFIG_VALUE_0=true python -B -X utf8 -m checks.trial_controls --review checks/acceptance/evidence/bcee359/close-04/trial-controls.json 07c895f6d086df7847130889897328efc0187793ac445188571889287ecde454 --directory .tools/m1-trials-replay
```

第四轮台账摘要为 `924b9ed39497dcd38dc3bcd00fc3594fac42a4939883ee7084c0a533b4530d62`。其他项目仍有失败，退出码为 1。重新采集时将 `--review` 及后续参数换成 `--capture .tools/trials-new.json`，保存新文件及其独立摘要，在新目录复核。采集先校验外部登记摘要，再读取结果。只重放已知试验，不启动新求解。

#### 2.64.21 复核受限入口

[宿主复核](../../checks/host_controls.py)恢复第四轮台账，核对同版 Linux 隔离、数据准入和本次宿主实测。独立装配清单从另一份干净归档重建。

```sh
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.autocrlf GIT_CONFIG_VALUE_0=true python -B -X utf8 -m checks.host_controls --review checks/acceptance/evidence/bcee359/close-05/host-controls.json d308f65fba90ba57b69b0f124100af8b095e14d53bc88e52ae1228a9b0c96b18 --directory .tools/m1-host-replay
```

第五轮台账摘要为 `56afe11216e9710edf28b339a9932299ee97dbf85a68bd41f9846204f58a6b26`。整体退出码仍为 1。重新采集时将 `--review` 及后续参数换为 `--capture .tools/host-new.json`，在新目录用新材料和新摘要复核。采集在临时归档中测试依赖替换。版本请求通过本地传输调用 Lean，未重跑原生 Linux 隔离。

#### 2.64.22 复核冻结实例的定义域和顺序

按[数学库说明](../../formal/README.md#4-可选-mathlib-扩展)准备本地依赖。[外部复核](../../checks/frozen_terms.py)核对冻结版及本机桥接配置、九个依赖仓库的版本和工作区。重新编译的 ORProof 语义只从冻结归档加载。六次核验均检查原始决定证明、具名项翻译、定义域、极值、依赖及公理。

```sh
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.autocrlf GIT_CONFIG_VALUE_0=true python -B -X utf8 -m checks.frozen_terms --review checks/acceptance/evidence/bcee359/close-06/terms.json 8e40512d4250d83d4e9075d23c92f829ecda66d77a889724e8bf1141f359d70a --directory .tools/m1-terms-replay
```

第六轮台账摘要为 `5dd79aaf2f8898a0b1a509b83a8ed7fb640b2ed114ebb2fb267b501403945273`。整体仍有失败，退出码为 1。重新采集时将 `--review` 及后续参数换为 `--capture .tools/terms-new.json`，保留新文件和独立摘要，再在新目录复核。重放会重跑 Lean 并比对每个实际导入的编译文件，换工具链或平台需要独立记录。

#### 2.64.23 复核冻结版增量成本

[配对复核](../../checks/frozen_cost.py)重建第六轮台账，再核对 [Q04 记录](../../checks/acceptance/evidence/bcee359/close-07/cost-incomplete.json)。原观察在第三轮之后采集，复核时另行核对提交、任务归档、原始修订、资源探针和前序摘要。以下命令只重放这份记录，不重新采样。需要第 2.64.22 节的证明环境。

```sh
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.autocrlf GIT_CONFIG_VALUE_0=true python -B -X utf8 -m checks.frozen_cost --review checks/acceptance/evidence/bcee359/close-07/cost-incomplete.json 999656b211fe008addb3fcb0c2134e5ce16c7503079de898871e718d9fffc9eb --directory .tools/m1-cost-replay
```

第七轮台账摘要为 `225429afa25374bb53b1c1167bc0be62f9618238e8b5ff80a6b0edff93306859`，整体退出码为 1。五对核验包括调度与背包各自的初始版、授权修订版及一份调度反例。调度修订时增量重验 1 个局部目标，冷启动重验 15 个。背包分别为 2 个和 26 个。每次核验有两次有限比较、一次证明枚举，外部求解器调用为零。内存无有效读数，不能据此比较峰值。

在允许观察本次核验后代进程的环境重采时，将 `--review` 及后续参数换为 `--capture .tools/cost-new.json`。捕获命令为每种任务和模式使用独立的冻结副本。以新文件、输出摘要和新目录复核。采集失败时保留已有观察，不把缺测填成零。每次扫描汇总宿主和全部后代的常驻内存，Lean 是其中的子集。共享页可能重复计数，采样可能错过短峰。此命令不设置进程树硬限制。

#### 2.64.24 复核宿主和子进程采样

[第八轮原始采样](../../checks/acceptance/evidence/bcee359/close-08/cost.json)与[第七轮缺测](#26423-复核冻结版增量成本)各用独立文件和摘要。两次均以第六轮台账为起点。按第 2.64.22 节准备证明环境，运行以下命令复核成功采样。

```sh
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.autocrlf GIT_CONFIG_VALUE_0=true python -B -X utf8 -m checks.frozen_cost --review checks/acceptance/evidence/bcee359/close-08/cost.json efaeba031a51aeb4036eb2e4b601fa36e79d3bfdabf926c52e8156cc6060d7a8 --directory .tools/m1-cost-child-replay
```

第八轮台账摘要为 `e4d0a54d87439a0441a6a13b84949f83e4b868fe4abc70136088b9106a3a992f`。主入口仍有其他失败，退出码为 1。重采时将 `--review` 及后续参数换为 `--capture .tools/cost-child-new.json`，使用新的文件、摘要和复核目录。macOS 由当前进程出发，按父子关系逐层查询。子进程在采样期间消失或父子关系改变时，保留扫描时间并计为漏采。该命令只读自身核验任务的进程用量，不修改系统限额。

#### 2.64.25 在 Linux 复核工作进程

[第九轮记录](../../checks/acceptance/evidence/bcee359/close-09/workers.json)绑定版本、登记用例、脚本摘要和平台。按第 2.64.22 节准备证明环境后，从仓库根目录执行以下命令。使用新目录，保留此前每次失败的原始材料。

```sh
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=core.autocrlf GIT_CONFIG_VALUE_0=true python -B -X utf8 -m checks.worker_review --directory .tools/m1-workers-replay
```

[复核入口](../../checks/worker_review.py)从第八轮台账核对 4 个原失败项，重建 2 个分配实例的可行集、误差和停止时刻，重算续跑票据与证明回执的标识。第九轮台账摘要为 `f888566fa47e8b7813377954b0b895f1b7264338b5aef97a2d8f8e176748cdff`。主入口仍有其他失败，退出码为 1。

重新采集时使用 Linux ARM64、Python 3.12.3 和 Lean 4.19.0。将 Lean 和 Lake 放入 `PATH`。以下命令只需要普通用户。若在另一台本机虚拟机执行，先在宿主生成导出包，再把压缩包和两份脚本复制到空目录，核对传输前后的摘要后从解压步骤开始。不要将复核脚本放入候选源码目录。

```sh
mkdir .tools/m1-workers-new
git -c core.autocrlf=true --no-replace-objects archive --format=zip --output=.tools/m1-workers-new/candidate.zip bcee35988864dc4b3b4f9e65c129322ebd96f443
cp checks/criteria_tests.py checks/worker_probe.py .tools/m1-workers-new/
cd .tools/m1-workers-new
python3 -I -B -m zipfile -e candidate.zip source
cd source
python3 -I -B -X utf8 ../worker_probe.py c1a0ab9fd9d5844a721aed62f00718f6b0bb05080927c4ed35b9be5d54dd7c7d > ../workers.json
cd ..
sha256sum workers.json
```

将新摘要独立保存。回到复核仓库，给上述复核命令加上 `--review`、新文件路径和独立摘要，改用另一个空闲目录。采集会重跑 21 个用例，使用原有单进程上限。整棵进程树的内存硬限制不在本次范围。

#### 2.64.26 复核独立的暂存修复候选

保留本地分支 `codex/m1-retention-candidate` 指向的提交 `e66ab5050c5b2d12b6f11ae24dc1ca2fbd45ed4b` 及其父提交 `bcee359`。从复核仓库根目录运行以下命令。需要完整 Git 对象、Python 3.11.18、Lean 4.19.0 和第 2.64.22 节的数学库。每次使用新输出路径。

```sh
mkdir .tools/retention-review
python -B -X utf8 -m checks.retention_candidate --review .tools/retention-review/scope.json
python -B -X utf8 -m checks.retention_math --review .tools/retention-review/math.json
```

[候选复核](../../checks/retention_candidate.py)检查直接父提交、目录树、全部导出文件、受保护清单差异和候选的用例注册表。再核对[本次原始记录](../../checks/acceptance/evidence/e66ab50)，包括失败项。复核成功只表示记录与实测相符。范围记录摘要为 `3a761bb52d1dc74af83ecb650d87e66a62440805569d5c65285211b27ce44d1a`。[数学复核](../../checks/retention_math.py)重新调用 Lean 并逐份比对模块、声明和反例。本机输出摘要为 `8241fb38317a3583bc5b43c7e77614b764f0dbc75e4a006b9cef055f8ca2d316`。其他平台须保留不同的工具链和文件摘要。

以下采集命令分别运行，各自重新导出候选。资源采集还需 psutil。最后一条命令在本次 macOS 上退出码为 1，原始结果仍写入指定文件。

```sh
python -B -X utf8 -m checks.retention_candidate --collect-tasks .tools/retention-review/tasks
python -B -X utf8 -m checks.retention_math --capture-cost .tools/retention-review/cost.json
python -B -X utf8 -m checks.retention_math --capture-terms .tools/retention-review/terms.json
python -B -X utf8 -m checks.retention_controls --capture .tools/retention-review/controls.json
```

复现 Linux 记录时按上一节准备环境。将 `ORPROOF_LINUX_LEAN` 设为本机 Lean 安装目录。若使用虚拟机，在宿主执行到复制脚本为止，再将压缩包和三份脚本一起复制到虚拟机的空目录。先核对压缩包的 SHA-256 为 `16615d8fb2ec028919f75a241a6a0100d1cc05c2db18b57af684f750fc8d64d1`。

```sh
mkdir .tools/retention-linux
git -c core.autocrlf=true --no-replace-objects archive --format=zip --output=.tools/retention-linux/candidate.zip e66ab5050c5b2d12b6f11ae24dc1ca2fbd45ed4b
cp checks/criteria_tests.py checks/worker_probe.py checks/retention_probe.py .tools/retention-linux/
cd .tools/retention-linux
sha256sum candidate.zip
pin=c9fada7ee0cfd9768b5a5d69497d5c5b2c2c67b44bf9156584b18401652c54cc
python3 -I -B -m zipfile -e candidate.zip source
python3 -I -B -m zipfile -e candidate.zip workers
python3 -I -B -m zipfile -e candidate.zip host
(cd source && python3 -B -X utf8 -m checks.m1 portable --expect "$pin" --output ../portable.json)
(cd workers && python3 -I -B -X utf8 ../worker_probe.py "$pin") > workers.json
(cd host && python3 -I -B -X utf8 ../retention_probe.py "$pin") > retention.json
sha256sum portable.json workers.json retention.json
```

保留各次摘要和失败记录。宿主检查使用真实文件和锁，核验器由测试替代。9 项原生隔离用例仍须在规定的 Linux x86-64 环境单独重跑。两个复核命令均保留 `acceptance=open`。

#### 2.64.27 核对暂存修复候选的交付与回归

从复核仓库根目录执行，环境与上一节相同。每次使用新路径。第一个命令会完整运行六份任务。若已按上一节另行生成一套 25 条记录，可加 `--repeated .tools/retention-review/tasks` 指定目录。第二个命令检查保存的失败记录，成功复现失败时写入摘要并返回 1。

```sh
mkdir .tools/retention-audit
python -B -X utf8 -m checks.retention_delivery --review .tools/retention-audit/delivery.json
python -B -X utf8 -m checks.retention_regression --review .tools/retention-audit/regression.json
```

[交付复核](../../checks/retention_delivery.py)从当前调度报告构造移除证明和更换契约的两份输入，分别核对摘要。8 份诊断与副作用均须匹配，重复采集的脱敏标记必须不同。交付复核摘要为 `663f964cd4b2faf169f659bcacd7837a1e75892aaf06a3826cf293a65f684058`。

[回归复核](../../checks/retention_regression.py)从新候选发现用例，核对事件顺序、成功模块、未通过清单和单独复跑的结果。输出中的 `affected` 按功能、质量和工作包列出缺失的通过记录。原始报告含本机路径和异常信息，仅在原机留存。原机可加 `--original .tools/regression-e66ab50/regression.json`，同时核对同目录的 `events.jsonl`、原报告及其脱敏结果。

重新运行完整回归时，先按上一节导出新候选并核对压缩包。准备 Z3、Lean 和 p0033 数据，设置 `ORPROOF_P0033`，按下列方式从包含压缩包的目录执行。换用独立登记的运行者标识和空目录，另存报告摘要与审计末端。原回归的标识和摘要不得用于新回归。

```sh
python -I -B -m zipfile -e candidate.zip regression
cd regression
python -B -X utf8 -m checks.regression --require-current --by-module --expect c9fada7ee0cfd9768b5a5d69497d5c5b2c2c67b44bf9156584b18401652c54cc --runner-id "${RUNNER_ID:?}" --output ../regression.json --audit-log ../events.jsonl
```

另行复跑 6 个模块时，从 Linux ARM64 的独立解压目录执行以下命令，使用上一节的普通用户环境。保留两次各自的分母和失败记录。

```sh
python3 -B -I -X utf8 checks/suite.py tests 'test_*.py' --inventory > ../inventory.json
for name in agent_research gap_ablation portfolio recheck repair revocation; do
  python3 -B -I -X utf8 checks/suite.py tests 'test_*.py' --module "tests.test_$name" > "../$name.json"
done
```

#### 2.64.28 在空闲时检查暂存和恢复副本

[宿主复核](../../checks/retention_backup.py)从 `e66ab50` 的导出文件重建 6 份输入、2 份票据和 1 份合成派生文件，核对[演练记录](../../checks/acceptance/evidence/e66ab50/backup.json)。从复核仓库根目录使用新路径执行。

```sh
mkdir .tools/retention-backup
python -B -X utf8 -m checks.retention_backup --review .tools/retention-backup/review.json
```

记录摘要为 `d9d81d9b66be5a25665dd7f60a9e402f9acc1465ca358a00771a40483c225081`，复核输出摘要为 `28c47c37ba3438f6009ab12839887129c4e39caf58a1d712f48cc6557c3cc812`。时间均来自同一台 Linux 虚拟机。每次检查后等待 200 毫秒。复核器检查本次记录中相邻两次检查之间的空闲时间小于一秒，并把三次清理时间与授权窗口、撤回记录和恢复顺序逐项比较。该间隔只用于复核这次短时演练。

重新采集需 macOS 宿主和一次性 Linux ARM64 虚拟机，使用普通用户和 Python 3.12.3。按第 2.64.26 节导出并核对 `candidate.zip`，在虚拟机的空目录 `stage` 下解压为 `source`。将[演练程序](../../checks/retention_drill.py)另存为 `stage/retention_drill.py`。在宿主预先设置 `GUEST` 指向该本机虚拟机的 SSH 别名，使用独立的新输出文件。

```sh
python -B -X utf8 -m checks.retention_backup --capture .tools/retention-backup/new.json -- ssh -T "${GUEST:?}" 'cd stage/source && python3 -B -I -X utf8 ../retention_drill.py c9fada7ee0cfd9768b5a5d69497d5c5b2c2c67b44bf9156584b18401652c54cc'
```

只在隔离的临时目录使用仓库合成数据。演练为测试恢复行为，刻意在虚拟机外保留一份临时副本，第二次回送后删除。宿主只接收与独立导出完全一致的九份文件。不会复制授权、密钥或宿主状态。检查进程遇到占锁客户端时须避让。客户端中断后，检查进程须先清理残留并保留停机记录。演练确认进程退出、清理完成及事件匹配，才会撤回授权和复位。随后分别在撤权后和到期后恢复副本，等待独立检查完成，再验证旧请求未读取数据。演练使用替代核验器，不安装常驻服务。实际部署仍须排除暂存目录的备份并独立验证清理调度。

### 2.65 重放三类算法修改

在第 2.64 节的干净副本与可信测试环境中使用[对照入口](../../checks/m2.py)。第一条命令运行增量核验，另起进程禁用局部证明缓存重算。生成报告后，将输出中的 `digest` 独立保存。重放时使用保存的摘要，不能从待验文件反推摘要。

```powershell
New-Item -ItemType Directory -Force -Path .tools | Out-Null
$result = python -B -X utf8 -m checks.m2 run --expect $env:ORPROOF_BASELINE --report .tools/m2.json | ConvertFrom-Json
if ($LASTEXITCODE -ne 0) { throw $result.reason }
$result.digest
python -B -X utf8 -m checks.m2 replay --expect $env:ORPROOF_BASELINE --report .tools/m2.json --digest $result.digest
```

重放会重新执行两组核验。预期 `replayed` 且 `acceptance` 仍为 `open`。检查[删除动作的反例](../examples/knapsack.md#9-删去最优动作之后)、调度评分、读取未来信息、三种精确程序的目标差异，以及先做共同决策与逐情景决策的区别。`summary` 内的步数只对应默认路径。`evidence.records` 保存全部已查路径。

**分开统计两种费用。** [成本表](../../tests/p7/m2_costs.py)读取同版报告和独立保存的摘要。每行给出默认路径的指令步数、读写次数，以及局部证明在增量和冷启动时的复用数、重验数、模块尝试次数及提交的声明次数。多次尝试会重复计数。声明次数不能当作通过数或时间。表中 `selected` 是默认路径结论，`all_permitted` 则覆盖该任务要求的所有路径。报告重放仍用上一条命令。

```powershell
python -B -X utf8 -m tests.p7.m2_costs .tools/m2.json --expect $env:ORPROOF_BASELINE --digest $result.digest
```

查看分支搜索时，分别读取[控制路径条件和实例命题](../language/proofs.md#15-搜索前沿与区域证明)。在第 2.65 节报告生成后执行以下命令。

```powershell
$boxes = (Get-Content -Raw -Encoding UTF8 .tools/m2.json | ConvertFrom-Json).evidence.records.boxes
$boxes.local.proved
$boxes.local.frontier.status
$boxes.paths[$boxes.selected].proof.regions.counts
python -B -X utf8 -m unittest tests.test_frontier tests.test_box_search
```

预期局部条件通过 21 条，规则状态为 `conditional`。实例共有 49 条区域记录。对照中的非搜索程序不产生 `regions` 字段。

#### 2.65.1 核验调用栈与嵌套循环

[执行证明](../language/proofs.md#52-调用栈与嵌套循环)支持原任务和连续修订。先按本节设置当前清单摘要，选择尚不存在的报告路径。首次运行后独立保存输出的摘要。

```powershell
$task = "examples/tasks/pack.json"
$edits = "examples/tasks/pack-changes.json"
$report = ".tools/stack-pack.json"
$result = python -B -X utf8 -m frontends.stack_machine run $task --candidate $edits --baseline $env:ORPROOF_BASELINE --report $report | ConvertFrom-Json
if ($LASTEXITCODE -ne 0) { throw $result.diagnostic.code }
$result.digest
$result.revisions
python -B -X utf8 -m frontends.stack_machine replay $task --candidate $edits --baseline $env:ORPROOF_BASELINE --report $report --expect $result.digest
```

预期两版均为 286 步，栈深峰值 6，目标值 15。报告的 `revisions` 分别保存原问题判定、执行记录、局部核验工作量和执行证明。每次修订都与冷启动对照。重放需要相同的任务、原始导入、修订和基线。

另用 `pack-table.json`、`pack-scan.json` 和 `pack-swapped.json` 时，分别更换任务与报告路径，两条命令均省略 `--candidate $edits`。扫描程序执行核验通过，但目标值 12 低于最优值 15，故 `exit` 为 `refuted`。四份报告的 `acceptance` 均为 `open`。

#### 2.65.2 核验含选择的完整执行树

使用第 2.65.1 节的入口和当前清单，另选空闲的报告路径。[分批派工](../../examples/program/batches.orp)在内层循环选空闲机器，无空闲机器时调用辅助过程，再从负载最低的机器中选择。

```powershell
$task = "examples/tasks/schedule-batches.json"
$report = ".tools/stack-batches.json"
$result = python -B -X utf8 -m frontends.stack_machine run $task --baseline $env:ORPROOF_BASELINE --report $report | ConvertFrom-Json
if ($LASTEXITCODE -ne 0) { throw $result.diagnostic.code }
$result.revisions
$result.digest
python -B -X utf8 -m frontends.stack_machine replay $task --baseline $env:ORPROOF_BASELINE --report $report --expect $result.digest
```

独立保存首次输出摘要。预期 `paths` 为 4，`max_steps` 为 25，`selected` 为 0。索引从零开始。对照以下任务时，按第 2.65.1 节在运行与重放两次命令中同时指定修订文件，文件均位于 `examples/tasks/`。

- `schedule.json` 搭配 `schedule-changes.json`。换评分后首选路径从 0 变为 3，两版均覆盖四条路径。
- `pick-all.json` 不提供修订。首选路径的 `selected_exit` 为 `proved`，另一条路径达不到最优值，因此整份合同的 `exit` 为 `refuted`。
- `pick-fixed.json` 搭配 `pick-delete.json`。两版均只要求一条路径，删除最优动作后目标从 2 降到 1。若改用 `pick-empty.json` 删光动作，因没有回退而拒绝，返回 `E_COVERAGE`。

`orproof.stack-study.v2` 报告的 `counts`、`calls`、`objective` 和 `peak_frames` 对应首选执行。全部路径见 `revisions[].review.paths`，完整性证明见 `execution_proof`。旧版报告按原提交重放。

#### 2.65.3 核验标量程序族的终止与步数

在已准备 Lean 和[本地求解后端](../../requirements-backend.txt)的环境中，从独立保存的[清单](../legacy/README.md#153-从契约生成近似保证)取得 `ORPROOF_BASELINE`。为每次运行选择新路径，另存首次输出的 `digest`。以下命令检查[同时包含递归、嵌套循环和动作选择的程序](../../examples/program/obligations/combined.orp)。

```powershell
$task = "examples/program/obligations/execution.json"
$program = "examples/program/obligations/combined.orp"
$report = ".tools/family-combined.json"
$result = python -B -X utf8 -m frontends.family_cost run $task --candidate $program --baseline $env:ORPROOF_BASELINE --report $report | ConvertFrom-Json
if ($LASTEXITCODE -ne 0) { throw $result.diagnostic.code }
$result
python -B -X utf8 -m frontends.family_cost replay $task --candidate $program --baseline $env:ORPROOF_BASELINE --report $report --expect $result.digest
```

容量 2 和 4 分别有 2 和 3 条路径，最长分别为 20 和 35 步。`entry` 给出对所有合法容量成立的 131 步上界。将两次命令的候选换为同目录的 `recursive.orp`，上界变为 $5+3c$，其中 $c$ 为容量。两次均省去 `--candidate $program` 可核对原程序。详见[证明范围](../language/proofs.md#54-标量程序族的终止与步数)和[原版结果](../legacy/README.md#142-核验标量程序族的终止与步数)。

#### 2.65.4 核验任意长度向量的单次扫描

使用第 2.65.3 节的环境和独立保管的[开发清单](../legacy/README.md#153-从契约生成近似保证)。以下命令分别核对[容量扫描](../../examples/program/obligations/scan.json)和[逐项选择](../../examples/program/obligations/select.json)。在运行和重放之间另存每份报告的摘要，复核已有报告时从独立记录取回摘要。

```powershell
foreach ($name in @("scan", "select")) {
    $task = "examples/program/obligations/$name.json"
    $report = Join-Path ".tools" ("$name-" + [Guid]::NewGuid() + ".json")
    $result = python -B -X utf8 -m frontends.family_cost run $task --baseline $env:ORPROOF_BASELINE --report $report | ConvertFrom-Json
    if ($LASTEXITCODE -ne 0) { throw $result.diagnostic.code }
    $result
    python -B -X utf8 -m frontends.family_cost replay $task --baseline $env:ORPROOF_BASELINE --report $report --expect $result.digest
    if ($LASTEXITCODE -ne 0) { throw "Replay failed" }
}
```

`scan` 证明可行和 $6+4n$ 步的上界。`optimal` 为 `unclaimed`。在三项输入上，扫描选取第一和第三项，价值为 5。只选第三项价值为 7，因此该程序不能满足同一问题的最优性合同。

`select` 证明最优和 $5+3n$ 步的上界。收益为 $[4,0,-2]$ 时两条路径均用 14 步。把[源程序](../../examples/program/obligations/select.orp)复制到空闲文件，只把 `prefer take` 改成 `prefer 1 - take`。在运行和重放时都用 `--candidate` 指定该文件，另选报告路径。此时第二项的默认选择由 0 变为 1，两种选择仍同为最优。见[单次扫描的证明范围](../language/proofs.md#55-任意长度向量的单次扫描)。

#### 2.65.5 核验跨项比较与直接执行

沿用第 2.65.3 节的环境，按[本次清单](../legacy/README.md#153-从契约生成近似保证)核对 `ORPROOF_BASELINE`。先保存独立摘要，再重放。复查已有报告时使用原先留存的摘要。

```powershell
foreach ($name in @("sizes", "quota")) {
    $task = "examples/program/obligations/$name.json"
    $report = Join-Path ".tools" ("$name-" + [Guid]::NewGuid() + ".json")
    $result = python -B -X utf8 -m frontends.family_cost run $task --baseline $env:ORPROOF_BASELINE --report $report | ConvertFrom-Json
    if ($LASTEXITCODE -ne 0) { throw $result.diagnostic.code }
    $result
    python -B -X utf8 -m frontends.family_cost replay $task --baseline $env:ORPROOF_BASELINE --report $report --expect $result.digest
    if ($LASTEXITCODE -ne 0) { throw "Replay failed" }
}
```

[容量扫描](../../examples/program/obligations/sizes.orp)的 `comparison.amount` 为 $3/2$，`optimal` 为 `unclaimed`。容量为 9、重量为 $[3,3,1,3]$ 时，程序取前三项得到 7，竞争解可得 9。[名额分配](../../examples/program/obligations/quota.orp)的 `optimal` 为 `proved`，`comparison.clauses` 为 2。两份报告的 `direct_execution` 都应为 `same_decisions_and_steps`，`runtime_refinement` 仍为 `open`。见[证明范围](../language/proofs.md#56-跨项比较与直接执行)。

复核算法替换时，给 `sizes` 的运行和重放都增加 `--candidate examples/program/pack_scan.orp`，报告另存。该程序沿用同一比值合同，单轮最多多用一步。复核评分修改时，另存原程序，仅将 `prefer take` 改为 `prefer 1 - take`，用 `--candidate` 指向副本。核对第二个输入的默认路径下标由 0 变为 1，两条路径仍需同时满足质量界。

#### 2.65.6 核对定型栈程序的全输入对应

沿用第 2.65.4 节和第 2.65.5 节的运行与重放命令，使用[本次清单](../legacy/README.md#153-从契约生成近似保证)以及新的报告路径。对 `scan`、`select`、`sizes` 和 `quota`，检查输出中的 `stack_family`。本次运行结束后可直接检查当前报告。

```powershell
$proof = (Get-Content -LiteralPath $report -Raw -Encoding utf8 | ConvertFrom-Json).proof
$proof.stack_family
$proof.axioms.host_stackFamily
$proof.axioms.host_stackGuarantee
python -B -m unittest tests.test_stack_refinement
```

`inputs` 应为 `all_valid`，`actions` 为 `all`，`termination` 为 `closed`，`equivalence` 为 `answers_and_event_lengths`。这些字段只针对 Lean 中的定型程序。`runtime_refinement` 仍为 `open`。标量程序不提供 `stack_family`。各项的具体量词见[全输入对应](../language/proofs.md#57-定型栈程序的全输入对应)。

复核回退时，复制 [`select.orp`](../../examples/program/obligations/select.orp)，仅把选择语句替换为以下三行。运行和重放都增加 `--candidate` 指向副本，报告另存。

```text
    choose take in range(2) where take == 1 and 0 < gain[i] prefer take
    else
      update take = 0
```

收益为 $[4,0,-2]$ 时，第二和第三项没有可选动作，各执行一次回退。原程序的两条路径均用 14 步，副本的唯一一条路径用 16 步。两个程序均需独立证明最优性。

#### 2.65.7 核对程序族的增量证明

选择 [`sizes` 的三类修改](../../examples/program/obligations/sizes-revisions.json)或 [`execution` 的调用与循环替换](../../examples/program/obligations/execution-revisions.json)。首次运行使用空闲报告路径并另存输出摘要。两遍均使用[同版清单](../legacy/README.md#153-从契约生成近似保证)。

```powershell
$name = "sizes"
$base = "examples/program/obligations/$name"
$report = ".tools/$name-revisions-$([guid]::NewGuid()).json"
$opts = @("$base.json", "--candidate", "$base-revisions.json", "--baseline", $env:ORPROOF_BASELINE, "--report", $report)
$result = python -B -X utf8 -m frontends.family_revisions run @opts | ConvertFrom-Json
if ($LASTEXITCODE -ne 0) { throw "Revision check failed" }
$result.digest
$result.changes
python -B -X utf8 -m frontends.family_revisions replay @opts --expect $result.digest
python -B -m unittest tests.test_family_revisions
```

修订清单按顺序提供 1 至 8 次正文替换。每个 `parent` 是直接父程序按 LF 换行计算的 SHA-256，`program` 给出仓库内相对路径和同口径摘要。报告另存原始字节摘要。检查 [`changes` 中的复用范围](../language/proofs.md#58-程序族的增量证明)。第一行是根版本。对于 `sizes`，第二行应只复用全动作证明，后两行没有模块复用。对于 `execution`，逐版核对递归和嵌套循环的步数上界。两组均应得到 `identical_single_file`。

#### 2.65.8 对照两种精确算法

[搜索任务](../../examples/tasks/pack-boxes.json)和[表格任务](../../examples/tasks/pack-table.json)应使用相同的问题、实例、契约和分析原文。两个任务分别编译并保留各自的义务图。按[本版清单](../legacy/README.md#170-跨问题结构迁移与引理复用)设置 `ORPROOF_BASELINE`。首次运行使用空闲报告路径，另存输出摘要。

```powershell
$report = ".tools/exact-$([guid]::NewGuid()).json"
$opts = @("examples/tasks/pack-boxes.json", "--candidate", "examples/tasks/pack-table.json", "--baseline", $env:ORPROOF_BASELINE, "--report", $report)
$result = python -B -X utf8 -m frontends.exact_comparison run @opts | ConvertFrom-Json
if ($LASTEXITCODE -ne 0) { throw "Comparison failed" }
$result
python -B -X utf8 -m frontends.exact_comparison replay @opts --expect $result.digest
python -B -m unittest tests.test_exact_comparison
```

[示例结果](../examples/knapsack.md#13-两种精确算法怎样核对同一个最优值)的 `optimum` 为 15，`steps` 依次为 360、370，`transitions` 为 49。检查 `proof.axioms` 中的 `host_searchRaw`、`host_sourcePair`、`host_decisionMeaning`、`host_dataLink` 和 `host_sourceResult`。分别核对完整指令、两份程序的全输入定理、原问题语义、实例数据和两份运行见证。单份表格轨迹最多 512 个事件，队列轨迹最多 4096 步、1024 次区域操作。超过入口预算会拒绝本次报告。

在完整报告中检查 `proof.search_execution` 和 `proof.search_family`。前者为 `sourceRun`，核对本次从搜索源文算出的轨迹和终态。后者为 `searchFamily`，核对所有合法初始区域的排空和步数界。示例的 `search.queue.limit` 是证明时钟 1949，扣除 360 步后 `clock_remaining` 为 1589。程序没有步数上限，`left` 为 0。另用 `python -B -m unittest tests.test_queue_exec tests.test_queue_work` 检查限额程序的 `generatedTrace` 及两个模式下的时钟边界。

检查 `$result.replacement`。示例的 `obligations` 应有 49 项退出、63 项新增、0 项保留。两边的 `rechecked` 为 21、26，`reused` 均为 0。要核对失败批次及恢复依据，用下列命令打开同一份报告。

```powershell
$change = (Get-Content $report -Raw -Encoding utf8 | ConvertFrom-Json).replacement
$change.before.verification.modules | Select-Object module,status
$change.after.verification.modules | Select-Object module,status
$change.joint.recovery.roots.searchRecovery
$change.joint.recovery.roots.tableRecovery
```

重放时关闭局部缓存。删掉失败批次后，即使重新计算报告摘要，也无法通过完整重建。参见[核验成本解释](../examples/knapsack.md#13-两种精确算法怎样核对同一个最优值)。

#### 2.65.9 核对表格程序的执行成本

运行上节命令后，检查 `$result.table_work`。报告 `orproof.exact-comparison.v5` 中对应字段是 `table.work`。旧版报告仍绑定上版清单，重建时使用新路径。

```powershell
$result.table_work
$result.table_work.phases
(Get-Content -Raw -Encoding utf8 $report | ConvertFrom-Json).proof.axioms.PSObject.Properties.Name
```

`host_tableFamilyWork` 核对所有输入上的成功执行、最优性和[分项步数](../language/proofs.md#166-表格程序的执行成本)，`host_tableWorst` 核对每个规模都有达到上界的输入。`host_tableRunWork` 将同一定理用于这次实际执行，`host_tableTotals` 复算轨迹的阶段和分支计数。示例实际 370 步，最坏 395 步。512 个事件的限制只适用于提交的单份表格轨迹。

#### 2.65.10 核对同版验收索引

从[本版清单](../legacy/README.md#170-跨问题结构迁移与引理复用)独立保存源码摘要到 `ORPROOF_BASELINE`。在仓库根目录使用配置好的 Python、Lean 和 Mathlib 环境。输出目录须尚不存在，放在 `.tools` 下或仓库外。并行数可用 `--workers` 指定，默认 4。

```sh
out=$(mktemp -d .tools/m2.XXXXXX)
python -B -m checks.m2_ledger plan --baseline "${ORPROOF_BASELINE:?}" > "$out/plan.json"
python -B -m checks.m2_ledger run --baseline "$ORPROOF_BASELINE" --directory "$out/evidence"
```

单独保存首次命令行输出的总摘要 `digest`，设为 `ORPROOF_EXPECT`。在另一个进程重放时沿用原目录路径。报告包含公开样例和测试标识，不要放入未获授权的输入。

```sh
python -B -m checks.m2_ledger replay --baseline "${ORPROOF_BASELINE:?}" --directory "$out/evidence" --expect "${ORPROOF_EXPECT:?}"
```

1. **范围。** `plan` 只列计划。按 `plan.layers` 查九层行为、主责需求、安全关联、工作包与场景。按 `plan.requirements` 查原计划、M2 工作包交集及已知限制。未直接关联本期工作包的条目仍保留。安全表的 `due` 表示已到首验期，尚未到期的项目仍要复核是否提前启用。S17 为 `paused`。本命令不运行安全专项。
2. **执行。** `run` 为 21 个工作包和 20 组场景去重后运行 99 项测试，另行创建 18 份报告。按 `index.json` 的 `runs` 核对每个测试的结果。按 `plan.cases` 看正反例、预期、信任边界与入口，按 `reports` 查对应文件、摘要和实际结论。双机和覆盖的证据在测试模块内核验。滚动程序的两组修订分别要求同值与反例。
3. **重放。** `replay` 核对总摘要、当前输入和子报告，重跑测试，调用各自的核验入口重建证据并比对整个索引。旧清单、文档、登记或文件内容变化后另开输出目录。失败记录保留，不能凭重算摘要获得签收。
4. **判读。** `failed_modules`、`failed_reports` 和 `gaps` 定位失败或缺失。跳过测试、无回执、数学结论与预期不符均不能得到 `observed`。即使全部符合，`acceptance` 仍为 `open`，九格分数留空。完整回归、独立复核、适用范围审查和 M1 签收另列。

#### 2.65.11 逐版重建程序族证明图

先核对[源码清单](../legacy/README.md#160-核对证明模式与审计调用)并设置 `ORPROOF_BASELINE`。下列命令运行已复核的[本地证明包](../../library/p7/RollingFamily.json)。证明包含可执行 Lean 代码，摘要由复核者在任务和报告之外保管。不能直接使用待验材料自报的摘要。

```sh
profile=RollingFamily.json
pin=8cd12d63c77913af690aab2092f3db500166f59b7523b3e92b3afa4e8d502383
dir=$(mktemp -d .tools/family.XXXXXX)
task=examples/p7/rolling/five-task.json
edits=examples/p7/rolling/five-forward.json
python -B -m frontends.family_evidence run "$task" --changes "$edits" --baseline "${ORPROOF_BASELINE:?}" --profile "$profile" --profile-pin "$pin" --report "$dir/report.json"
```

另存本次输出的 `digest`，设为 `ORPROOF_EXPECT`。核对已有报告须用原先独立保存的摘要。

```sh
python -B -m frontends.family_evidence replay "$task" --changes "$edits" --baseline "${ORPROOF_BASELINE:?}" --profile "$profile" --profile-pin "$pin" --report "$dir/report.json" --expect "${ORPROOF_EXPECT:?}"
```

预期 `typed_family` 依次为 `proved` 和 `open`，末版 `instance` 为 `proved`。命令成功表示已记录或已重建，也可包含未证项。按[证明范围](../language/proofs.md#226-怎样把整族定理接到任务义务)查看 `revisions`。每版按义务编号查 `goals`。首版的 `dependencies` 列出内核依赖，末版的 `failed_declarations` 包含列号调用处的 `caller`。默认模式下，两版均保留局部回溯保持义务。要检查这条义务，使用[标记不变量](#26518-检查跨循环的标记读取)。只检查首版时，两条命令均省去 `--changes` 及其参数，使用新的报告路径和摘要。

#### 2.65.12 在提交证明前生成目标

按[清单 160](../legacy/README.md#160-核对证明模式与审计调用)设置 `ORPROOF_BASELINE`。该入口不执行程序、不读取候选证明包。它编译任务和修订，用 Lean 独立核对原问题与定型目标。报告内嵌实例和定型程序，只向获准查看这些输入的人员提供。

```sh
dir=$(mktemp -d .tools/goals.XXXXXX)
task=examples/p7/rolling/five-task.json
edits=examples/p7/rolling/five-forward.json
python -B -m frontends.family_evidence goal "$task" --baseline "${ORPROOF_BASELINE:?}" --report "$dir/base.json"
python -B -m frontends.family_evidence goal "$task" --changes "$edits" --baseline "$ORPROOF_BASELINE" --report "$dir/revised.json"
python -B - "$dir" <<'PYTHON'
import json, pathlib, sys
d = pathlib.Path(sys.argv[1])
a, b = [json.loads((d / name).read_bytes()) for name in ("base.json", "revised.json")]
assert a["family"] == b["family"] == "open"
assert a["optimality"]["statement"] == b["optimality"]["statement"]
assert a["optimality"]["obligation"] != b["optimality"]["obligation"]
print(a["optimality"]["parameters"], a["optimality"]["decisions"])
print(a["optimality"]["statement"])
(d / "Goal.lean").write_text(a["source"], encoding="utf8")
PYTHON
(cd formal && lake env lean "../$dir/Goal.lean")
```

`aligned` 只证明两种生成路径给出的目标一致。接着按[逐版核验](#26511-逐版重建程序族证明图)运行并重放。两次 `goal` 的 `obligation` 应依次等于命令输出的 `obligations`。报告中的 `revisions[i].optimality` 还须与相应预览完全相同。出现 `E_BINDING` 时先按路径检查方向、可行域、原契约和返回顺序，再检查证明。适用子集见[证明规范](../language/proofs.md#227-从原始契约生成全输入最优性命题)。

#### 2.65.13 核验近似保证

按[清单 160](../legacy/README.md#160-核对证明模式与审计调用)设置基线，先核对[证明包](../../library/p7/SecondaryFamily.json)和获准执行的 Lean 文件。以下[算法](../../examples/p7/secondary/secondary.orp)与原双产品算法复用问题、单位和分析。预览只读取任务，运行和重放才加载证明包。

```sh
dir=$(mktemp -d .tools/ratio.XXXXXX)
task=examples/p7/secondary/task.json
pin=6e9dc49199b38ea4f24ffec750586b484b29fe033dd4b16c4e1ce4139471260d
python -B -m frontends.family_evidence goal "$task" --baseline "${ORPROOF_BASELINE:?}" --report "$dir/goal.json"
python -B -m frontends.family_evidence run "$task" --baseline "$ORPROOF_BASELINE" --profile SecondaryFamily.json --profile-pin "$pin" --report "$dir/report.json"
```

独立保存第二条 Python 命令输出的 `digest`，设为 `ORPROOF_EXPECT`。检查[近似条件](../language/proofs.md#228-从原始契约生成全输入近似命题)与报告。

```sh
python -B -m frontends.family_evidence replay "$task" --baseline "$ORPROOF_BASELINE" --profile SecondaryFamily.json --profile-pin "$pin" --report "$dir/report.json" --expect "${ORPROOF_EXPECT:?}"
python -B - "$dir" <<'PYTHON'
import json, pathlib, sys
d = pathlib.Path(sys.argv[1])
goal, report = [json.loads((d / f).read_bytes()) for f in ("goal.json", "report.json")]
graph, = report["revisions"]
assert goal["approximation"] == graph["approximation"]
assert graph["status"] == "proved" and "optimality" not in graph
assert graph["approximation"]["reference"] == "upper"
assert report["task"]["proof"]["point"] == {"x": 0, "y": 1}
print(graph["theorem"], graph["approximation"]["amount"], report["acceptance"])
PYTHON
```

#### 2.65.14 核对含选择的程序族

按[清单 160](../legacy/README.md#160-核对证明模式与审计调用)设置 `ORPROOF_BASELINE`，核对[任务](../../examples/p7/schedule/task.json)和[证明包](../../library/p7/ScheduleFamily.json)内获准执行的 Lean 文件。先生成目标，再提交证明。

```sh
dir=$(mktemp -d .tools/branch.XXXXXX)
task=examples/p7/schedule/task.json
pin=3eda4699046064998d4f10150c6bba984f27cfc591cc067a3033e2b73cda97d5
python -B -m frontends.family_evidence goal "$task" --baseline "${ORPROOF_BASELINE:?}" --report "$dir/goal.json"
python -B -m frontends.family_evidence run "$task" --baseline "$ORPROOF_BASELINE" --profile ScheduleFamily.json --profile-pin "$pin" --report "$dir/report.json"
```

独立保存 `run` 输出的 `digest`，设为 `ORPROOF_EXPECT`。在新进程重放并核对两项证据的范围。

```sh
python -B -m frontends.family_evidence replay "$task" --baseline "$ORPROOF_BASELINE" --profile ScheduleFamily.json --profile-pin "$pin" --report "$dir/report.json" --expect "${ORPROOF_EXPECT:?}"
python -B - "$dir" <<'PYTHON'
import json, pathlib, sys
d = pathlib.Path(sys.argv[1])
goal, report = [json.loads((d / f).read_bytes()) for f in ("goal.json", "report.json")]
g, = report["revisions"]
assert goal["approximation"] == g["approximation"]
assert g["status"] == "proved" and g["family_paths"] == "all"
assert g["execution_scope"] == "preferred_path" and g["runtime_refinement"] == "open"
assert "ORProof.Allocation.capacity" in g["dependencies"][g["theorem"]]
print(g["program"], g["theorem"], report["acceptance"])
PYTHON
```

[全路径目标](../language/proofs.md#2212-怎样从原契约核对全路径保证)从原任务生成。运行时只记录样例的首选路径。程序族证明须覆盖所有允许的动作。若 `failed_declarations` 非空，先核对变动指令和失败声明。旧证明失败仍需另找反例或构造新证明。

#### 2.65.15 核对覆盖程序的评分和动作删除

按[清单 160](../legacy/README.md#160-核对证明模式与审计调用)设置 `ORPROOF_BASELINE`。核对[覆盖任务](../../examples/p7/cover/task.json)、[评分修订](../../examples/p7/cover/reprice.json)、[删除修订](../../examples/p7/cover/remove.json)及[获准执行的证明包](../../library/p7/CoverFamily.json)。两组修订从同一个初版开始，不能依次拼接。

```sh
dir=$(mktemp -d .tools/cover.XXXXXX)
t=examples/p7/cover
pin=6528e26fad4ea47c992fa799300146b6e04d6d5e70af68fbdf505bdb8f4d7128
for rev in reprice remove; do
  python -B -m frontends.family_evidence goal "$t/task.json" --baseline "${ORPROOF_BASELINE:?}" --changes "$t/$rev.json" --report "$dir/$rev-goal.json"
  python -B -m frontends.family_evidence run "$t/task.json" --baseline "$ORPROOF_BASELINE" --changes "$t/$rev.json" --profile CoverFamily.json --profile-pin "$pin" --report "$dir/$rev.json"
done
```

独立保存两次 `run` 输出的 `digest`，分别设为 `REPRICE_EXPECT`、`REMOVE_EXPECT`。重放会重建任务和每次修改的证明。

```sh
for rev in reprice remove; do
  case "$rev" in
    reprice) expected=${REPRICE_EXPECT:?} ;;
    remove) expected=${REMOVE_EXPECT:?} ;;
  esac
  python -B -m frontends.family_evidence replay "$t/task.json" --baseline "$ORPROOF_BASELINE" --changes "$t/$rev.json" --profile CoverFamily.json --profile-pin "$pin" --report "$dir/$rev.json" --expect "$expected"
done
python -B -m unittest -v tests.test_p7_cover_stack
```

按[对照表](../examples/vertex-cover.md#3-评分改变了什么)检查 `typed_family` 和 `failed_declarations`。四个评分版本均为 `proved`。删除动作后的样例仍通过，族证明为 `open`。另用[阻塞见证](../../library/p7/StackBlocked.lean)复核另一输入的失败，检查空集回退和逐次评分费用。重放成功只说明原记录可以复现。

#### 2.65.16 对照公共引理和逐版定理

先按[清单 160](../legacy/README.md#160-核对证明模式与审计调用)设置 `ORPROOF_BASELINE`，逐一核对[选址](../../library/p7/CenterAuto.json)、[背包](../../library/p7/RollingFamily.json)和[覆盖](../../library/p7/CoverFamily.json)证明包及其引用的 Lean 文件。以下命令只用于可信的本地环境。公共文件数由操作者选定，不能让待验任务指定要执行的证明代码。

```sh
out=$(mktemp -d .tools/family-reuse.XXXXXX)
review_family_change() {
  python -B -m frontends.family_evidence "$1" "$2" --changes "$3" \
    --profile "$4" --profile-pin "$5" --shared "$6" \
    --baseline "${ORPROOF_BASELINE:?}" --report "$out/$7.json" "${@:8}"
}
site=examples/p7/location
bag=examples/p7/rolling
graph=examples/p7/cover
site_pin=3c09837aa8a66ef8dffc2ddfa688622e1eb0aca8f1bc1048ba831fa0b4d45074
bag_pin=8cd12d63c77913af690aab2092f3db500166f59b7523b3e92b3afa4e8d502383
graph_pin=6528e26fad4ea47c992fa799300146b6e04d6d5e70af68fbdf505bdb8f4d7128
review_family_change run "$site/seek-task.json" "$site/seek-changes.json" CenterAuto.json "$site_pin" 1 seek
review_family_change run "$bag/five-task.json" "$bag/five-forward.json" RollingFamily.json "$bag_pin" 3 rolling
for rev in reprice remove; do
  review_family_change run "$graph/task.json" "$graph/$rev.json" CoverFamily.json "$graph_pin" 11 "$rev"
done
```

用 Bash 或 Zsh 执行。独立保存四次输出的 `digest`。重放时保留报告路径、文件数和摘要。以下以选址为例，`SEEK_EXPECT` 取首次输出。其他三份同样把 `run` 改成 `replay` 并追加各自的 `--expect`。

```sh
review_family_change replay "$site/seek-task.json" "$site/seek-changes.json" CenterAuto.json "$site_pin" 1 seek --expect "${SEEK_EXPECT:?}"
python -B -m unittest tests.test_family_reuse tests.test_p7_family_reuse
```

查看 `cold` 是否为 `identical_single_file`，按[报告字段](../language/proofs.md#2214-修改程序后哪些证明可以复用)核对每版的执行和证明。预期[选址替换](../examples/facility-location.md#53-只换程序能否从扫描改成二分查找)前两版成立，漏步版失败。背包改成正向覆盖后失去全输入定理。[四版评分](../examples/vertex-cover.md#5-哪些引理真正参与了新证明)均成立，删动作版失败。试图共享引用当前程序的文件时，公共模块无法独立编译。缩小前缀要重新生成报告，省略 `--shared` 可单独核对完整单文件。

在 `run` 和 `replay` 之后可按下例核对[局部目标](../examples/vertex-cover.md#6-为什么必须单独检查动作存在性)。检查每条局部引理是否计入复用或重验，另按修订列出失败的具体位置。没有局部目标的版本仍要核对程序族结论。

```sh
python -B - "$out" <<'PYTHON'
import json
from pathlib import Path
import sys

for name in ("seek", "rolling", "reprice", "remove"):
    report = json.loads((Path(sys.argv[1]) / (name+".json")).read_bytes())
    assert report["schema"] == "orproof.family-evidence.v4"
    assert report["cold"] == "identical_single_file"
    previous = set()
    for g, row in zip(report["revisions"], report["reuse"], strict=True):
        assert g["revision"] == row["revision"]
        local = row.get("local", {})
        reused, checked = local.get("reused", []), local.get("rechecked", [])
        leaves = [v for goal in g["goals"].values() for v in goal["local"]]
        assert sorted(reused + checked) == sorted(v["site"] for v in leaves)
        for leaf in leaves:
            if leaf["site"] in reused:
                assert leaf["status"] == "proved" and leaf["key"] in previous
        previous.update(v["key"] for v in leaves if v["status"] == "proved")
        failed = [v["site"] for v in leaves if v["status"] != "proved"]
        print(name, g["revision"][:10], g["status"], len(reused), len(checked), failed)
PYTHON
```

#### 2.65.17 核对首选动作和后继费用

准备[清单 160](../legacy/README.md#160-核对证明模式与审计调用)及 Lean 工具链。核对[选择引理](../../library/p7/StackPreference.lean)和[复核程序](../../tests/test_p7_preference.py)后运行以下命令。

```sh
python -B -m checks.freeze --expect "${ORPROOF_BASELINE:?}"
python -B -m unittest -v tests.test_p7_preference
```

测试把下面的程序编译到定型栈，核对动作、费用和回退。

```text
program v1

algorithm Select() implements host
  state i = 0
  choose i in range(capacity + 1) where i < capacity and 0 < i prefer 0 - 5
  else
    return x = 0
  return x = i
```

容量大于 1 时，固定模式选 1。容量为 4 时，全动作模式按顺序写入 1、2、3，每个后继相对父状态增加 15 次读取和 11 次比较。容量为 1 时两种模式都回退，增加 6 次读取和 3 次比较。上述计数仅覆盖选择指令。宿主测试另比较整个程序的计数，含返回时的读取，并把评分换成 `0 - i` 检查首选是否随之改变。

另一个用例从向量取评分，检查[负分并列与短路](../language/proofs.md#2216-从评分到实际选择)。把首选改成同分的后一个下标，或计入已跳过的读取与比较，Lean 都会拒绝。测试预期这些拒绝发生。

要对照整棵执行树，可在上述测试通过后运行下列命令。对每种评分各检查容量 0 至 12 的所有路径。容量为 4 时，另将首选改为其他合法动作，并在第二份副本中少报非首选路径的一次读取。两种改动应分别被拒绝。

```sh
python -B - <<'PYTHON'
from copy import deepcopy
from tests.test_p7_preference import SOURCE
from tests.test_stack_paths import StackPaths, args, recursive

StackPaths.setUpClass()
check = StackPaths()
paths = 0
for price in ("0 - 5", "0 - i"):
    for n in range(13):
        enc, raw, runs, selected = recursive(SOURCE.replace("0 - 5", price), n)
        tree = enc.bundle(runs, runs.index(selected))
        inputs = args(enc, raw, '{"actions":"all"}', True, tree)
        check.check_tree(inputs)
        paths += len(runs)
        if n == 4:
            changed = deepcopy(inputs)
            changed[5]["selected"] = (tree["selected"] + 1) % len(runs)
            check.reject(changed)
            changed = deepcopy(inputs)
            changed[5]["paths"][1]["account"]["total"]["reads"] -= 1
            check.reject(changed)
assert paths == 136
PYTHON
```

#### 2.65.18 检查跨循环的标记读取

先按[清单 160](../legacy/README.md#160-核对证明模式与审计调用)设置 `ORPROOF_BASELINE`，核对[滚动程序证明包](../../library/p7/RollingFamily.json)和引用的 Lean 源码。以下命令在可信的本地环境运行。

```sh
out=$(mktemp -d .tools/marked.XXXXXX)
bag=examples/p7/rolling
pin=8cd12d63c77913af690aab2092f3db500166f59b7523b3e92b3afa4e8d502383
check_marked_revision() {
  operation=$1
  sample=$2
  shift 2
  python -B -m frontends.family_evidence "$operation" "$bag/$sample-task.json" \
    --changes "$bag/$sample-forward.json" --profile RollingFamily.json --profile-pin "$pin" \
    --baseline "${ORPROOF_BASELINE:?}" --shared 3 --array-facts --report "$out/$sample.json" "$@"
}
check_marked_revision run five
check_marked_revision run pair
python -B -m frontends.task run examples/p7/connection/task.json \
  --prove --array-facts --report "$out/connection.json"
```

分别保存三次输出的 `digest` 为 `FIVE_EXPECT`、`PAIR_EXPECT` 和 `CONNECTION_EXPECT`。在同一终端调用下列命令。重放时必须保留原来的证明选项。登记场景 `family_graph` 使用单文件模式，另以新路径执行且不传 `--shared 3`。

```sh
check_marked_revision replay five --expect "${FIVE_EXPECT:?}"
check_marked_revision replay pair --expect "${PAIR_EXPECT:?}"
python -B -m frontends.task replay examples/p7/connection/task.json \
  --array-facts --report "$out/connection.json" --expect "${CONNECTION_EXPECT:?}"
python -B -m unittest tests.test_array_facts tests.test_p7_connection
```

- **局部条件。** 两组滚动修订的 `local_proved` 均为 `[27,27]`，`local_pending` 均为 `[0,0]`。在 `reuse[1].local` 核对实际复用和重验位置。省略 `--array-facts` 时对照[原始证明图](#26511-逐版重建程序族证明图)。
- **最优性。** 两组的 `typed_family` 都从 `proved` 变成 `open`。五件时末版仍有实例证明，两件时实例反驳旧保证。核验命令成功只表示报告已生成或已重建。
- **跨任务复用。** [班次衔接](../examples/scheduling.md#6-能接上的班次是否都被考虑了)的 `proof.local.array_facts.candidates` 给出守卫、写入位置和条件。局部推导失败时查 `failed` 和 `local_work` 中的 `discarded`。没有匹配候选时不会启动加强证明批次。

#### 2.65.19 核对班次衔接的程序族

按[清单 160](../legacy/README.md#160-核对证明模式与审计调用)设置 `ORPROOF_BASELINE`。在可信的本地环境中先从[任务](../../examples/p7/connection/family-task.json)生成目标，核对[证明包](../../library/p7/ConnectionFamily.json)及引用文件，再运行证明。

```sh
out=$(mktemp -d .tools/connection.XXXXXX)
task_file=examples/p7/connection/family-task.json
pin=1f60f84ab3599388c351305e30ebb04bcc6bfde3c8532b7e6ea1bc5dd233fcd5
python -B -m frontends.family_evidence goal "$task_file" \
  --baseline "${ORPROOF_BASELINE:?}" --report "$out/goal.json"
check_connection_family() {
  operation=$1
  shift
  python -B -m frontends.family_evidence "$operation" "$task_file" \
    --profile ConnectionFamily.json --profile-pin "$pin" --shared 6 --array-facts \
    --baseline "${ORPROOF_BASELINE:?}" --report "$out/family.json" "$@"
}
check_connection_family run
```

把第二次输出的 `digest` 单独保存为 `FAMILY_EXPECT`。在同一终端重放。若更换工作区，应先将 `out` 指向原始报告目录。

```sh
check_connection_family replay --expect "${FAMILY_EXPECT:?}"
python -B -m unittest tests.test_p7_connection tests.test_p7_connection_family
```

- **先看目标。** `goal` 返回的 `obligation` 要与 `run` 的首条 `obligations` 一致。生成目标时 `family` 仍为 `open`。
- **再看证明。** `typed_family` 为 `["proved"]`，`cold` 为 `identical_single_file`。在 `revisions[0].goals` 检查终止、出口覆盖、可行性、质量和步数界。预算节点的 `family.aspect` 为 `event_count_bounds`，`family.theorem` 为 `ORProof.Connection.contract`。节点原始状态与程序族证据分列。样例上的 29 条局部义务和实例最优性分别核对。`runtime_refinement` 和 `acceptance` 仍为 `open`。
- **核对规模。** 测试另换程序名和输入，3 个前段与 6 个后段共有 512 份二元赋值，超过实例证明入口的 256 份限额。此项直接审计程序族定理、翻译与执行报告。[两次扫描](../language/proofs.md#2218-两次扫描怎样证明最优性)的归纳不使用该枚举限额。

#### 2.65.20 重放所有选择路径的费用

先按[清单 160](../legacy/README.md#160-核对证明模式与审计调用)设置 `ORPROOF_BASELINE`。在可信的本地环境中核对[完整费用证明包](../../library/p7/CoverBudget.json)、[成本目标](../../library/p7/CoverBudgetGoal.lean)及引用源码。以下三组修订都从原任务开始。

```sh
out=$(mktemp -d .tools/cover-cost.XXXXXX)
cover=examples/p7/cover
pin=8ad347a88b7fff7138485ed7acc8455770c7085e1a3a64c7c62d8cfee7079465
check_cover_cost() {
  operation=$1
  revision=$2
  shift 2
  python -B -m frontends.family_evidence "$operation" "$cover/task.json" \
    --changes "$cover/$revision.json" --profile CoverBudget.json --profile-pin "$pin" \
    --shared 16 --baseline "${ORPROOF_BASELINE:?}" --report "$out/$revision.json" "$@"
}
check_cover_cost run reprice
check_cover_cost run degree
check_cover_cost run remove
```

分别保存三次输出的 `digest`。在同一终端重建所有声明和依赖。

```sh
check_cover_cost replay reprice --expect "${REPRICE_COST_EXPECT:?}"
check_cover_cost replay degree --expect "${DEGREE_COST_EXPECT:?}"
check_cover_cost replay remove --expect "${REMOVE_COST_EXPECT:?}"
python -B -m unittest tests.test_p7_cover_budget tests.test_p7_cover_stack tests.test_p7_preference
```

- **执行与保证。** `execution_counts` 只描述默认执行。程序族的 `family_paths` 为 `all`。在 `revisions[].goals` 中核对预算节点的 `family.theorem` 为 `ORProof.CoverStack.contract`，质量节点另接 `sourceRatio`。两者只在审计通过后关联。见[完整计数](../examples/vertex-cover.md#31-每条路径究竟花了多少)。
- **评分修订。** `reprice` 四版和 `degree` 两版的 `typed_family` 均为 `proved`，`cold` 为 `identical_single_file`。每次修订复用 110 条声明并重验 7 条。查看 `reuse[].theorems` 区分已编译的声明和各定理实际依赖的部分。
- **删除动作。** `remove` 末版仍能通过给定实例。程序族为 `open`，失效的是 `layout`、`sourceRatio` 和 `contract`。核对[阻塞原因](../examples/vertex-cover.md#4-删除动作为什么还要证明能继续)。不得将未关联的预算节点当作通过。

#### 2.65.21 用同一契约核对不同扫描程序

按[清单 170](../legacy/README.md#170-跨问题结构迁移与引理复用)设置 `ORPROOF_BASELINE`，在已配置 Lean 的仓库根目录执行。先独立核对两份证明包 [Regret](../../library/p7/Regret.json) 和 [RegretTwo](../../library/p7/RegretTwo.json) 中的来源及摘要。五个公共文件包含[循环规则](../../library/p7/StackStream.lean)和[问题引理](../../library/p7/RegretMath.lean)。每份新程序仍需重证定理。

```sh
out=$(mktemp -d .tools/stream.XXXXXX)
stream_family_check() {
  local op="$1" program="$2" profile="$3" pin="$4"
  shift 4
  python -B -m frontends.family_evidence "$op" "examples/p7/regret/$program-task.json" \
    --baseline "${ORPROOF_BASELINE:?}" --profile "$profile" --profile-pin "$pin" \
    --shared 5 --report "$out/$program.json" "$@"
}
one=6ef93a5b3f7d5e10536896acfe1c4ce8631f00616a35af50d6ae1fa18be4bea7
two=78069f41b14d6b018d761ac71136550bbf672487dfbb0df184fde2f3ac3199ea
for program in fused records separate skip; do
  python -B -m frontends.family_evidence goal "examples/p7/regret/$program-task.json" \
    --baseline "${ORPROOF_BASELINE:?}" --report "$out/goal-$program.json" || break
done
stream_family_check run fused Regret.json "$one"
stream_family_check run records Regret.json "$one"
stream_family_check run separate RegretTwo.json "$two"
stream_family_check run skip Regret.json "$one"
```

每份 `goal` 的 `obligation` 应当等于对应 `run` 的唯一一项 `obligations`。分别保管四份 `run` 的 `digest`，按程序名设置下列环境变量。在同一终端重放。

```sh
stream_family_check replay fused Regret.json "$one" --expect "${FUSED_EXPECT:?}"
stream_family_check replay records Regret.json "$one" --expect "${RECORDS_EXPECT:?}"
stream_family_check replay separate RegretTwo.json "$two" --expect "${SEPARATE_EXPECT:?}"
stream_family_check replay skip Regret.json "$one" --expect "${SKIP_EXPECT:?}"
python -B -m unittest -v tests.test_p7_stack_stream
```

前三份 `typed_family` 应为 `["proved"]`。第四份只通过原实例，`typed_family` 为 `["open"]`，失败声明为 `ORProof.Auto.sourceOptimal`。每份均应有 `cold = identical_single_file`。用 `revisions[0].dependencies` 查看哪份定理需要两条分支的保持证明。四次运行分属不同任务，不能把相同的公共源文件计为跨任务缓存命中。[原理与反例](../language/proofs.md#2221-只写前缀不变量怎样核对循环)说明如何迁移到新程序。

#### 2.65.22 从程序断言重建循环证明

按[清单 170](../legacy/README.md#170-跨问题结构迁移与引理复用)设置 `ORPROOF_BASELINE`。审查[容量配置](../../library/p7/ScalarWhile.json)和[时点配置](../../library/p7/CenterWhile.json)的原文绑定、方向、单位与摘要。两份配置使用相同的[证明入口](../../library/p7/ScalarWhile.lean)。在已配置 Lean 的仓库根目录执行。

```sh
out=$(mktemp -d .tools/while.XXXXXX)
capacity_pin=bf0fcaf3196a0754e17b4ac9f41d1a02d77509786399ce1d1dc466b39711fd93
center_pin=3866b112758b1911f95e351e45e7dc3d332ffe6f8976e2da9b06ef438bdd6664
scalar_review() {
  local op="$1" name="$2" folder=spare profile=ScalarWhile.json pin="$capacity_pin"
  shift 2
  if [ "$name" = center ]; then
    folder=center
    profile=CenterWhile.json
    pin="$center_pin"
  fi
  local src="examples/p7/$folder/$name-task.json"
  if [ "$op" = goal ]; then
    python -B -m frontends.family_evidence goal "$src" --baseline "${ORPROOF_BASELINE:?}" \
      --report "$out/$name.goal"
    return
  fi
  python -B -m frontends.family_evidence "$op" "$src" --baseline "${ORPROOF_BASELINE:?}" \
    --profile "$profile" --profile-pin "$pin" --shared 5 --report "$out/$name.json" "$@"
}
for name in batch residual withhold center; do
  scalar_review goal "$name" && scalar_review run "$name" || break
done
```

对每个程序，核对 `goal` 的义务标识与 `run` 的唯一义务标识。将四个 `run` 摘要独立保管并分别设置为以下环境变量。在同一终端重放。

```sh
scalar_review replay batch --expect "${BATCH_EXPECT:?}"
scalar_review replay residual --expect "${RESIDUAL_EXPECT:?}"
scalar_review replay withhold --expect "${WITHHOLD_EXPECT:?}"
scalar_review replay center --expect "${CENTER_EXPECT:?}"
python -B -m unittest -v tests.test_p7_stack_while
```

四份报告均应有 `instance = proved` 和 `cold = identical_single_file`。仅 `withhold` 的 `typed_family` 应为 `["open"]`，失败声明为 `ORProof.Auto.sourceOptimal`。其余三份均应为 `["proved"]`。各任务独立重建共享模块。证明源文相同不代表跨任务命中缓存。见[原理与适用边界](../language/proofs.md#2222-循环次数未知时怎样直接使用程序断言)。

### 2.66 核对限额搜索

在具备固定 Lean 工具链的可信副本里运行[限额任务](../../examples/tasks/pack-pause.json)。报告路径须空闲。将首次输出的摘要独立保存，再用于重放。

```powershell
New-Item -ItemType Directory -Force -Path .tools | Out-Null
$task = "examples/tasks/pack-pause.json"
$file = ".tools/pack-pause.json"
$run = python -B -X utf8 -m frontends.task run $task --require-trace-proof --report $file | ConvertFrom-Json
if ($LASTEXITCODE -ne 0) { throw "Queue proof failed" }
$run.digest
$run.proof.queue | Select-Object limit,steps,left,frontier,remaining,exit,conclusion,bounds
$again = python -B -X utf8 -m frontends.task replay $task --report $file --expect $run.digest | ConvertFrom-Json
if ($LASTEXITCODE -ne 0 -or $again.digest -ne $run.digest) { throw "Replay failed" }
$run.proof.queue.region_work | Select-Object layout,children,focuses,scanned,max_interval,interval_cap,total,limit
python -B -X utf8 -m unittest tests.test_queue tests.test_queue_work
```

预期第 95 步暂停，剩余 5 步，待处理区域 3 个，秩为 111，原界为 $[15,27]$。本次证明的范围见[暂停界](../language/proofs.md#16-限额执行与暂停界)。`--prove` 可核对暂停结论。对已正常返回的解，若还需检查队列执行，应使用 `--require-trace-proof`。

[区域工作量](../language/proofs.md#164-核对限额队列的区域工作量)应为 $15+15\times102+14+44=1603$。布局消耗 15 个单位，根和 14 个孩子各计 102 个单位，生成孩子再计 14 个单位，12 次选区累计扫描 44 个队列条目。更换任务后使用新的报告路径，分别核对首次摘要和重放结果。

### 2.67 核对净流量与队列保持定理

[净流量问题](../../examples/net-flow.json)允许净进口量 $x$ 为负，本地采购量 $y$ 为非负整数。约束 $x+y\ge -1$，最小化 $(x+2y)/2$。[广度优先程序](../../examples/program/breadth.orp)每次选队首并切分最后一个自由坐标。

```powershell
$task = "examples/tasks/net-flow.json"
$file = ".tools/net-flow.json"
$run = python -B -X utf8 -m frontends.task run $task --require-trace-proof --report $file | ConvertFrom-Json
if ($LASTEXITCODE -ne 0) { throw "Queue proof failed" }
$run.proof.queue | Select-Object steps,frontier,unit,incumbent,bounds,preservation
$again = python -B -X utf8 -m frontends.task replay $task --report $file --expect $run.digest | ConvertFrom-Json
if ($LASTEXITCODE -ne 0 -or $again.digest -ne $run.digest) { throw "Replay failed" }
```

应得到 $x=-1$、$y=0$，净成本 $-1/2$。共执行 81 步，10 次改变队列，核验 21 个区域标注。剩余 11 个区域均不能改进当前解。见[定理范围](../language/proofs.md#161-任意成功轨迹的保持定理)。

### 2.68 核对大域区间证明

用 [20 件物品的任务](../../examples/tasks/pack-interval.json)核对[区间语义](../language/proofs.md#162-从模型推导区域标注)。完整解须指定 `--require-trace-proof` 以核对执行过程。普通枚举入口仍受原上限约束。

```powershell
$task = "examples/tasks/pack-interval.json"
$file = ".tools/pack-interval.json"
$run = python -B -X utf8 -m frontends.task run $task --require-trace-proof --report $file | ConvertFrom-Json
if ($LASTEXITCODE -ne 0) { throw "Interval proof failed" }
$run.proof.queue | Select-Object domain_size,enumeration_control,checked_points,counts,preservation,bounds
$again = python -B -X utf8 -m frontends.task replay $task --report $file --expect $run.digest | ConvertFrom-Json
if ($LASTEXITCODE -ne 0 -or $again.digest -ne $run.digest) { throw "Replay failed" }
```

应得到原始赋值数 1,048,576，`enumeration_control=false`，`checked_points=0`，`counts.visit=1`。上下界均为 209。`exactLabels` 核对所有标注，`closedByRun` 证明余下区域不能改进当前解。

### 2.69 重放同预算策略对照

两份[对照任务](../examples/knapsack.md#12-同一预算下调整暂停阈值)共用 95 步预算。分别生成并冷启动重放。

```powershell
foreach ($name in @("pack-95", "pack-95-tight")) {
    $task = "examples/tasks/$name.json"
    $file = ".tools/$name.json"
    $run = python -B -X utf8 -m frontends.task run $task --require-trace-proof --report $file | ConvertFrom-Json
    if ($LASTEXITCODE -ne 0) { throw "Policy proof failed" }
    $run.proof.queue | Select-Object steps,left,bounds,policy
    $again = python -B -X utf8 -m frontends.task replay $task --report $file --expect $run.digest | ConvertFrom-Json
    if ($LASTEXITCODE -ne 0 -or $again.digest -ne $run.digest) { throw "Replay failed" }
}
```

检查 `policy.minimum_safe_reserve` 为 9，`policy.reserve` 分别为 10 和 9。两次运行的下界分别为 12 和 15，上界均为 27。`policy.status=proved` 表示通过[策略保证](../language/proofs.md#163-从预算保证反推分支策略)，不能代替 `proof.optimality`。

## 3. 历史原型

0.1 至 0.4 的 Python 原型、测试、示例、证书和旧文档已统一归入 [legacy](../../legacy/ORProof.md)。使用 Python 3.9 或更高版本，从项目根目录执行以下命令可复核一份局部证书并运行原型测试。

```powershell
Set-Location -LiteralPath .\legacy
python -B orproof.py derive tasks/derive.json --verify results/derived-conditions.json
python -B -m unittest
```

如需运行 Z3 测试，可在 `legacy/` 中使用项目根目录的虚拟环境执行 `..\.venv\Scripts\python.exe -B -m unittest`。更多示例见[0.4 使用指南](../../legacy/docs/quickstart-v04.md)。
