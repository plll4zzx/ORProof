# 建模、算法与证明命令

> 写作日期：2026-12-25
>
> 范围：从仓库根目录运行，按相应版本核对环境和输入。返回[原索引](../commands.md)。

### 2.1 P1 符号模型

同一份[双机调度声明](../../../examples/two_machines.json)可绑定多个规模。以下 Python 代码在项目根目录运行，得到最大完工时间 6。输入和决策向量在绑定时检查长度与元素类型。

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

**展开有限集合。** [选择模型](../../../examples/finite/selection.json)以原始编号表示商品，要求至少选择一件，选中商品须有报价且不超过单件限价。[输入](../../../examples/finite/selection-data.json)给出编号 10 的零报价，编号 20 缺少报价，编号 50 的报价为 4。三者按编号升序分配决策位置。使用[有限集合语法](../../language/mathematics.md#5-有限集合与部分映射)时按以下步骤检查。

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

**按决策读取映射。** 将上例的两个路径换为[分配模型](../../../examples/finite/assignment.json)和[分配输入](../../../examples/finite/assignment-data.json)，用新文件重跑三条命令。作业 5 和 8 的需求为 3 和 2，机器 1 和 3 的产能为 3 和 4，机器 2 缺少产能记录。九个决策中仅两种分开指派可行。复核器比较 52 个展开后的读键位置。动态位置中 `key` 为 `null`，`observed` 逐项列出键和次数。目标仍须在不可行点上有定义，所以三台机器都要提供费用。

**证明整数映射实例的翻译。** 在上述任一组展开完成后，使用同一组文件和独立保存的展开回执。按本指南配置 Lean。

```powershell
$pair = @($problem, $data, $file, "--expect-expansion", $r.receipt)
$proof = Join-Path ".tools" ("translation-" + [Guid]::NewGuid() + ".json")
python -B -m checks.keyed @pair --output $proof
$expected = Read-Host "另存的证明报告 id"
python -B -m checks.keyed @pair --replay $proof --expect $expected
```

[核验入口](../../../checks/keyed.py)每次都重新展开和证明。报告的 `proof.status` 应为 `proved`，范围为 `integer_instance`。在 `proof.axioms` 中核对六条库定理、八条实例声明和八条以 `host_` 开头的宿主声明。`proof.types` 中的 `termTypes` 核对向量项的类型，宿主同时检查送入解码器的原文。`proof.domains` 应标明 `reachedDomains` 覆盖全部赋值，原映射和展开向量都须核验。`proof.visit_counts` 应为 `source_recomputed`。在 `proof.visits` 中查看[原位置与展开副本](../../language/mathematics.md#5-有限集合与部分映射)的对应。[类型核对](../../detailed-design.md#55-从源输入到定理声明)同时适用于固定决策入口。旧清单生成的映射回执须按原清单重放，即使声明数相同。原[差分比较](../../../checks/finite_semantics.py)仍只记录按键实测。两种检查均不授予输入族保证。复核失败时保留原回执，换新路径记录后续结果。

**核验有理数映射。** 用[原料选择模型](../../../examples/finite/blend.json)和[输入](../../../examples/finite/blend-data.json)重复展开步骤，使用新文件保存结果。核对每种来源在用量为 1 或 2 时是否达到产出要求，且报价存在并低于上限。两次调用均须指定 `--rational`。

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

新[背包模型](../../../examples/knapsack.json)将容量、重量和价值作为参数。旧模型把这些数值写在声明里。下面两条命令都应得到可行、最大化、价值 15。`evaluated` 只表示求值成功，是否可行单独看 `feasible`。

```powershell
python -B -m frontends examples/knapsack.json --dialect orproof.problem.v1 --data examples/items.json --point examples/pack.point.json
python -B -m frontends legacy/models/knapsack.orp --dialect legacy.v04 --point examples/pack.point.json
```

[旧格式适配器](../../../frontends/legacy_v04.py)支持整数标量、一维数组、整数区间、索引、加减乘、求和、二元最大最小和简单比较。暂未支持矩阵、取模或全异约束，相关模型仍用历史入口。两个入口都不执行输入文件中的宿主代码。

### 2.3 独立契约和定理核验

第一条命令核验背包解是否最优，第二条用 Lean 证明三段路径费用不低于直达费用，并核验三点距离表满足所需的三角不等式。保证范围、负例和退出码见[独立契约与数学结构](../../legacy/p1/contracts-and-structures.md)。

```powershell
python -B -m frontends.contract examples/knapsack.json examples/contracts/decision.json --data examples/items.json --exit examples/contracts/pack.exit.json
python -B -m frontends.structure examples/structures/distance.json examples/structures/shortcut.json --instance examples/structures/line.json
```

### 2.4 排程模型对照和知识检索

第一条命令比较整数分配、整数费用流和删除交期的松弛模型，定位仅补第二班时仍然缺失的首班产能。第二条根据额外产能下界目标检索引理，并用 Lean 核验三笔订单合计至少需要 2 件额外产能。合成场景、证书重放和知识条目状态见[多模型登记与知识检索](../../legacy/p1/formulations-and-knowledge.md)。

```powershell
python -B -m frontends.production examples/production/task.json --case late
python -B -m frontends.knowledge --task examples/production/task.json --case repair2 --group H B C --verify
```

**逐条复核交期与责任。** [入口](../../../frontends/intent_review.py)读取宿主明确指定的[原始表格](../../legacy/p5/production-case.md#11-规则数据和授权)。先用 `--inventory` 查看任务及条款身份。下列[复核记录](../../../examples/production/late-review.json)与摘要仅供合成的 `late` 场景演练。真实授权仍未接入。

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

**核对修复代价。** [采购入口](../../../frontends/capacity_repair.py)只接收合成任务中的待批报价，并检查原任务不可行。先核对报价对应的原快照、采购限额和单价，再使用独立保存的 `id`。下列命令不会发起采购。

```powershell
$offer = @("examples/production/task.json", "--proposal", "repair2")
python -B -m frontends.capacity_repair @offer --inspect
$offer += @("--plan", "已核对的报价任务 id")
$record = Join-Path ".tools" ("procurement-" + [Guid]::NewGuid() + ".json")
python -B -m frontends.capacity_repair @offer --output $record
$expected = "另存的修复回执 id"
python -B -m frontends.capacity_repair @offer --replay $record --expect $expected
```

`before` 和 `after` 分别保留原任务和报价任务的网络证据与 Lean 公理清单。回执中的 `candidate` 仅申请实际使用的产能。换用 `repair1`、`late` 或 `reprice` 时重新检查计划，使用新回执路径。各例预期值见[采购对照](../../examples/production.md#2-在授权的修复任务中比较方案)。

**逐项检查合成产能。** [记录清单](../../../examples/production/capacities.json)给出四个桶的模拟读数。第二桶采用情景 `normal` 的预测。下列入口在历史时刻复核[合成快照](../../../examples/production/task.json)，只接受没有采购提案的基础情形。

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

**按带生效期的生产速率换算。** 用[时长读数](../../../examples/production/capacity-times.json)与[速率表](../../../examples/production/capacity-rates.json)替换上例的直接读数。下列摘要对应仓库保存的 LF 原文。换行发生变化时，另取原文件并核对摘要，不要把待验文件自行计算出的摘要当成独立依据。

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

[双机实例下界](../../legacy/p5/analysis-check.md)列出比较基准与重放方法。R38 至 R45 的现行实现范围见[台账](../../development-status.md)。下列命令检查双机调度实例的全部指派，给出相对 B01 下界的必要系数 $4/3$。程序族上界和紧性由[独立的组合核验](../../legacy/p3/performance.md)给出。

```powershell
python -B -m frontends.analysis examples/two_machines.json examples/analysis/b01.json examples/analysis/offline.json --data legacy/models/three_jobs.json --class-lower
```

### 2.6 编写并重放算法

[P2 程序语言指南](../../legacy/p2/programs.md)介绍文本和 JSON 两种入口、控制流检查、合法动作枚举及反例重放。示例包括[原顺序调度](../../../examples/program/greedy.orp)、[首件移位](../../../examples/program/move_first.orp)和[递归背包](../../../examples/program/knapsack.orp)。运行结果按实例报告。

### 2.7 完整搜索与限额搜索

[有限整数盒搜索](../../legacy/p2/box-search.md)演示同一份程序如何求解背包和双机调度、主动提交限额结果，以及脱离搜索程序重放五作业的覆盖证书。

### 2.8 计算成本与动态规划

[程序计量与背包动态规划](../../legacy/p2/cost-and-dp.md)用同一契约比较三种程序，区分输入编码长度、表更新次数和实测耗时。

### 2.9 在线决策和外部能力

[在线决策指南](../../legacy/p2/online.md)演示逐次提交、相同可见前缀下的配对检查，以及外部求解和缓存的权限与计费。

### 2.10 循环族证明

[P3 通用循环规则](../../legacy/p3/loop-proofs.md)给出从实际标量程序生成 Lean 命题、核验任意容量下全动作最优性及重放目标图的方法。

### 2.11 双机调度族上界

[双机调度证明指南](../../legacy/p3/move-first.md)演示如何从首件移位程序和宿主契约生成 Lean 定理，核验任意规模、任意合法选择下的 $4/3$ 上界，并定位改写程序后失效的目标。

### 2.12 导出与实现对应

[程序定理、可执行导出与运行证据](../../legacy/p3/refinement.md)演示如何将全动作保证传递给确定性 Lean 函数，核对 Python 运行，并在替换实现后定位失效的证据。

### 2.13 定理依赖和撤销

[定理实例与依赖失效指南](../../legacy/p3/proof-instances.md)演示引理撤销后的影响路径、独立证明切换、用户声明的数学结构以及增量核验与冷启动的对照。

### 2.14 程序上界与算法类下界

[双机性能分析与紧性核验](../../legacy/p3/performance.md)演示如何从同一程序的合法执行证明分支覆盖和目标支配，再接入独立的全指派下界，核验相对指定下界的 $4/3$ 紧性。

### 2.15 搜索证书与区域推理

[区域证书指南](../../legacy/p4/region-proofs.md)演示如何在不运行搜索器的情况下重放八份旧证书，合并五作业实例的工作量下界与启发式解，并检查枚举全部最优解时的剪枝条件。

### 2.16 背包的两种精确算法

[背包核验指南](../../legacy/p4/knapsack-proof.md)演示如何让动态规划和分支搜索共用一份最优性契约，从程序的写入记录提取表格，用 Lean 核验递推、回溯与最优性，并定位物品重复计入的错误。

### 2.17 LP 对偶证书与整数节点

[线性松弛核验指南](../../legacy/p4/lp-relaxation.md)展示如何从整数节点重建有理数 LP，在 Lean 中证明对偶界与节点映射，并将界交给区域证书核验器。

### 2.18 区段反转与旅行商局优

[2-opt 核验指南](../../legacy/p4/two-opt.md)演示如何核验局部改进、检查对称距离公式的前提，并将局优结论限定在最终路线和指定邻域内。

在仓库根目录按[局部改进契约](../../language/proofs.md#19-局部改进的终止和早停)核对两种预算。每次使用新的报告路径。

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

使用[原契约](../../../examples/search/two_opt.json)及[修订计划](../../../examples/search/neighborhood-edits.json)。按[本版清单](../../legacy/README.md#172-研究引理调用审计)设置 `ORPROOF_BASELINE`。首版按字典序考虑所有合法反转。后续版本显式列出完整的保留动作表 `order` 和候选检查预算 `budget`。可以重排或永久删除动作，不能重复或重新引入已删动作。每版从相同起点重算。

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

在 `revisions[].run` 中查看每轮中心和费用 `frames`、末轮更优见证 `witness`、原邻域未查动作 `pending` 及两项局优结论。第五版末轮遗漏的唯一动作能把费用降至 34。[反例测试](../../../tests/test_neighborhood_revisions.py)独立检查该动作，修订版执行没有为它付费。第六版发现了更优邻居，尚未提交。

入口支持 1 至 8 次修改，每版预算为 0 至 100000 的整数。原邻域至多 512 个动作，每版至多提交 512 次候选检查。超出入口限制会拒绝报告。[通用定理](../../language/proofs.md#191-邻域修改与同一中心的剩余义务)适用于任意有限动作表和自然数预算。

#### 2.18.2 核对单坐标局部改进

[汉明半径一契约](../../../examples/search/hamming.json)适用于有界整数标量与向量。选择[背包修订](../../../examples/search/hamming-edits.json)或[库存调拨修订](../../../examples/p7/rebalance/plan.json)，两者使用相同的契约与命令。按[本版清单](../../legacy/README.md#172-研究引理调用审计)设置 `ORPROOF_BASELINE`。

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

**如何换问题。** 在计划的 `imports` 中登记问题、实例和可行起点的路径及摘要。使用单个实例、`actions=all`、`stop=solution`、`steps=null` 和单项 `local` 保证。决策按名称排序，向量按下标展开。`[i,v]` 表示把从零计的第 $i$ 个坐标设为整数 $v$。首版包含所有坐标的全部允许值。保留原值、不可行提议均消耗一次检查。修订沿用上节的顺序、删除和预算规则。当前支持至多 64 个坐标，目标和约束须可按静态下标、求和范围及常数分母转成[整数表达式](../../language/proofs.md#192-有约束的单坐标改进)。

**如何读结果。** 查看 `run.frames` 内的 `center`、`prices`、`feasible` 和 `chosen`。只有完整扫描才提交动作。末轮覆盖整个原动作表时，`run.certificate` 和 `run.exit` 记录原契约重验。局优范围以 `original_local` 与 `revised_local` 分别表示。`global_optimality` 仍为 `open`。[背包示例](../../examples/knapsack.md#131-为什么局部收益-10-和全局收益-15-都正确)的五次执行分别检查 2、12、20、27、0 个候选。

**调拨示例。** [合成模型](../../../examples/p7/rebalance/problem.json)有一个中心仓和两个分仓。变量依次为采购量 $q$ 和两项净调出量 $a,b$，负数表示分仓回运。三个地点的期末库存为 $(4+q-a-b,a,1+b)$，各项不得为负。目标是库存相对 $(1,2,2)$ 的偏差平方和，加上采购费 $q/2$ 和调拨费 $(|a|+|b|)/4$。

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

[变换链核验指南](../../legacy/p4/transform.md)展示如何从原问题的保证反推每段变换和终点的证明义务，逐段恢复解与费用，并在原问题上核验最优性或近似损失。

### 2.20 外部求解与数值恢复

[外部求解核验指南](../backend.md)演示如何调用 Z3 求整数流和对偶见证，核验浮点候选取整后的原约束与费用，并在不调用求解器的环境中重放最优性证明。

### 2.21 分支线性证书与程序保证

[分析模型核验指南](../../legacy/p4/analysis-bounds.md)展示如何从双机调度程序构造分支、重放线性组合并回传保证，如何由抽象点恢复执行，以及如何将组合规则用于生产费用下界。

### 2.22 保证驱动的参数推导

[参数推导指南](../../legacy/p5/parameter-derivation.md)从双机调度的性能要求反推提前处理阈值，重放带来源的消元证书，并导出通过 Lean 核验的新程序。

### 2.23 结构补丁与反例筛选

[程序合成指南](../../legacy/p5/synthesis.md)演示如何从按输入顺序处理的程序出发，提交扫描和重排补丁，在真实反例上重新探索修订程序，并从保存的队列恢复推导与核验。

### 2.24 冻结选型与留出评价

[选型与重放指南](../../legacy/p5/selection.md)在满足同一双机调度保证的两个版本间比较完工时间和读取次数，冻结入选版本后执行一次留出评价，并核对归档证据。

**在首次读取前锁定轮次。** 下列演练使用公开样本。先运行第一条命令，另存选型摘要 `pin`。将示例变量改为该摘要后继续。每次演练选一个新轮次，保留已有台账。

```powershell
python -B -m frontends.select freeze --single-open --round demo01
$pin = "独立保存的选型摘要"
python -B -m frontends.select evaluate --single-open --round demo01 --expect $pin
python -B -m frontends.select audit --single-open --round demo01 --expect $pin
python -B -m frontends.select replay --single-open --round demo01 --expect $pin
```

仅 `evaluate` 通过 `--held-out` 加载留出数据。进入 `opening` 后即消耗本轮机会。失败或中断后用 `audit` 核对阶段，禁止重新读取。成功后 `replay` 从台账中的输入重算结果。数据库含成功评价的输入，须由评估者控制访问。该模式禁用 `manifest`、`run` 和 `--full`。更换数据库或轮次不会自动继承限制，独立评估仍需另行登记全部尝试和访问记录。

**冻结程序后绑定配对样本。** [配对入口](../../../frontends/paired.py)适用于同一输入族契约下的本地程序。首个 `--arm` 是对照。按[预算与接触记录](../../../examples/synthesis/paired-policy.json)冻结程序、样本数和判据，随后绑定评估方保管的[有序实例标识](../../../examples/synthesis/paired-panel.json)。评估方可用问题的 `bind(data).id` 逐项生成标识。只有 `evaluate` 读取[外部输入](../../../examples/synthesis/paired-inputs.json)。请在每一步独立保留摘要，并使用新的轮次名。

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

**跨轮核对接触史。** 在新数据库中使用计费协议。沿用上例最初的 `$study` 参数，去掉后来追加的清单、数据库和摘要。以下演练每轮只使用公开样本。正式评价时由评估者在冻结后选题，并在其受控环境单独制作和保管[样本清单](../../../frontends/contact_panel.py)。样本清单和数据库都不能公开。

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

运行 `python -B -m frontends.research` 可查看两条加权顶点覆盖路径。附加 `--withdraw round.0.optimal` 撤销松弛最优性前提，核对保留的下界和原始对偶路径重新生成的 Lean 证明。参见[联合搜索](../../legacy/p5/joint-search.md)。

### 2.26 分配模型检索与重构

运行 `python -B -m frontends.reformulate --opening examples/production/opening.json --compare` 可检索费用流方法，对照开班分支和去掉固定费用的松弛，并独立核验原排程的两个目标。参见[分配模型检索与重构](../../legacy/p5/reformulation.md)。

### 2.27 共享预算与协同求解

运行 `python -B -m frontends.cooperate --case repair1` 可查看启发式解与独立下界如何满足质量要求。用 `python -B -m frontends.cooperate --study --replay examples/portfolio/results.json` 重放三档规模试验。只有原始报告与登记过的任务模板可使用[历史来源绑定](../../legacy/README.md#13-仿射模型变换开发基线)，新的实验使用当前规则来源。参见[协同求解与分级试验](../../legacy/p5/portfolio.md)。

**双向有限盒协同。** 对同一份[计划](../../../examples/portfolio/boxes.json)，按名册依次生成候选或全域覆盖。保存输出的 `digest`，在另一进程中用原问题、数据和计划重放。可改用 `examples/two_machines.json` 和 `legacy/models/five_jobs.json`，另建归档。

```powershell
$plan = "examples/portfolio/boxes.json"
$file = Join-Path ".tools" ("boxes-" + [Guid]::NewGuid() + ".json")
python -B -m frontends.exchange examples/knapsack.json $plan --data examples/items.json --save $file
$expected = Read-Host "独立保存的归档标识"
python -B -m frontends.exchange examples/knapsack.json $plan --data examples/items.json --replay $file --expect $expected
```

`quality` 表示达到约定误差，`optimal` 表示可行值与全域界相等。查看 `providers`、`attempts` 和 `pending` 分辨最佳来源、已用次数和未启动项。重放会重新生成所有已尝试的决策与证明，沿用记录的时刻。计时范围与限制见[证据合并接口](../../detailed-design.md#117-证据合并接口和作用域)。

若要限制候选和覆盖证明的累计大小，将 `$plan` 改为[容量计划](../../../examples/portfolio/boxes-limited.json)，用新路径重跑。第二版的 `payload_bytes` 限 1 至 4,194,304 字节。示例设置 1,024 字节。两题都应保留首个可行决策。查看 `payload` 核对已用额度和余额。第二次尝试应为 `payload_limit`，未核验该覆盖，后两项未启动。问题、参数、计划分别按 1 MiB 模块读取，完整报告按 16 MiB 重放。写出前核对完整编码，已有文件不能覆盖。

### 2.28 从反例到紧性证明

运行 `python -B -m frontends.investigate`，从输入顺序的反例出发，搜索编辑组合、逐步恢复负载关系并推导阈值。参见[双机调度的联合搜索与紧性证明](../../legacy/p5/investigation.md)中的归档、重放和反向检查。

### 2.29 Agent 修订协议

运行 `python -B -m frontends.agent` 可在同一会话内查看编辑权限、提交补丁、定位类型错误、比较和撤销修订。[Agent 修订协议](../agent.md)给出了双机调度与容量优化示例，以及从诊断修复程序的客户端。
