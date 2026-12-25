# 修订与研究实验命令

> 写作日期：2026-12-25
>
> 范围：从仓库根目录运行，按相应版本核对环境和输入。返回[原索引](../commands.md)。

### 2.30 增量重验与会话恢复

运行 `python -B examples/agent/audit.py` 对照评分修改前后的默认动作和 Lean 核验次数。运行 `python -B -m frontends.agent --state agent-run.sqlite` 可保存并重放会话。参见[增量重验与资源说明](../agent.md#3-增量重验)。

### 2.31 仅用结构化协议修复程序

运行 `python -B examples/agent/repair.py` 可复现一次递减失败，查看客户端提交的选择守卫、预算耗尽后保留的路径和重启后的证明结果。参见[诊断、修复与恢复](../agent.md#5-从失败轨迹修复程序)。

### 2.32 通过机器协议推导并核验性能界

运行 `python -B examples/agent/research.py` 可重放双机调度的反例、阈值推导、程序修改、分析模型细化、中断恢复和紧性证明。$4/3$ 对应任务指定的下界。参见[接口与证据说明](../agent.md#6-用协议推导并核验性能界)。

### 2.33 冻结核心后的无权顶点覆盖

运行 `python -B -m checks.freeze` 查看当前冻结的文件和新增内容。运行 `python -B -m tests.p7.unweighted` 对照 1,100 张图并核验匹配程序族的两倍界。运行 `python -B -m tests.p7.preferences` 比较四种评分规则，分别查看程序证明、覆盖大小和读写开销。参见[冻结及证明边界](../../legacy/p7-public/p7.md)。

**核对扩展来源。** 在可信本地检出中从独立保存的[清单](../../legacy/README.md)取得该版本的基线摘要。下列命令只生成待复核范围，检查文件来源、字节摘要、依赖、解释器与预算后，另行取得批准摘要。示例使用尚不存在的输出路径。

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

运行 `python -B -m tests.p7.weighted` 可核验原始对偶程序族、条件舍入定理及小图穷举。第三轮基线见[加权覆盖](../../legacy/p7-public/p7.md#6-第三轮冻结与加权覆盖)。运行 `python -B -m tests.p7.rounding --witness examples/p7/rounding/triangle.json` 可直接复算[参数化舍入及原保证](../../legacy/p7-public/p7.md#7-从-lp-证书到参数化舍入程序)。

### 2.35 公开作业车间基准与跨问题方法迁移

运行 `python -B -m tests.p7.jobs` 重放两种调度程序、窗口下界、B03 证书检索与消融。运行 `python -B -m tests.p7.dispatch_repair` 可重现失败后的 32 组参数搜索与分开记录的重测。运行 `python -B -m tests.p7.jsp_replay` 可从归档的两份报告独立复算 52 次执行。运行 `python -B -m tests.p7.jsp_audit` 可重算四组选型和公开留出评价。历史轨迹核对要求与原报告相同的解释器版本及基础模块，`trace_binding` 列出[当前和历史轨迹的对应关系](../../legacy/README.md#40-m1-完整回归对照与历史调度轨迹)。参见[公开题目、验收门槛和失败记录](../../legacy/p7-public/benchmarks.md)。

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

[复核器](../../../checks/jsp_platform.py)重做主试验、追加预算、全部调参和重测，再次执行每条轨迹以核对两个运行时下的摘要。另核对 B03 的两条执行和证明，Lean 发布版与提交必须一致。两个运行时的标识各自保留。历史计时、隔离顺序及未见题能力待独立验证，旧平台的严格重放要求不变。

### 2.36 OR-Library 容量选址

按[数据获取与重放](../../legacy/p7-public/facility.md#6-复现和负例)准备 `cap41.txt`。运行 `python -B -m tests.p7.facility .tools/cap41.txt` 生成主试验报告。`--extended` 使用追加预算，`--replay` 只检查对应预算的已有报告。运行 `python -B -m unittest tests.test_p7_facility` 可离线复查小实例。运行 `python -B -m tests.p7.opening .tools/cap41.txt .tools/cap41-primary.json` 可用 Lean 重放主试验的[开仓费用](../../legacy/p7-public/facility.md#5-lean-核验了哪些命题)。

### 2.37 分支规则对照与下界合成

按照[九题对照](../../legacy/p7-public/facility.md#73-再现实验)下载数据，运行 `python -B -m tests.p7.facility_pair .tools` 比较按编号与费用差分支的规则。三份流报告备齐后，运行 `python -B -m tests.p7.facility_audit .tools` 复算归档摘要。单独核验分支覆盖可运行 `python -B -m tests.p7.branch_cover .tools .tools/paired-location-results.json --paired`。

### 2.38 网络证书、原整数模型定理和跨算法合并

先按[选址复现步骤](../../legacy/p7-public/facility.md#6-复现和负例)准备两份流报告。运行 `python -B -m tests.p7.flow_proof .tools` 核验不同网络的流最优性。运行 `python -B -m tests.p7.shipping .tools --replay tests/p7/receipts/ship-cap41.json` 从原模型重建 40 个叶子证明并核对回执。使用[九题报告](../../legacy/p7-public/facility.md#73-再现实验)运行 `python -B -m tests.p7.facility_merge .tools .tools/paired-location-results.json` 可合并两份完整预算的不同证据。

### 2.39 固定预算选型与费用变化的评价

按[固定预算对照说明](../../legacy/p7-public/facility-selection.md#4-如何重放)准备输入和已冻结的选型回执。运行 `python -B -m tests.p7.facility_results .tools` 对比完整试验证据与归档摘要。该命令只使用已保存的流报告。运行 `python -B -m unittest tests.test_p7_facility_holdout` 可离线复查预算、前缀和失败记录。

### 2.40 固定决策与语义对应

在仓库根目录使用已安装 Lean 工具链的 Python 环境。下列命令分别检查最小化、情景扩展、最大化与共同排程。每条命令重建 Lean 模块，输出 JSON。

```powershell
python -B -m frontends.semantics examples/semantics/production.json
python -B -m frontends.semantics examples/semantics/expanded.json --prior examples/semantics/production.json
python -B -m frontends.semantics examples/semantics/knapsack.json
python -B -m frontends.semantics --allocation A B
python -B -m frontends.semantics --allocation B C
```

原需求的最优值为 15，扩展后为 18。`transfer` 中旧下界有效、旧点失败，仍需更紧的界。背包的最大值为 15。A 与 B 不能共用排程，B 与 C 有一个共同排程。本节旧入口的 `projection` 保存原模型上的检查，`receipt` 仅证明简化任务。若需原分配上的存在或无解结论，使用[统一任务入口](../commands.md#261-核对共同排程)。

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

**从外部检查点恢复。** 以下[合成事件](../../../examples/semantics/production-events.json)绑定仓库中 LF 版本的初始文件。先核对 `production.json` 的原始字节 SHA-256 与事件流 `origin` 一致。如果检出时自动转为 CRLF，应在新路径取出 Git 保存的原始文件，保留旧输入与旧摘要。下列命令只在新目录写入本机记录。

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

使用含需求 10 和 12 的[整数例](../../../examples/semantics/expanded.json)。默认后端为有限枚举，`--backend z3` 使用项目环境内的外部求解器提供候选。下面的命令保存并重放含原始求解记录的回执。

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

固定[容量任务](../../../examples/step_capacity.json)，依次检查同一个程序的五个版本。`--data` 给出运行回归输入。族定理量化全部合法容量。第二条命令从原始参数重建报告并与第一条的文件核对。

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

报告中的 `revisions` 按参数顺序排列。[字段含义](../../language/proofs.md#5-分开核验路径与选择器)区分数学声明、证据复用和具体执行。这里只要一个版本尚未完成，整组就返回 2，所以两条命令均预期返回 2。仅传入 `base.orp` 和 `prefer_two.orp` 时预期返回 0。报告不匹配时返回 1 和 `E_REPLAY`。

```powershell
python -B -m unittest tests.test_obligations
```

#### 2.43.1 核验单循环执行路径与步数

[任务清单](../../../examples/program/obligations/execution.json)绑定问题、合同、分析、回归输入和原程序。从独立保管的[源码清单](../../legacy/README.md#153-从契约生成近似保证)取得 `ORPROOF_BASELINE`，在仓库根目录选择空闲路径。首次执行后另存标准输出中的 `digest`，重放时将其设为 `ORPROOF_EXPECT`。

```sh
d=examples/program/obligations
report=.tools/prefer-two-paths.json
python -B -m frontends.path_execution run "$d/execution.json" --candidate "$d/prefer_two.orp" --baseline "${ORPROOF_BASELINE:?}" --report "$report"
python -B -m frontends.path_execution replay "$d/execution.json" --candidate "$d/prefer_two.orp" --baseline "${ORPROOF_BASELINE:?}" --report "$report" --expect "${ORPROOF_EXPECT:?}"
```

两条命令同时去掉 `--candidate` 和参数并换用新报告路径，可核验原程序。核对 `study.revisions` 中的增量与冷启动审查，再对照 `cases` 的全部路径和首选执行。容量 4 时，换评分前后都有两条路径，默认执行从 12 步变为 8 步。[程序族上界](../../language/proofs.md#51-单循环执行路径与步数)均为 34 步、18 次写入，容量 4 的默认写入次数从 6 降为 4。换用 `guard.orp`、`missing.orp` 或 `unfilled.orp` 时，当前版本仍有未闭合的目标，返回 `E_PROOF`。未覆盖所有具体路径时也不签发回执。

### 2.44 从比例保证反推程序和证明

[容量例](../../../examples/gap/capacity.json)的原算法选取 24 个单位，每个单位费用为 5。三条需求分别至少为 10、11、12。原点可行，初始下界只使用需求 10。[加权覆盖例](../../../examples/gap/cover.json)有两条相邻边，初始程序选择两个端点。下面两条命令对每项任务运行全部默认路线。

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

- `--actions` 接收按优先顺序排列的数组，空数组只检查原方案。`--withdraw initial` 撤销初始界证据，仍能用增加需求 12 的独立证据核验原程序。详见[补丁格式和权限](../agent.md#7-选择比例搜索动作)。
- `--budget` 默认允许 64 次研究规则尝试。`work` 单列程序执行、补丁、语句步数、松弛模型枚举点、约束行判定和比较次数。`graph.frontier` 保留预算不足时尚可执行的规则。`--replay` 从原输入重新构建并核对完整报告。
- 退出码 0 表示至少一条路线的原保证通过 Lean 核验。1 表示输入、授权、重放或核验被拒。2 表示仍开放。`proof.comparisons` 区分已证比例与当前证据不足。`scan_checks` 单列自动扫描的结果与定理。默认选择首个达标方案，所有比较结果仍可查看。

```powershell
python -B -m unittest tests.test_gap tests.test_research
```

### 2.45 中断和恢复比例研究会话

[示例客户端](../../../examples/agent/gap.py)通过 `frontends.agent --gap` 收发 JSON Lines。以下两次调用使用不同进程。第一次检查基线、提交候选列表并执行一步，第二次带上第一次输出的检查点恢复，继续到队列耗尽。

```powershell
$db = Join-Path $env:TEMP ("orproof-gap-" + [guid]::NewGuid().ToString() + ".sqlite")
$task = "examples/gap/capacity.json"
$first = python -B examples/agent/gap.py $task --state $db --budget 13 --pause | ConvertFrom-Json
$last = python -B examples/agent/gap.py $task --state $db --budget 13 --resume $first.checkpoint | ConvertFrom-Json
$last.routes | Select-Object name, status, saved_cost, raised_lower
```

`$first.spent` 应为 4，`$last.spent` 应为 13，`$last.remaining.rules` 应为 0。换成 `examples/gap/cover.json` 时新建状态库，并将两条命令中的预算都改成 9。两例均应得到 `proved`。完整报告的 `digest` 可用于与另一份连续运行结果比较。`checkpoint` 绑定命令历史，分段方式不同时可以不同。

手动接入时使用[协议指南](../agent.md#8-中断恢复与累计预算)。恢复需要原数据库和相同的宿主设置。检查点应和数据库分开保存。重复提交旧游标、已消费票据或跨任务日志都会被拒绝。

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

配对差值按箭头右侧减左侧，费用差为负表示更便宜。没有共同达标题时 `deltas` 为 `null`。退出码 0 表示所有实验完成，允许有未达标的题。退出码 1 表示输入或重放被拒绝，2 表示中断或读写失败。参见[实验定义](../../detailed-design.md#85-比例保证下的受控实验)。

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

`agreement` 核对同一题每条路线的结论，双方都未达标时也可能一致。中断时该值为 `null`。发现差异或中断时命令以退出码 2 结束。报告中的 `target_points` 只计目标模型的枚举点，`overhead` 另列映射往返、回传检查和原题复算。`reformulation_ns` 是 `generation_ns` 中的分段耗时，不能再次加到总耗时。详细证明范围见[自动重构设计](../../detailed-design.md#86-自动重构与原费用下界)。

### 2.48 重放生产决策事件

[42 条合成事件](../../../examples/production/events.json)覆盖正常采用、承诺与反馈、产能变化、修复、撤销、时限和重复提交。先连续执行，再在第 17 条后停止，用外部检查点恢复。最后一次命令会将完整重算结果与第一份报告逐项比较。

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

`--stop` 给出累计消费条数。`--state` 保存逐条提交的 SQLite 日志。`--expect-state` 绑定上次外部保存的检查点。`--output` 只写新文件。输入或回放不符时退出码为 1，文件或工具链失败时为 2。退出码 0 表示本次重放通过核验。`release` 始终为 `withheld`。收到 `manual` 或 `withheld` 时，读取 `outcome.reasons` 及 `audit.failed_rules`。合成数据及审批均不能用于真实发布。各项结论见[生产示例](../../examples/production.md#4-按事件重放一次产能变化)。

### 2.49 多种子分级规模实验

[预先登记的计划](../../../examples/portfolio/repeated.json)包含三档规模、三个种子、三次重复和六种配置。先查看计划摘要，再重放[完整报告](../../../examples/portfolio/repeated-results.json)。重放在本机重新核验证据，不启动原求解进程。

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

`calibrated` 表示小档穷举与费用流的最优值配对校准是否通过。`admitted` 表示时限内达标或最优的次数，`feasible` 包括超时前得到的可行解。配对差值为箭头右侧减左侧，`worse` 表示共同达标中的字典序退化。`first_feasible_ns`、`elapsed_ns` 等以纳秒计。参见[计费与配对规则](../../detailed-design.md#119-分级规模实验与重复测量)。

**核对历史分母。** [独立入口](../../../frontends/scale_review.py)要求另行保管的计划标识和测量摘要。下例使用仓库中的旧档，核对结果只能标记为 `historical_only`。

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
