# 任务与扩展命令

> 写作日期：2026-12-25
>
> 范围：从仓库根目录运行，按相应版本核对环境和输入。返回[原索引](../commands.md)。

### 2.60 编译修订和重放统一任务

在可信本地环境中，`frontends.task` 成功时仍返回完整任务结果。失败诊断只包含 `code`、`path` 和 `redacted`。未知键、重复键和自定义标识符不会作为定位信息返回。按结构前缀在本地原文中排查，例如 `/imports` 表示检查导入清单。文件或运行时错误返回 `open` 和异常类别。非法参数以退出码 2 在标准错误中返回 `E_ARGUMENT`。进程内调用仍能得到完整的 `Diagnostic`，不得把原始异常或成功报告直接转发到外部系统。

[输入限额](../../../core/wire.py)按每份 UTF-8 文件或每条消息分别计算，根值深度为 1。对象键不计节点，容器及其每个值各计 1 个。超过限额返回 `E_BUDGET`。请按诊断路径缩小对应输入，保留原契约和证书内容。

**检查模型定义域。** 在可信本地环境运行以下命令。首次保管返回的 `digest`，重验时用 `--expect` 传入该摘要。更换实例、契约或修订须另存结果。

```powershell
python -B -m frontends.task domains examples/tasks/schedule.json
python -B -m frontends.task domains examples/tasks/pack.json
python -B -m frontends.task domains examples/tasks/pack.json --changes examples/tasks/pack-changes.json
```

`goals` 中每条[义务](../../language/mathematics.md#2-定义域也是证明目标)给出参数位置、上下文和到达次数。调度检查 8 个决策，背包检查 32 个。命令限直接模型、4,096 个决策和 1,000,000 次表达式求值观察回调。超限返回 `E_BUDGET`。这些限额不包括任务编译，也不代表进程资源隔离。成功时 `instance_checked` 仅覆盖给定输入的模型和契约参照，`family` 保持 `open`。

**使用 Mathlib 复核整数向量任务。** 在可信本地工作区按[扩展说明](../../../formal/README.md#4-可选-mathlib-扩展)准备桥接依赖。下列命令核验最后一次修订的返回点与最优值，普通的任务重放仍须逐版运行。新建回执时，先从独立保存的[开发基线](../../legacy/README.md#153-从契约生成近似保证)取得源码摘要。复核另一版本时相应更换基线。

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

第四版继续核对[归约变量的作用域](../../detailed-design.md#551-从二元向量模型重建实例命题)。检查 `decision.binding` 为 `named_fold_resolution`，在 `axioms` 中查看 `reviewBinding`、`reviewMeaning` 和 `reviewBenchmark`。这一步保留解码和程序执行的信任假设。

第四版保留定义域记录。相同任务和修订下，将 `decision.domain_report` 与上述 `domains` 返回的 `digest` 比较。检查 `decision.decisions` 和 `decision.sites`，前者是声明域内的决策数，后者是义务位置数。Lean 核对每个位置的路径、规则、条件和到达次数。旧版极值回执只能在相应旧版上重放。

**从锁定源码重建依赖。** [重建入口](../../../checks/source_order.py)使用上文的 `$pin`。需安装含 `src/lean` 的 Lean 工具链，并保留桥接依赖的完整 Git 检出。每个 `--case` 指定一个任务，可跟一个授权修订文件。一次最多提交 16 个不同修订，须共用同一组导入模块。生成和重放均在新目录中编译。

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

整数不含负号最多 4,096 位。文本程序还限制为 65,536 个词法单元，并检查括号、语句嵌套和解析后的结构。报告内的修订仍按独立修订限额核对。报告在创建前按重放限额检查。受限宿主另有[准入规则](../commands.md#263-在受限环境中核验实例)。可用 `python -B -m unittest tests.test_wire` 复核边界和失败后恢复。

[调度声明](../../../examples/tasks/schedule.json)与[背包声明](../../../examples/tasks/pack.json)使用相同入口。从项目根目录运行，使用 `--root` 可显式指定宿主允许的导入根。`compile` 只读声明。`run` 以新文件保存回执。`replay` 在独立进程中重建原始任务、每次修订及最终结果。保管运行返回的摘要，避免从待验证的报告反推可信摘要。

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

首两项分别修改评分与递归过程。后两项更换参照和数据。`schedule-longest` 应返回 `refuted`，此处重放成功表明原违例得到复核。`transfer` 核对新的决策顺序并报告 `unchanged_feasible=false`。`--prove` 核验单个实例的决定，省略后只运行解释器及其出口检查。四份声明都应返回 `lean_vector_instance`。检查[源输入回执](../../language/proofs.md#9-统一任务的源输入回执)中的输入摘要、`sourceExit` 及 `host_sourceExit`。完整的程序族结论仍待证明。详见[编辑接口](../agent.md#14-用任务声明提交修订)与[核验范围](../../detailed-design.md#271-现行任务装配接口)。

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

**核对实际复用。** 调度的第二次运行应复用 14 条引理，重验 1 条。背包应复用 24 条，重验 2 条。冷重放每次分别重验 15 条和 26 条。检查保存的 `history[0].local.changed` 可定位变化的路径和所依赖的源码。`proof.local.status=local_only` 只覆盖[列明的局部命题](../../language/proofs.md#10-局部引理与失效范围)。

**重算执行事件。** 对表格和贪心扫描任务使用 [`--require-trace-proof`](../../examples/knapsack.md#8-执行正确的程序也可能给出次优解)。该选项包含 `--prove`。必须同时查看 `proof.structured_trace.guarantee` 与 `proof.status`。扫描示例的执行证明通过，最优契约被反驳。超出[支持范围](../../language/proofs.md#14-执行事件与求解保证)或漏审声明时命令失败。

**比较同一修订的两种核验成本。** [观测入口](../../../checks/task_cost.py)适用于可信本地环境中的直接整数向量任务，需要访问本次工作进程及其子进程的内存统计。依赖只用于观测。先构建 Lean 库，减少首次构建对测量的影响。

```powershell
python -m pip install --only-binary=:all: psutil==7.2.2
python -B -c "from formal import kernel; kernel.lake(kernel.ROOT, 'build', 'ORProof.VectorTask').check_returncode()"
foreach ($name in "schedule", "pack") {
    $file = Join-Path ".tools" ("cost-$name-" + [Guid]::NewGuid() + ".json")
    python -B -m checks.task_cost "examples/tasks/$name.json" --changes "examples/tasks/$name-changes.json" --output $file
    Get-Content -Raw $file | ConvertFrom-Json | Select-Object status, comparisons, attempts
}
```

`comparisons` 从初始任务开始，依次比较每次修订的程序、执行轨迹、完整证明、工具链和判定。`attempts` 保留各次耗时、目标复用、求解与核验次数、采样数及漏采数。按[成本口径](../../detailed-design.md#542-统一任务的局部引理)解释各字段。没有观测到必要进程时仍保留数学比对，整份报告为 `incomplete`。数学结果冲突时为 `mismatch`。测量报告不授予证明或发布资格。

**定位中断。** 先看 `status`，再看两组 `attempts`。`worker_failures` 仅在进程启动失败、退出异常或输出不完整时出现。`retained` 为该模式已经接收的完整行数。`stage=worker` 的下标是第一条无法确认的记录，不能据此断言已开始执行。即使所有比较均为 `equal`，进程异常也会阻止出具完整观测。保留失败报告，重跑时换用新路径。

**重算证明和成本计数。** 在上段循环中，对每份完整报告执行下列命令。先从[开发清单](../../legacy/README.md#153-从契约生成近似保证)取得与测量版本相符的 `$pin`。复核已有报告时从独立保管处取得报告标识。

```powershell
$observed = Get-Content -Raw $file | ConvertFrom-Json
$review = Join-Path ".tools" ("review-$name-" + [Guid]::NewGuid() + ".json")
python -B -m checks.cost_review "examples/tasks/$name.json" --changes "examples/tasks/$name-changes.json" --report $file --expect $observed.id --baseline $pin --output $review
```

[复核器](../../../checks/cost_review.py)从任务文件重建两组证明，逐次核对实际生成的决策和启动的 Lake 命令。失败、部分观测、版本变化或配对不全时不出具成功回执。耗时核对分项之和。第二版报告的 `memory.scans` 逐次记录相对起止纳秒、宿主、子孙和其中 Lean 进程的 RSS 字节数。漏采行只有起止时刻。复核报告的 `reductions` 列出每步首个合计峰值的位置 `peak_scan`、字节数、有效次数、漏采次数及与核验阶段重叠的 Lean 采样次数。位置从零开始，包含漏采行。第一版报告只有摘要，不能复算各轮之和。两版均无法证明观测来源和两次采样之间的实际峰值。

**归档原文与逐版证明。** 仅用于允许留存全部原文的可信本地任务。对上文每份完整测量报告，从独立记录取得报告标识。下列命令在新文件中保存原文、原测量、两种复核的工作记录和逐版重建结果。指定外部输入目录时，归档命令另传 `--root`。重放只接受归档、独立保存的归档标识及源码基线。

```powershell
$archive = Join-Path ".tools" ("archive-$name-" + [Guid]::NewGuid() + ".json")
$measured = Read-Host "测量报告标识"
python -B -m checks.revision_archive --task "examples/tasks/$name.json" --changes "examples/tasks/$name-changes.json" --report $file --expect $measured --baseline $pin --output $archive
$expected = Read-Host "另行保存的归档标识"
python -B -m checks.revision_archive --replay $archive --expect $expected --baseline $pin
```

检查每版 `compiled.origin_map`、`execution`、`proof` 和 `work`。`order` 给出复核时二元决策的枚举顺序。重放仍需与归档匹配的源码、依赖和工具链。含完整程序及输入的归档不应进入受限接口的公开日志。原观测不完整时保留原报告，不生成成功归档。

**从修订归档重建决策证明。** 配置上文从锁定源码重建依赖所需的 Lean 与 Mathlib。用[逐版复核器](../../../checks/revision_source.py)在同一基线上重验两条成本路径，再编译依赖并检查每个版本的决策证明。导入文件全部来自归档。按需重复传入 `--archive`、文件路径和外存标识。一次最多 8 份归档，含初始版共计不超过 16 个不同修订。

```powershell
$chain = @("--baseline", $pin, "--archive", $archive, $expected)
$rebuilt = Join-Path ".tools" ("rebuilt-" + [Guid]::NewGuid() + ".json")
python -B -m checks.revision_source @chain --output $rebuilt
$rebuiltId = Read-Host "独立保存的逐版复核标识"
python -B -m checks.revision_source @chain --replay $rebuilt --expect $rebuiltId
```

按 `links` 顺序核对归档、测量、修订位置和判定。每行对应 `rebuild.cases` 中相同位置的一份内核审计。用 [schedule-longest](../../../examples/tasks/schedule-longest.json) 与[修订](../../../examples/tasks/schedule-longest-changes.json)重复成本采样、归档和逐版复核。两版都应为 `refuted`。复核成功只说明反例经重算一致。

### 2.61 核对共同排程

[情景 A、B](../../../examples/tasks/periods-ab.json)和[情景 B、C](../../../examples/tasks/periods-bc.json)引用同一份订单。两组都要求先作决定，再观察产能。运行前按本指南配置 Lean。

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

两组的 `proof.status` 均应为 `proved`。前者的 `projection.status` 为 `no_common_decision`，表示投影后无共同解。后者为 `common_witness`，表示同一份排程通过两种产能的检查。两份报告均应返回 `lean_exact_projection`。在 `proof.original.axioms` 的 22 条声明中，核对 `originalExit` 和 `host_originalExit` 对应的原排程，另核对 `actualPoint` 和 `host_actualPoint` 中的投影点或不可行结论。费用和变更量仍由 Python 计算，发布保持关闭。详见[推导与计数](../../theory/decision-safety.md#32-在-b14-上区分事前承诺和事后重排)和[核验范围](../../detailed-design.md#272-从原分配核对共同决策)。

**按原条款核对交付表。** [入口](../../../frontends/delivery_review.py)用宿主另存的审核摘要核对[合成记录](../../../examples/production/periods-bc-review.json)。先查看条款和坐标，再提交[完整分配表](../../../examples/production/periods-bc-submission.json)。无共同决策时提交 `null`，核验器仍要求无解证明。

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

**从原文归档重放。** 沿用上面的 `$report`、`$expected`、`$source` 和 `$review`。[归档入口](../../../checks/delivery_archive.py)要求外部保存的源码清单、审核记录、交付报告和归档标识。此处的审核摘要只适用于上例。切换版本时从对应的[清单记录](../../legacy/README.md)取得正确的基线。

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

下面换用[两次观测](../../../examples/semantics/signals.json)和[逐情景动作](../../../examples/semantics/actions.json)。删除 `--policy` 参数及其路径可让系统自行构造最早可行策略。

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

原任务仍为 `instance_infeasible`，附加检查的 `earliest` 为 2、`feasible` 为真。只看见 `normal` 时不能同时满足 A、B。将信号文件副本中的 `decision_stage` 改为 1 后仍提交相同动作，应得到 `E_FUTURE`。保留新时点并去掉动作，核验器会证明该时点不可行。详见[信号与策略契约](../../language/proofs.md#17-一次决策的最早可行时点)。

此入口的拒绝信息只报告代码和受限位置。读取失败和运行时故障仅报告异常类型。成功回执含动作和可能阻止提前决策的信号前缀，应按输入的授权范围保管。

#### 2.61.2 按不同时间承诺库存决策

[两天库存](../../../examples/semantics/inventory-model.json)要求每天累计供应恰好等于当时的累计需求。初始库存、第一天补货和第二天加急量各为 0 或 1。第一天需求为 1 或 2，第二天新增 0 或 1。[信号清单](../../../examples/semantics/inventory-signals.json)列出四条历史。[宿主时点表](../../../examples/semantics/inventory-commitments.json)把三个承诺分别锁在阶段 0、1、2，整条执行最多读两次信号。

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

省略 `--program` 时系统搜索每个变量可在承诺时点确定的策略。指定[选择器](../../../examples/semantics/inventory-selector.json)时独立验证所交程序。两次的来源标识不同。提前一次定完三个数量无解，统一等待的最早可行阶段为 2。分阶段时 `recourse.status` 为 `feasible`。初始备货 1 件，第一天只在高需求时补货，第二天只在加急时补货。

将时点表副本中 `order` 的阶段改为 0，省略程序时应得到 `recourse.status=infeasible`。仍提交旧程序时应得到 `E_FUTURE`。只把原表的 `max_reads` 改为 1 时，两种调用均报告 `E_BUDGET`，不能据此宣称不存在更节省读取的策略。成功回执含程序和读记录，按原任务授权范围保管。见[证明与信任范围](../../language/proofs.md#18-分阶段承诺与读取权限)。

#### 2.61.3 核验排程承诺与产能观察

从独立保存的[源码清单](../../legacy/README.md#153-从契约生成近似保证)取得 `ORPROOF_BASELINE`。在仓库根目录使用空闲报告路径。首次输出的 `digest` 需另存，重放时用它设置 `ORPROOF_EXPECT`。

```sh
name=ab
model=examples/tasks/periods-$name.json
policy=examples/production/periods-$name-policy.json
report=.tools/periods-$name-timing.json
python -B -m frontends.timing run "$model" --candidate "$policy" --baseline "${ORPROOF_BASELINE:?}" --report "$report"
python -B -m frontends.timing replay "$model" --candidate "$policy" --baseline "${ORPROOF_BASELINE:?}" --report "$report" --expect "${ORPROOF_EXPECT:?}"
```

将 `name` 改为 `bc` 可复核另一份承诺。两条命令同时去掉 `--candidate` 及其路径并使用新报告路径，可核对自动见证。重放会从原始导入重新运行程序与两组证明。报告路径、输入和首次输出的摘要应成套保留。

观察 [A、B 候选](../../../examples/production/periods-ab-policy.json)的 `stage` 为 2，最早可行阶段为 1。将候选复制到新路径并把阶段改成 0，两个相同观察下的动作互异，返回 `E_FUTURE`。[B、C 候选](../../../examples/production/periods-bc-policy.json)在阶段 0 使用同一矩阵。`actual` 始终指原合同的事前结论，[时点对照](../../language/proofs.md#24-排程承诺与产能观察)不产生发布许可。

### 2.62 检查七类扩展的语义

分别读取[问题和候选](../../../examples/scopes)。改变候选时保留原任务，可以检验信息泄漏、前沿不全、重复使用物品或跨子问题超出总容量等错误。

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

对照[最小验收例](../../detailed-design.md#74-跨领域的最小验收例)阅读输出。四次函数在零点导数为零，比较点 1 的目标更好。库存例的三个固定决策期望损失相同，向量目标却互不支配。查看 `gaps` 判断哪些结论仍然开放。`inspect` 不接受 `--prove`。

#### 2.62.1 核验实区间多项式

[证明范围](../../language/proofs.md#20-实区间多项式的全局界)限于单变量有理系数的实数问题。使用[锁定的 Mathlib 桥接环境](../../../formal/README.md#4-可选-mathlib-扩展)。从仓库根目录运行下列命令，macOS 原生缓存不可用时使用[解释器方式](../commands.md#11-在新电脑恢复工作区)获取同一批模块。

```sh
(cd formal/bridge && MATHLIB_CACHE_DIR="$PWD/../../.tools/mathlib-cache" lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.Linarith Mathlib.Analysis.Calculus.Deriv.Pow Mathlib.Analysis.Calculus.Deriv.Add Mathlib.Analysis.Calculus.Deriv.Mul Mathlib.Analysis.Convex.Function)
python -B -m unittest tests.test_polynomial tests.mathlib_polynomial
```

从独立记录取得与源码匹配的[基线摘要](../../legacy/README.md#153-从契约生成近似保证)，设为 `ORPROOF_BASELINE`。用空闲路径保存报告，首次输出中的 `digest` 须另行保存。换为 `quadratic` 可检查凸二次问题。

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

按[策略和前沿的证明范围](../../language/proofs.md#21-有限历史上的策略与前沿)核对承诺时点。将独立保管的[基线摘要](../../legacy/README.md#153-从契约生成近似保证)设为 `ORPROOF_BASELINE`，报告使用新路径。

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

从独立记录取得[基线摘要](../../legacy/README.md#153-从契约生成近似保证)并设为 `ORPROOF_BASELINE`。在仓库根目录用空闲路径创建报告。将 `name` 换为 `single-item` 可检查单件背包。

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

设备维护应给出 `service`、`run`、`repair` 和费用 $7/3$。在报告 `answers[0]` 中查看完整策略表 `rows`、实际路径 `path` 和单位分母 `scale`。每个表项形如 `[状态名,[整数值,动作名]]`，终端行的动作名为空。逐项解释见[递推与策略恢复](../../language/proofs.md#22-有限阶段的递推与策略恢复)。`E_BOUND` 表示至少一个动作违反所报界，`E_RECOVERY` 表示动作或取等值不符。基线不匹配时检查 `/baseline`，更换源码后另建报告。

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

从独立记录取得[基线摘要](../../legacy/README.md#153-从契约生成近似保证)并设为 `ORPROOF_BASELINE`。在仓库根目录选择空闲路径。将 `name` 换成 `facility` 可检查两设施原例。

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

[割与恢复](../../language/proofs.md#23-共享容量分解的割与恢复)的证据保存在 `answers[0]`。先核对设施及客户名，再按下列顺序阅读。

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

[受限宿主](../../../frontends/guarded.py)仅接受[示例策略](../../../examples/guarded/policy.json)已批准的 `schedule` 或 `pack`。两题运行的都是带修订的原始声明。Agent 只提供[请求](../agent.md#15-请求受限核验)。宿主负责认证、保管独立基线与密钥、提供受信的安装和数据目录。普通 `frontends.task` 不提供这些进程限制。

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

授权过期、额外字段、文件或清单变更及回执不符均返回非零状态。保留拒绝码和可用的请求标识，禁止改用无隔离入口绕过。受限接口不写完整报告。可信宿主负责记录脱敏输出。常规回归执行四项原有跨平台准入测试和五项授权复查测试。九项 Linux 集成测试须单独执行，缺少环境会报错。详见[执行边界](../../detailed-design.md#993-受限实例核验)。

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

[回收与撤回测试](../../../tests/retention.py)使用独立临时目录。在 POSIX 上执行 `python -B -m unittest tests.retention`，不访问部署目录。

**到期和备份恢复演练。** 宿主在授权到期前须独立执行检查。恢复备份后先保持入口关闭，核对当前状态目录和授权记录，执行检查并确认清理成功，再按上文复核停机原因。过期请求在授权阶段被拒，不能依靠它触发清理。不得用旧备份覆盖撤回记录。本程序不安装定时服务。

在 Linux 的普通用户下，将 `ORPROOF_LINUX_LEAN` 指向同版本 SDK，按下列命令复测文件和宿主行为。测试使用合成输入、六秒授权和真实时钟，独立子进程中断后由测试宿主检查，再从临时副本恢复已登记的目录。它不启动隔离核验器，也不读取部署备份。

```sh
python3 -B -m unittest tests.retention_linux tests.retention tests.shared_storage tests.test_guarded tests.test_live_grant tests.guarded_linux.LinuxGuard.test_host_interruption_and_exclusion tests.guarded_linux.LinuxGuard.test_guard_state_is_private_and_fail_closed
```
