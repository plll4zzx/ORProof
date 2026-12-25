# 整数模型与证书命令

> 写作日期：2026-12-25
>
> 范围：从仓库根目录运行，按相应版本核对环境和输入。返回[原索引](../commands.md)。

### 2.50 核对有界整数 MPS 输入

首次验收采用 MIPLIB 3.0 的 `p0033`。从[登记文件](../../../examples/miplib/p0033.json)读取[官方归档](https://miplib2010.zib.de/miplib3/miplib3.html)所列文件的地址。选择时要求纯二元、整数系数、至多 64 列和 64 条约束。归档索引未列明实例的再分发许可，仓库只提供获取说明、摘要和本地求出的见证。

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

自备[整数 MPS 文件](../../language/modeling.md#6-有界整数-mps-输入)时，执行 `python -B -m frontends.mps model.mps` 可只检查模型。`--candidate projected.json` 指定要核对的 `orproof.fixed.v1` 投影。`--witness point.json` 读取形如 `{"point":[2,0],"value":15}` 的给定解，坐标按 MPS 中的列顺序排列。`--require-proved-translation` 要求解码器与项提取都已证明，目前会被拒绝。

#### 2.50.1 复核 MIPLIB 2017 开发样本

先按上节准备 `p0033` 和临时目录。以[官方清单](https://miplib.zib.de/download.html)和[结构表](https://miplib.zib.de/tag_benchmark.html)为准，按[预登记规则](../../../examples/p7/miplib/selection.json)复算名单。只在本地使用[六份指定模型](../../../examples/p7/miplib/inputs.json)。仓库不分发模型或参考答案。测试程序本身不联网。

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
python -B -m benchmarks.miplib.batch $dir --p0033 $env:ORPROOF_P0033 --save $batch
python -B -m benchmarks.miplib.batch $dir --p0033 $env:ORPROOF_P0033 --expect $batch
python -B -m unittest tests.test_p7_miplib tests.test_mps
```

批次要求清单原始摘要、结构列、实例名集合和分层名单一致。压缩包或原文摘要错误、缺文件均记入 `unavailable`，保留六例分母并返回非零状态。原入口拒绝记入 `rejected`。命令正常结束只表示复核过程完成，须另看 `correspondence` 计数。对照例 `p0033` 单列。报告写入新文件，重放逐字段比较，包括当前源码和 Lean 版本。

在 `85fca7e` 上预期六例拒绝、零例缺失。[稀疏行换算](../../language/modeling.md#65-精确换算稀疏行)的 53 项核验只覆盖宿主提交的算术。更换环境或版本请重建报告，保留原结果。未设置 `ORPROOF_MIPLIB_2017` 时跳过需要六份外部文件的单测。

#### 2.50.2 复核整数变量的隐含界

先按第 2.50.1 节取得输入。复用其中含非二元变量的纯整数组，保留原始入口的六例结果。用[已有候选](../../../examples/p7/miplib/implied-box.json)重放时，Lean 从两份当前投影重新计算，不启动求解器。下列单测另行调用 Z3，直接从原文构造有理线性松弛，逐列检查能否超过上界至少一个单位。

```powershell
$proposal = "examples/p7/miplib/implied-box.json"
$receipt = Join-Path $dir "implied-box-receipt.json"
python -B -m tests.p7.implied_box $dir --replay $proposal --save $receipt
python -B -m tests.p7.implied_box $dir --replay $proposal --expect $receipt
python -B -m unittest tests.test_p7_implied_box tests.test_p7_miplib tests.test_mps
```

`gen-ip002` 的 `all_feasible` 覆盖全部可行点。`gen-ip054` 的 `no_worse_than_incumbent` 只约束不劣于给定点的可行点。后者的第 7 列没有全域上界。候选中 `coordinate` 从零开始，回执中的 `unbounded_column` 从一开始。详见[隐含界的条件](../../language/modeling.md#66-从约束推出有限搜索范围)。

要重新寻找乘子和可行点，可把 `--replay $proposal` 换为 `--propose (Join-Path $dir "new-proposal.json")`，并为回执指定新路径。允许不同候选通过同一套证明。无证据时保留未决状态。不能用新候选覆盖旧回执。

#### 2.50.3 从稀疏整数原文重放定型任务

用第 2.50.1 节的六份模型和第 2.50.2 节的候选。下列开发命令把支持的输入编入原有定型任务，独立重读原文并核对[原始目标与定型语义](../../detailed-design.md#11101-从稀疏整数约束到定型任务)。前两条命令关闭 Python 第三方包加载，不运行求解器。

```powershell
$proposal = "examples/p7/miplib/implied-box.json"
$fixed = Join-Path $dir "sparse-fixed.json"
python -B -S -m tests.p7.sparse_fixed --batch $dir --replay $proposal --save $fixed
python -B -S -m tests.p7.sparse_fixed --batch $dir --replay $proposal --expect $fixed
python -B -m unittest tests.test_p7_sparse_input tests.test_p7_sparse_fixed tests.test_p7_implied_box tests.test_p7_miplib tests.test_mps
```

`selected` 应为 6。两例通过给定点和对应检查，四例在 `unsupported` 中保留原因。缺少文件或摘要错误会使批次失败。无法证明的候选不能记为格式不支持。第 2.50.1 节的原始入口仍须独立复核。

对照[同版记录](../../development-status.md#15-m2-同版运行记录)时分别读取 `results`、`unsupported` 和 `trust.optimum`。前两项应覆盖全部六例，互不重叠。当前只有 `gen-ip054` 和 `gen-ip002` 进入定型任务。两者都核对了最优解如何在两种表示间传递。要断言给定点最优，仍须在一侧证明没有更好的可行点。

对自己的[非负整数 MPS](../../language/modeling.md#67-将整数搜索范围编入定型任务)可按以下方式生成候选和导出定型输入。将 `model.mps` 换成未压缩文件。生成候选需要 Z3。输出路径必须尚未使用。

```powershell
$one = Join-Path $dir "one-proposal.json"
$record = Join-Path $dir "one-receipt.json"
$task = Join-Path $dir "one-task.json"
python -B -m tests.p7.sparse_fixed --mps model.mps --propose $one --save $record --export $task
python -B -S -m tests.p7.sparse_fixed --mps model.mps --replay $one --expect $record
```

单文件回执的 `results.model.exported` 是导出文件的 SHA-256。`scaled_value` 除以 `scale` 即原目标值，`value` 按分子和正分母保存。请一起保留原文、候选、回执及导出文件。导出文件单独使用时只携带定型任务的可行性契约。

### 2.51 在 MPS 模型间传递界并恢复原解

先按[第 2.50 节](../commands.md#250-核对有界整数-mps-输入)取得原始文件并设置 `ORPROOF_P0033`。下面的命令直接使用[给定点和有理乘子](../../../examples/miplib/p0033-map.json)，只运行核验器和 Lean。省略 `--proposal` 和 `--replay` 时会调用 Z3 生成候选。

```powershell
$mapReceipt = Join-Path $env:TEMP ("orproof-map-" + [guid]::NewGuid().ToString() + ".json")
python -B -m frontends.symbolic_map --p0033 $env:ORPROOF_P0033 --goal recover --proposal examples/miplib/p0033-map.json --save $mapReceipt
python -B -m frontends.symbolic_map --p0033 $env:ORPROOF_P0033 --goal recover --replay $mapReceipt
python -B -m unittest tests.test_symbolic_map
```

两次输出的 `id` 应相同。`p0033` 的目标可行值为 4187，目标上界为 4755。映射回原问题时用 7276 分别减去这两个值，得到原可行费用 3089 和原下界 2521。`absolute_gap` 为 568。使用同一份乘子并将 `--goal` 改为 `optimal` 会得到 `E_GAP`。要重放不同的目标、输入或映射，需为对应任务另行生成回执。

自备未压缩文件时用 `model.mps` 替换 `--p0033 $env:ORPROOF_P0033`。`--plan` 可传入仿射映射，`--candidate` 可提供待比较的目标投影。只需要界时可在 `--proposal` 文件中只保留 `weights`，使用 `--goal bound`。具体格式见[变换与界证据](../../language/modeling.md#61-变换与界证据)。

### 2.52 按原目标选择整数分支

先按[第 2.50 节](../commands.md#250-核对有界整数-mps-输入)取得 p0033。以下命令用原始输入、根节点证据和[请求](../../../examples/miplib/p0033-branch.json)核对[整棵证明树](../../../examples/miplib/p0033-tree.json)，不启动求解器。

```powershell
$full = "examples/miplib/p0033-branch.json"
$proposal = "examples/miplib/p0033-map.json"
$history = "examples/miplib/p0033-tree.json"
python -B -m frontends.branch_bound --p0033 $env:ORPROOF_P0033 --proposal $proposal --request $full --replay $history
python -B -m unittest tests.test_branch_bound
```

预期 `required_target` 为上界 4676，最终 `original_bound` 为下界 2551，`gap` 为 538，`stop` 为 `budget_exhausted`。重放成功只说明已声明的证据成立。`met` 为假，原下界 2600 尚未证得。

**换平台后重新核验。** 上述严格重放要求 Lean 的完整版本文本一致。换到同一 Lean 发布版本和提交的其他目标平台后，用下列命令重建本机证据。保留上段的三个文件变量。原回执标识与本机[基线摘要](../../legacy/README.md#172-研究引理调用审计)分别来自独立保存的记录。目录须为新路径。

```powershell
$parent = "f70a4e4286fbb17973bce3ca00d41ed07ef150648a5346061909415bb5fbaa40"
$core = "4375106a5e9215e228730a77f8c35a9a577856e8267049179963a1f96d7c7908"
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

要让 Agent 从头选择，把请求的 `actions` 改为空数组。查看 `frontier` 中每个未完成叶节点的 `path`、`current`、`required` 与 `cuts`。向请求末尾追加动作，以前次 `--save` 保存的回执作为 `--resume` 输入。每次最多使用 `remaining_splits` 个动作。新证据不足时保留原有全域界。详见[请求字段与停止条件](../../language/modeling.md#62-整数分支请求)。

### 2.53 增量核验整数分支

按[第 2.50 节](../commands.md#250-核对有界整数-mps-输入)设置 `ORPROOF_P0033`。下面的[四条修订](../../../examples/miplib/p0033-review.jsonl)来自相同的两层分支树，依次构建基线、清零右侧乘子、修改原费用要求、加强子界取整规则。每行都提供完整乘子，无需 Z3。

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

[请求与返回字段](../../language/modeling.md#63-整数分支证据的逐次修订)说明版本和预算。[证明依赖](../../detailed-design.md#541-整数分支证明的增量核验)说明移除、失效与复用范围。

### 2.54 按权限修复分支证明

按[第 2.50 节](../commands.md#250-核对有界整数-mps-输入)设置 `ORPROOF_P0033`。运行[示例客户端](../../../examples/agent/branch.py)前选一个全新的日志路径。它通过 JSON Lines 与宿主交互，最后在另一个进程中恢复同一份日志。

```powershell
$state = Join-Path $env:TEMP ("orproof-branch-" + [guid]::NewGuid().ToString() + ".sqlite")
python -B -m examples.agent.branch --p0033 $env:ORPROOF_P0033 --state $state
if ($LASTEXITCODE) { throw "branch repair failed" }
python -B -m unittest tests.test_branch_agent
```

[宿主契约](../../../examples/miplib/p0033-policy.json)固定下界目标 2600，允许修改 `R` 的行乘子。两次切分已在初始树中用完。客户端故意提交空数组，按诊断中的维数补入[第一条已知候选](../../../examples/miplib/p0033-review.jsonl)的右侧乘子，再完整复验和撤销。六次输出的下界依次为 2521、2521、2551、2551、2521、2521。所有 `met` 均为假。最后两次的 `checkpoint` 相同。

自建客户端可用下面的命令读回当前结果。实际部署应由宿主在数据库外保管最近确认的 `checkpoint`，恢复时加上 `--expect-state` 和该值。修改契约不能续用原日志。

```powershell
$proposal = "examples/miplib/p0033-map.json"
$policy = "examples/miplib/p0033-policy.json"
'{"schema":"orproof.agent.v1","op":"inspect"}' |
    python -B -m frontends.branch_agent --p0033 $env:ORPROOF_P0033 --proposal $proposal --policy $policy --state $state
```

[宿主配置](../../language/modeling.md#64-固定契约和叶节点权限)规定任务范围。[分支修订协议](../agent.md#10-固定契约下的分支修订)说明如何读取待证目标、修改乘子、申请切分、核对预算和导出回执。

### 2.55 比较自主分支搜索

需要 Lean 和 Z3。使用[两变量整数模型](../../../examples/agent/fork.mps)、[根证据](../../../examples/agent/fork-proposal.json)和[固定策略](../../../examples/agent/fork-trial.json)演示两组在一次切分后中断，再恢复并脱离原数据库重放。运行时保管登记摘要和各份报告摘要。输出文件必须是新路径。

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

按[第 2.50 节](../commands.md#250-核对有界整数-mps-输入)准备 p0033。复用上面的函数与目录，用[另一份契约](../../../examples/agent/p0033-trial.json)从空树开始。该例验证未改善和重复乘子被拒绝时的行为。

```powershell
$base = @("--p0033", $env:ORPROOF_P0033, "--registration", "$dir/min-plan.json")
$plan = Invoke-BranchTrial register @base --policy examples/agent/p0033-trial.json --proposal examples/miplib/p0033-map.json
$base += @("--pin", $plan.pin)
$done = Invoke-BranchTrial run @base --state "$dir/min-state" --report "$dir/min.json"
$done.comparison
Invoke-BranchTrial replay @base --report "$dir/min.json" --expect-report $done.digest
python -B -m unittest tests.test_branch_trial
```

两组的规则、预算和停止原因见[选择与报告字段](../agent.md#11-自主选择分支与证明动作)。仅在两组都独立核验后解释差异。超时和后端版本可能影响新一轮候选。复核旧报告时使用登记的代码版本和原始输入。

### 2.56 从局部取等条件选择分支

先按[第 2.55 节](../commands.md#255-比较自主分支搜索)运行原对照。这里复用它的 `$dir`、两份原登记及两份完成报告。登记和报告的摘要应由宿主在生成时分别保管。下例从刚运行的可信本地文件取回摘要，不能用于判断外部文件是否被替换。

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

按[理由字段](../agent.md#12-从部分确定的坐标选择切点)查看取等证据。以 p0033 为例，首个 `choice.edit.column` 为 22，`choice.reason.analysis.rank` 为 20。核对结果时要区分“得到更强的界”和“达到所需保证”。两组对比见 `against` 中的 `original_gain` 与 `qualified`。

### 2.57 核验叶节点与坐标证明

沿用[第 2.56 节](../commands.md#256-从局部取等条件选择分支)的 `$dir`、`Get-StudyDigest` 和两份本地可信报告。以下命令用原始输入重建编辑前的叶节点，保存[独立回执](../../language/proofs.md#7-叶节点与坐标证明的对应)，再从头重放一次。保存时使用尚不存在的文件。自定义仿射方案须在两次调用中都传入原 `--plan` 文件。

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

沿用[第 2.56 节](../commands.md#256-从局部取等条件选择分支)在本机生成的登记、报告、`$dir` 和 `Get-StudyDigest`。下面先保存方法实例，再用撤销定理的清单重放。输出文件须使用新路径。自定义仿射方案须提供原 `--plan`。核验外来文件时使用独立保管的摘要。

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

两次命令均在新会话重放三组历史行为，要求 `solver_calls` 为零。`--changes` 只计算当前清单对旧实例的影响。`--replay` 同时要求保存的完整回执与重新生成的内容一致。撤销 `integer_exclusion@1` 会使两变量例的一个实例和 p0033 的两个实例失去依据。原报告仍可重放。字段解释见[方法实例与撤销](../agent.md#13-方法实例与撤销)。

若使用已解包的重放包，沿用[第 2.57 节](../commands.md#257-核验叶节点与坐标证明)的登记和报告。原两组报告使用 `baseline/<case>-result.json` 及对应的 `-digest.txt`。直接用 `--replay methods/<case>.json` 和 `--changes methods/<case>-changes.json` 检查包内的两项变更。两变量例移除第一行，p0033 以根乘子替换左侧乘子。原始 MPS 输入仍需另行提供。

### 2.59 在切分前核验严格整数界

沿用[第 2.56 节](../commands.md#256-从局部取等条件选择分支)的 `$dir`、`Get-StudyDigest`、两份登记和第三组完成报告。新组单独登记，原目录中的既有文件不变。只从本地已确认的原始文件取摘要，外部报告需要独立保管的摘要。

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

可以先用 `--steps 1` 暂停。在同一登记和数据库上用 `--resume` 及 `--expect-report` 指定前次报告与摘要，另选新的 `--report` 路径。独立重放不需要原数据库。两变量例应在根节点得到上界 13。p0033 两次排除取等都不能把旧整数界再次提高。核对[回执字段](../../language/proofs.md#8-严格整数界回执)时分别查看数学结论、求解调用和严格界核验时间。未设置 `ORPROOF_P0033` 或缺少 Z3 时，测试会跳过公开实例，不能据此确认完整对照。
