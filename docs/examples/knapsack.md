# 背包的精确算法与贪心扫描

> 写作日期：2026-12-22
>
> 范围：比较动态规划、完整搜索与贪心扫描，分别核验执行、可行性和最优性。

以下命令从仓库根目录运行。环境和工具链见[命令指南](../guides/commands.md)。

## 1. 检查决策和原始目标

[输入](../../examples/items.json)有五件物品，容量 10。候选 `[1,1,0,1,0]` 使用重量 $2+3+5=10$，价值 $3+4+8=15$。第一条命令核对点，第二条按独立契约核对最优出口。

```powershell
python -B -m frontends examples/knapsack.json --dialect orproof.problem.v1 --data examples/items.json --point examples/pack.point.json
python -B -m frontends.contract examples/knapsack.json examples/contracts/decision.json --data examples/items.json --exit examples/contracts/pack.exit.json
```

## 2. 保留契约，换一种求解方法

```powershell
python -B -m library.knapsack | ConvertFrom-Json | Select-Object status,table_exit,search_exit
```

预期 `optima_checked`。动态规划检查表项递推和回溯，分支搜索检查区域覆盖、界和剪枝。两者最优值均为 15。即使费用相等，也应独立检查各自的决策。表格更新次数和区域转移次数不能直接相除得出加速倍数。

对容量 $W$、物品数 $n$，表格更新次数为 $n(W+1)$，这里的 $W$ 表示数值。输入按二进制编码时，不能据此宣称关于输入位长的多项式时间。详见[计量记录](../legacy/p2/cost-and-dp.md)与[证明重放](../legacy/p4/knapsack-proof.md)。

## 3. 核对嵌套循环与回溯记录

[表格任务](../../examples/tasks/pack-table.json)与[递归任务](../../examples/tasks/pack.json)共用问题、数据、契约、分析和实例最优引理。表格任务还导入[回溯引理](../../library/table_lemmas.json)。程序与可编辑位置各自绑定。先核对局部义务，再按第 2 节的方法检查执行表格与分支搜索。

```powershell
$task = "examples/tasks/pack-table.json"
$file = Join-Path $env:TEMP ("orp-table-" + [guid]::NewGuid().ToString() + ".json")
$result = python -B -X utf8 -m frontends.task run $task --prove --report $file | ConvertFrom-Json
if ($LASTEXITCODE) { throw "Table verification failed" }
$result.proof.local | Select-Object status,proved,pending,without_cuts
$result.proof.local.goals | Where-Object cut | Select-Object path,kind,cut
python -B -X utf8 -m frontends.task replay $task --prove --report $file --expect $result.digest
```

本例三处循环分别遍历物品、容量和回溯行。只使用数值不变量时，26 条局部义务中有 24 条可证。再绑定回溯循环实际能到达的状态，容量保持和末尾价值断言也可证明。实例最优值为 15。两条证明均不使用这个数值。

第 2 节的专用表格核验另从执行记录提取 `backtrack.usage`，按行号从小到大记录为 `[10,8,5,5,0,0]`。程序从行 5 走到行 0，因此实际累计重量依次为 0、0、5、5、8、10。`trace_checked` 表示该序列及最终选择满足 Lean 的回溯关系。若只核对候选向量，`backtrack.status` 保持 `open`。[反例](../../tests/test_knapsack_proof.py)中程序返回正确向量却漏记已用重量，核验器拒绝该表格回执。

## 4. 检查循环模型与真实写入

[通用填表定理](../../formal/ORProof/TableLoop.lean)处理一维数组上的逐行更新。它要求递推值只由上一行有效列决定。第 $i$ 行、第 $c$ 列对应地址 $i(W+1)+c$。先读旧行，再向下一行的同一列写一次。初始行不计入写入次数。

[背包循环](../../formal/ORProof/KnapsackLoop.lean)从零表开始填表，再从最后一行倒序恢复决策。`runOptimal` 对任意自然数重量、整数价值、物品数和容量证明可行性与最优性。它不要求调用者提供满足递推的表或正确的回溯序列。重量为零、负价值和价值相同的选择均在定义域内，平局时跳过当前物品。

```powershell
$result = python -B -X utf8 -m library.knapsack | ConvertFrom-Json
if ($LASTEXITCODE) { throw "Knapsack verification failed" }
$result.table_proof.loop_model
python -B -X utf8 -m unittest tests.test_knapsack_proof
```

本例应显示 `cells=66`、`updates=55`、`choices=5`、`accumulators=6`。`loopAgreement` 将表项、选择和累计重量逐项与循环结果核对。`writesOK` 核对每次写入的地址与值，即使两次写入的值相同，交换地址也会失败。还可查看[反例与第二种递推](../../tests/test_knapsack_proof.py)。

`writes_source` 和 `usage_source` 各自记录核验输入的来源。`supplied` 表示显式传入，独立比较命令从重放的执行记录提取。直接调用 `verify_table` 而未提供相应记录时，核验器按表或决策推算，标为 `derived`，不能据此证明真实执行顺序。`scope=lean_definition` 只涵盖 Lean 中的循环。`program_refinement=open` 保留原程序到该定义的翻译与执行对应问题，第 3 节的两个局部目标仍开放。

## 5. 核对从程序提取的全输入定理

执行第 4 节的命令后，继续检查程序证明。命令退出码只反映当前实例的两种算法是否都完成核验。

```powershell
$proof = $result.structured_program
if ($proof.status -ne "proved" -or $proof.scope -ne "structured_semantics") {
    throw "Missing proof for the extracted program"
}
$proof | Select-Object blocks,theorem,extraction,runtime_refinement
$proof.target_source
```

本例从带类型的控制流提取 28 个块，保留三处循环中的检查和赋值。`Extracted.agreement` 证明生成的程序与[参考程序](../../formal/ORProof/TableProgram.lean)定义相等。`Extracted.optimal` 复用[全输入定理](../../formal/ORProof/TableCorrect.lean)，对任意物品数、容量、非负整数重量和整数价值，证明该结构化程序从初态正常返回、选取满足容量、累计重量正确、价值等于表尾且全局最优。

[平局反例](../../tests/test_knapsack_proof.py)只将回溯的严格小于改成小于等于。在一件重量为 1、价值为 2、容量为 1 的实例上，程序仍选中该物品，两种算法都能证明最优值 2。若换成重量为 2、容量为 1，错误分支会在两行价值同为零时尝试装入超重物品。前一个实例的 `status=optima_checked` 仍然有效，`structured_program.status=open` 不允许沿用原来的全输入定理。

`extraction=trusted_python` 保留控制流提取的信任假设，`runtime_refinement=open` 表示尚未证明实际解释器的每次运行都实现此语义。阶段计费和资源限制另审。第 3 节的两条加强命题依赖第 7 节的循环头证明。完整报告重放还比较所有声明，单独传入证书时重新构造报告。

## 6. 从提交的源文独立核对定理

`--require-source-proof` 开启源文核验。`--export-source-proof` 同时要求该核验通过，并将证明写入一个尚不存在的 `.lean` 文件。报告和导出文件会包含完整表格程序和注释，限于允许保留原文的输入。下例在仓库根目录运行，使用固定工具链和公开示例。

```powershell
$work = New-Item -ItemType Directory -Path (Join-Path ([IO.Path]::GetTempPath()) ([guid]::NewGuid().ToString()))
$proof = Join-Path $work.FullName "Check.lean"
$inputPath = (Resolve-Path "examples/program/knapsack_dp.orp").Path
$raw = [IO.File]::ReadAllText($inputPath).Replace("`r`n","`n")
[IO.File]::WriteAllText((Join-Path $work.FullName "submitted.orp"), $raw, [Text.UTF8Encoding]::new($false))
$report = python -B -X utf8 -m library.knapsack --table $inputPath --export-source-proof $proof | ConvertFrom-Json
if ($LASTEXITCODE) { throw "Source proof failed" }
$report.structured_program.source_check | Select-Object status,scope,theorem,runtime_refinement
Push-Location formal
try {
    lake build ORProof.TableSource ORProof.TableCorrect ORProof.Audit
    if ($LASTEXITCODE) { throw "Build failed" }
    lake env lean $proof
    if ($LASTEXITCODE) { throw "Independent check failed" }
} finally {
    Pop-Location
}
```

独立复核者从受信来源取得 `submitted.orp`，使用 UTF-8 无 BOM 和 LF，将它放在导出的证明旁边。向 Lean 传递含目录的路径。例如在独立复核包的 `lean` 目录用 `lake env lean ./Check.lean`，省略 `./` 会使 `include_str` 无法定位父目录。Lean 直接读入这份文件，`FileCheck.same` 比较整份文本，`FileCheck.optimal` 核验由该文本解释出的数学程序。只替换源文中的回溯比较符后重跑最后的 Lean 命令，原证明应失败。重新生成报告时，使用 `--require-source-proof --replay` 并跟上原报告路径。

[识别规则](../language/proofs.md#13-从源文核对数学语义)允许一致地重命名局部变量。识别时忽略空行和从第 1 列开始的整行注释。已导出的证明仍然绑定这些字符。使用不同缩进、额外括号或其他算法结构时，即使程序能运行，当前规则也可能无法识别。

## 7. 为什么回溯时可以选取物品

比较相邻两行得到更大的价值时，为什么确定物品装得下？仅知道已经装入的重量没有超过容量，仍然允许一张填写错误的表。若物品过重，正确递推必须沿用上一行的价值。因此严格增加意味着剩余容量足够。

[循环头定理](../../formal/ORProof/TableCut.lean)从填表和初始化出发，证明每次回到循环头时，表格满足递推，已选物品与累计重量一致。用它可以证明 `preserve` 中的容量约束。退出时，剩余行数为零，据此证明 `assertion` 中的价值总和等于最后一格。

检查第 3 节的报告时，`proof.local.without_cuts` 应显示 24 条已证、2 条未证。`proof.local.goals` 中带 `cut` 的两条命题增加了 `Reached` 前提，`without_cut` 保存原命题和原状态。`proof.local.cutpoints[0]` 提供程序绑定、模块源文、摘要和公理审查结果。`local_only` 只覆盖列出的条件命题。

[反例测试](../../tests/test_loop_frames.py)将填表时增加物品价值改为减去价值。回溯处的两条原命题没有改变，旧程序的证明仍须失效。撤回引理、伪造定理名或漏审循环头对应声明也不能通过。

## 8. 执行正确的程序也可能给出次优解

[贪心扫描](../../examples/program/pack_scan.orp)按输入顺序装入能放下的物品。前 3 件的重量合计 9，价值为 12。容量为 10，剩余空间放不下第 4 件。选择第 1、2、4 件可以得到 15。两份任务使用相同的最优契约。

Table 8-1-1. 同一实例的执行与保证。

| 任务 | 事件 | 执行证明 | 算法保证 | 实例最优契约 |
| --- | --- | --- | --- | --- |
| [表格](../../examples/tasks/pack-table.json) | 370 | 通过 | 全局最优 | 成立，价值 15 |
| [扫描](../../examples/tasks/pack-scan.json) | 24 | 通过 | 可行且重量一致 | 被反驳，价值 12 |

```powershell
foreach ($name in @("pack-table", "pack-scan")) {
    $task = "examples/tasks/$name.json"
    $file = Join-Path $env:TEMP ("orp-run-" + [guid]::NewGuid().ToString() + ".json")
    $r = python -B -X utf8 -m frontends.task run $task --require-trace-proof --report $file | ConvertFrom-Json
    if ($LASTEXITCODE) { throw "Execution proof failed" }
    $r.proof | Select-Object status,objective,optimum
    $r.proof.structured_trace | Select-Object status,event_count,guarantee,source_binding
    $again = python -B -X utf8 -m frontends.task replay $task --report $file --expect $r.digest | ConvertFrom-Json
    if ($LASTEXITCODE -or $again.digest -ne $r.digest) { throw "Replay failed" }
}
```

[扫描定理](../../formal/ORProof/Scan.lean)证明每次到达循环头时，已处理的前缀取值为 0 或 1，后缀全零，累计重量正好等于前缀重量且不超过容量。循环每次前进一件。该证明允许零重量和负收益，没有给出近似比。扫描程序的原文解析仍由 Python 负责。详见[执行证明范围](../language/proofs.md#14-执行事件与求解保证)。

若只要求任意长度输入都返回可行解，可以给同一源程序绑定[可行性任务](../../examples/program/obligations/scan.json)。[单次扫描证明](../guides/commands.md#2654-核验任意长度向量的单次扫描)从累计重量不变量出发，核对当前物品的决策与重量增量。每项最多 4 步，初始化、最后一次循环判断、断言和返回共 6 步。上表的五项输入选中三项，实际为 $6+3\times5+3=24$ 步，低于 26 步的上界。原最优性合同的反例继续保留。

## 9. 删去最优动作之后

[两件物品](../../examples/tasks/pick-items.json)都重 1，价值分别为 1 和 2，容量为 1。[原程序](../../examples/program/pack_pick.orp)优先选择价值高的物品。[固定选择器](../../examples/tasks/pick-fixed.json)返回价值 2。[改为检查所有合法动作](../../examples/tasks/pick-all.json)后，第一件物品也是合法选择，价值只有 1。默认执行成功无法证明所有路径都最优。

[永久删除第二件](../../examples/tasks/pick-delete.json)后，程序仍能返回可行解，但原问题的最优值仍为 2，最优性被反驳。[删除全部动作](../../examples/tasks/pick-empty.json)后出现 `E_NO_ACTION`，没有输出点，动作存在性仍待证明。按[对照命令](../guides/commands.md#265-重放三类算法修改)查看 `both`、`any`、`delete` 和 `empty` 四组证据。

## 10. 预算不足时能保证什么

[限额任务](../../examples/tasks/pack-pause.json)使用原来的五件物品和分支程序，允许在 100 步内主动暂停。第 95 步已经选出第 1、2、4 件，总重 10，价值 15。三个剩余区域的上界为 27、26、17。取这些界和当前价值的最大值，得到原问题的上界 27。因此本次可签发 $15\leq\mathrm{OPT}\leq27$。即使完整求解曾得到 15，也不把那次最优性证明带入这里。

[边界测试](../../tests/test_queue.py)还把预算降到 5 步。尚未产生解，原区域还在队列中，只得到 $\mathrm{OPT}\leq30$。若再减一步，程序连暂停指令都未能执行，核验器拒绝签发证明。按[核对命令](../guides/commands.md#266-核对限额搜索)可以重放这组测试。

### 10.1 为什么还要检查已经删除的区域

第一次切分后，选取第 1 件物品的区域含有价值 15 的解。若把它的上界从 30 改成 14，由于当时还没有当前解，程序仍可以沿相同路径走到相同终态。另一个反例把第一次访问的解从价值 12 记为 13。这个数字可以当上界，却不能当作已经取得的收益。后来价值 15 的解会覆盖该错误。两例均能通过终态枚举和队列重放，分别在[区域价格与单点见证核验](../language/proofs.md#161-任意成功轨迹的保持定理)失败。

## 11. 区间证明如何避免枚举全部赋值

[新任务](../../examples/tasks/pack-interval.json)保留原背包模型和深度优先程序。[二十件物品](../../examples/tasks/twenty-items.json)都重 1，价值从 20 递减到 1，容量是 19。全部选取的价值是 210，但超重。删去第 20 件后价值为 209。任何可行解至少舍弃一件，损失至少为 1。

程序在 250 步预算中执行了 178 步。20 次切分得到 40 个孩子，加上根共有 41 个区域。程序排除全选分支，访问一个可行单点后，剩余 19 个区域的价值上界都无法改进当前解。

[核验命令](../guides/commands.md#268-核对大域区间证明)通过 Lean 的区间运算和队列保持定理证明最优性。上述人工推理只供交叉核对。这个实例有利于当前分支顺序，不能据此推断同规模任意背包都只需访问一个单点。

## 12. 同一预算下调整暂停阈值

[原任务](../../examples/tasks/pack-95.json)与[调整后的任务](../../examples/tasks/pack-95-tight.json)共用模型、物品、分析、引理库及[95 步契约](../../examples/contracts/search-95.json)。根据[阈值定理](../language/proofs.md#163-从预算保证反推分支策略)，将 `q_left < 10` 改为 `q_left < 9`，其余程序文本相同。

Table 12-1. 两份任务的暂停结论。

| 阈值 | 已用步数 | 剩余步数 | 当前可行值 | 全局上界 |
| --- | --- | --- | --- | --- |
| 10 | 87 | 8 | 12 | 27 |
| 9 | 95 | 0 | 15 | 27 |

原程序在第 86 步检查时还剩 9 步，随后用 1 步暂停。调整后继续分支，在第 91 步访问价值为 15 的单点，第 95 步合法暂停。最优性仍为 `open`。这个输入体现了更充分利用预算的一种收益，不能推出每个实例都会改善。改为阈值 8 会失去全输入退出保证。

按[重放指南](../guides/commands.md#269-重放同预算策略对照)复核。该对照由开发者选择输入并应用已证阈值，不计作 Agent 自主发现或未见任务验收。

## 13. 两种精确算法怎样核对同一个最优值

[五项输入](../../examples/items.json)的容量是 10。两份程序都返回 $[1,1,0,1,0]$，重量为 $2+3+5=10$，收益为 $3+4+8=15$。仅有这两份答案还不能排除收益更高的解。

Table 13-1. 对同一见证的两份证明。

| 程序 | 全域界从何而来 | 本次核对 |
| --- | --- | --- |
| [分支搜索](../../examples/program/boxes.orp) | 每次分支覆盖父区域，排除和剪枝保留有效界 | 49 次区域操作后前沿为空，归一化费用为 $-15$ |
| [动态规划](../../examples/program/knapsack_dp.orp) | 每一行考虑取与不取两类决策，回溯达到末格值 | 表格末格为 15，按逆序恢复的向量达到该值 |

取两个重量和收益都为 1 的物品，容量为 1。把分支轴从第一个自由坐标改为最后一个，搜索给出 $[0,1]$，表格给出 $[1,0]$。双方都以 1 为全域上界。[联合核验](../guides/commands.md#2658-对照两种精确算法)按各自的执行规则验证见证，允许并列最优解不同。

**为什么要检查未走到的分支。** 搜索中有一条 `q_bounded and q_left < 10`。精确决策模式下，第一项恒假。把 10 改为 11，运行见证可以完全相同。若只替换提交的源文，沿用旧指令，`searchRaw` 将失败。若把最大化改成最小化，保留同一组程序和数据，`decisionMeaning` 无法成立。[拒绝测试](../../tests/test_exact_comparison.py)分别核对这两类错误。

**程序能读到证明时钟吗？** [直接执行测试](../../tests/test_queue_exec.py)取重量 $[1,2]$、收益 $[2,3]$、容量 2。将提前停止条件换成 `0 < q_left`，并将 `q_left` 加进下降量、聚焦下标和切分轴。这份程序已不符合原策略模板。无步数限制时，四处都应读到零。Lean 内核从源文计算出 56 步，逐项与宿主记录相同，返回 $[0,1]$。时钟取 999 时结果不变，取 55 时没有结果。这次计算只核对一个输入。

这 5 件物品的重量是 2、3、4、5、9。容量从 0 到 10，共写 55 个单元。逐行满足重量条件的单元数分别为 9、8、7、6、2，共执行 32 次候选更新。回溯选入 3 件，连同填表共更新向量 58 次。将这些数代入[分阶段公式](../language/proofs.md#166-表格程序的执行成本)，得到 $4+329+33+4=370$ 步。将重量全部改为零、收益全部改为一，候选更新增加 23 次，选入增加 2 件，恰好达到 395 步。

本例的全输入证明针对自然数重量、整数收益、二元决策和单个容量约束。负收益、零重量与空输入均在定义域内。实例的 360 步和 370 步不能用来比较两种算法的一般运行时间。

Table 13-2. 整换求解程序时的局部核验成本。

| 核对项 | 分支搜索 | 动态规划 |
| --- | ---: | ---: |
| 编译产生的义务 | 49 | 63 |
| 重新核验的局部命题 | 21 | 26 |
| 从另一程序复用的局部证明 | 0 | 0 |
| 提交核验的声明次数 | 36 | 73 |
| 失败批次 | 0 | 1 |
| 成功批次中的不同声明数 | 36 | 47 |

搜索侧核对 15 条条件规则和 21 条局部命题。表格侧最初提交 26 条，两个条件缺证，整批未采用。独立重验其中 24 条后，引入回溯循环的条件，再提交 23 条相关声明。共计 $26+24+23=73$ 次。这里统计提交量，无法据此推算核验耗时。

在[整换报告](../guides/commands.md#2658-对照两种精确算法)中，49 条原义务均已退出。两侧的局部命题分别关联 15 和 20 条编译义务。一个义务可能关联多个分支条件，也可能没有局部命题。全域上界、恢复、运行和成本另有证明，不能把 21 或 26 直接当作已验收的义务数。

### 13.1 为什么局部收益 10 和全局收益 15 都正确

沿用本节的物品和容量，改用[局优契约](../../examples/search/hamming.json)。从空背包出发，每次仅改变一件物品的取舍。扫描一轮要检查十个动作，包括给某个坐标赋原值。第一轮选择重量 9、收益 10 的最后一件。再加任一其他物品都会超重，单独拿掉这件又会降低收益。第二轮结束时已证局优。

若允许同时改变四个坐标，$[1,1,0,1,0]$ 的总重量为 10，收益为 15。[反例](../../tests/test_hamming_descent.py)用 Lean 核对较远点的可行性、距离和两边的原目标。把半径一的证书交给半径四的契约会被拒绝。

[修改动作表](../guides/commands.md#2182-核对单坐标局部改进)禁止放入最后一件后，前两次提交改为选第四件和第三件，得到收益 13。每一轮都要重新确认中心。首轮删掉收益最高的候选，反而使最后的收益更高。第 19.1 节的[单轮比较](../language/proofs.md#191-邻域修改与同一中心的剩余义务)没有给出跨轮保证。

## 14. 冻结核验器后更换程序

[滚动数组程序](../../examples/p7/rolling/rolling.orp)只存一行最优值，另存每个物品与容量对应的取舍记录。后者仍占 $n(W+1)$ 个位置。沿用[表格任务](../../examples/tasks/pack-table.json)的问题、契约、分析与引理库。将容量顺序放入允许修改的过程 `Column`。原版返回 $W-j$，修订版返回 $j$。两者都满足过程的范围约束 $0\leq c\leq W$。

**为什么合法的遍历顺序仍会给出错误答案？** 对[两件物品](../../examples/p7/rolling/pair.json)，容量为 2，重量分别为 1 和 2，收益分别为 2 和 3。正序处理第一件时，先把容量 1 的值写为 2，再从同一行读取这个 2，把容量 2 的值写成 4。物品只能用一次，回溯只能取回价值 2。选择第二件即可得到 3。

Table 14-1. 同一任务内只修改遍历顺序的结果。

| 任务与修订 | 倒序的价值和步数 | 正序的价值和步数 | 实例最优性 |
| --- | --- | --- | --- |
| [五件物品](../../examples/p7/rolling/five-task.json)与[修订](../../examples/p7/rolling/five-forward.json) | 15，420 步 | 15，409 步 | 两版均为 `proved`，只看此例会漏掉错误 |
| [两件物品](../../examples/p7/rolling/pair-task.json)与[修订](../../examples/p7/rolling/pair-forward.json) | 3，66 步 | 2，65 步 | 倒序为 `proved`，正序为 `refuted` |

按[命令指南](../guides/commands.md)独立核对当前源码清单，将核对过的摘要设为环境变量 `ORPROOF_BASELINE`。以下命令从仓库根目录执行。将两次输出的摘要分别保存在 `FIVE_DIGEST` 和 `PAIR_DIGEST`，再用相同输入和各自的摘要重放。

```sh
d=examples/p7/rolling
out=$(mktemp -d .tools/rolling.XXXXXX)
(
set -e
for name in five pair; do
  python -B -m frontends.stack_machine run "$d/$name-task.json" \
    --candidate "$d/$name-forward.json" --baseline "${ORPROOF_BASELINE:?}" \
    --report "${out:?}/$name.json"
done
)
```

```sh
python -B -m frontends.stack_machine replay "$d/five-task.json" \
  --candidate "$d/five-forward.json" --baseline "${ORPROOF_BASELINE:?}" \
  --report "${out:?}/five.json" --expect "${FIVE_DIGEST:?}"
python -B -m frontends.stack_machine replay "$d/pair-task.json" \
  --candidate "$d/pair-forward.json" --baseline "${ORPROOF_BASELINE:?}" \
  --report "${out:?}/pair.json" --expect "${PAIR_DIGEST:?}"
```

把五件物品的修订传给两件物品的任务，应在 `/change/task` 收到 `E_SCOPE`。单独用 `frontends.task run` 对两件物品的任务指定 `--require-trace-proof`，当前[专用轨迹入口](../../library/pack_trace.py)返回 `E_REFINEMENT`。[定型栈入口](../../frontends/stack_machine.py)核对四次带类型执行和各自的实例结论，仍信任宿主解析和控制流翻译。

两组任务的修订各有 25 条局部目标可复用，1 条发生变化，1 条仍待证明。最初只给出剩余容量非负，回溯下标和容量保持均待证。加入 `room <= capacity` 后下标义务关闭。剩下的局部义务要求由取舍标记为 1 推出 `w[t] <= room`。即使关闭这条局部义务，仍要证明递推和恢复满足原契约。

**程序族证明需要什么？** 设 $D_i(c)$ 是前 $i$ 件物品在容量 $c$ 下的最优值。倒序处理第 $i+1$ 件、即将更新 $c$ 时，必须证明大于 $c$ 的列已是 $D_{i+1}$，其余列仍是 $D_i$。可取时，读取的列 $c-w_i\leq c$ 还未覆盖。重量为零时也要先读后写。还须证明每个取舍标记都有相应的可行前驱，回溯能恢复到达表值的解。下面分别核对数学模型和编译出的定型栈程序。

### 14.1 倒序更新和标记恢复的数学证明

[原地更新规则](../language/proofs.md#223-什么时候可以原地覆盖上一行)已用于[滚动数组数学模型](../../library/p7/InPlace.lean)。对任意物品数、自然数容量和重量、整数收益，`Selection.predecessor` 证明标记地址在界内，且选中标记蕴含该物品装得下。`Selection.packedOptimal` 证明只在严格改进时写入值和标记，按标记回溯所得解可行、达到最后一个工作行的目标值且全局最优。

```sh
python -B -m unittest tests.test_p7_in_place
```

预期 4 项通过。测试审核 30 个 Lean 声明。将遍历方向改反、丢弃标记、排除恰好装满、错移地址或写错恢复决策，均须使相应声明无法核验。[定型栈写回](../language/proofs.md#224-数值和标记怎样一起写回)另拒绝多计写入、标记地址漏掉行偏移、跳错后继块和把地址乘法改成加法。

另从空输入到三件物品，每件有五种重量与收益组合，容量从 0 到 3。共 $4(1+5+25+125)=624$ 组。对每组穷举二元决策，同值时优先排除下标较大的物品，逐个比较原程序的决策向量。

数学模型的取舍标记是布尔值。`Selection.restore_eq` 把从后向前写入的尾递归恢复过程与递归定义对应，未处理的前缀须为空，已处理的后缀保持不变。`Selection.restoreOptimal` 证明从空向量开始不会因容量不足而中断，返回值仍为最优解。

### 14.2 定型栈程序的全输入保证

**结论。** [程序绑定](../../library/p7/RollingBind.lean)中的 `verified` 固定当前定型栈过程列表，对任意物品数 $n$、容量 $W$、自然数重量和整数收益给出唯一通过检查的执行报告。返回向量长度为 $n$，每个分量为 0 或 1，总重量不超过 $W$，总收益不小于任一可行向量。改动程序后需重验过程列表。

1. [填表证明](../../library/p7/RollingStep.lean)从入口开始，核对块 0 至 13 和列号过程。块 8 先判断重量，装不下时直接到块 12。否则计算候选值，仅在严格改进时进入块 11。块 6 每次核对列号范围和剩余步数。内层退出时保留外层度量。
2. [恢复证明](../../library/p7/RollingRecover.lean)从块 14 开始，初始化决策向量、容量和计数器。块 17 核对四条不变量。块 19 读取刚才证明过的标记，块 20 在选中时同时写决策并扣减容量。块 22 返回向量。存在性由实际执行路径构造，唯一性由确定性机器的完整执行定理得到。
3. [核对程序和执行](../../tests/test_p7_rolling_program.py)时，先由 Lean 解码带类型程序键和原始实例，再与宿主编码对照。另核对具体输入的向量长度、顺序和符号，以及宿主返回的所有事件、决策和计数。两件和五件物品各有 66 和 420 条事件。

**指令数。** 设 $T$ 为完整报告的事件数。每列包含循环测试、调用和返回、取舍及递增，共 5 至 8 步。每件另有外层测试、列计数器初始化、内层退出及物品递增，共 4 步。恢复每件用 4 至 5 步。其余初始化、退出和返回共 10 步。因此

$$
n\bigl(5(W+1)+8\bigr)+10 \le T \le n\bigl(8(W+1)+9\bigr)+10.
$$

容量按数值计。工作行有 $W+1$ 格，标记区仍有 $n(W+1)$ 格。指令数不衡量真实内存、位运算成本或执行时间。

```sh
python -B -m unittest -v tests.test_p7_rolling_program
```

预期 6 项通过。每个完整正例审计 108 个 Lean 声明。`contract` 直接使用解码后的过程列表，展开二元决策、可行性、收益上界和指令范围。把程序改名为 `Carry` 后仍用同一份证明，空输入为 10 步。容量为零、单件零重量且收益为正时，实际为 27 步，达到上界。另取 0 至 4 件物品、5 种重量与收益组合、容量从 0 到 4，共 3,905 组输入。逐组穷举所有二元向量，比较决策、计数和事件长度。

**结论边界。** 倒序改正序，五件物品上的答案相同，写回块和该次执行仍通过，列号过程与原族定理的绑定失败。改变装满条件、并列规则、标记地址、下降度量或容量恢复时，旧证明也不能沿用。只改计数或替换原始输入会使对应的实例检查失败。[程序族入口](../guides/commands.md#26511-逐版重建程序族证明图)把全输入定理接到同一修订的五个顶层义务。原[实例入口](../../frontends/stack_machine.py)和局部保持义务仍分别判定。[当前入口](../language/proofs.md#227-从原始契约生成全输入最优性命题)在这 108 条声明之外还核对两条从原问题重建最优性结论的声明。源文解析、类型控制流提取、原文解释器和宿主解释器的全输入对应仍待复核。

### 14.3 为什么恢复时不会扣成负数

[滚动程序](../../examples/p7/rolling/rolling.orp)把取舍记录在一维数组 `take`。设 $W$ 是容量上限。每行有 $W+1$ 格。对任意物品行 $i$ 和合法容量 $c$，恢复时只需要下面一个方向。

$$
\mathrm{take}[i(W+1)+c]=1 \implies w_i\le c.
$$

初值全为零。写入 1 的分支先检查重量，再比较收益。用[标记引理](../language/proofs.md#2217-从读到的标记推回写入条件)核对每次写入和每条循环回边后，恢复循环读到 1，就能推出本次扣减后容量仍非负。读取重量的行下标和标记所在地址另有边界证明。

[对照运行](../guides/commands.md#26518-检查跨循环的标记读取)中，不加强不变量时有 26 条局部蕴含已证，缺少上述关系。加入标记条件后，原版和改列序版均证出 27 条，修改后复用 26 条，重验列号过程的出口契约。按正序处理仍可能重复利用同一件物品的收益。这一错误由整族定理和[两件物品](../../examples/p7/rolling/pair.json)的实例对照分别检查。
