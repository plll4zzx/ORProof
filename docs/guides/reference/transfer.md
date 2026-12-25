# 跨领域迁移复核

> 写作日期：2026-12-25
>
> 范围：从仓库根目录运行，按相应版本核对环境和输入。返回[原索引](../agent.md)。

### 17.1 冻结后运行公开对照

在仓库根目录用 Bash 执行。首次冻结时由评估者另存计划摘要、版本、输入权限和接触史。复验须与独立保留的摘要比较。环境或受试源码变化时，重新登记候选。以下变量 `work` 在后续命令中沿用。

```bash
work=$(mktemp -d .tools/m4-review.XXXXXXXX)
transfer() { python -B -m tests.p7.m4_transfer "$@"; }
plan=$(transfer)
printf '%s\n' "$plan" > "$work/plan"
public=$(transfer --plan "$plan")
transfer --plan "$plan" --batch "$public" --output "$work/public"
read -r receipt
transfer --plan "$plan" --batch "$public" --output "$work/repeated" \
  --replay "$work/public/report.json" --expect "$receipt"
```

将首次运行末行的 `receipt` 值交给 `read`。每次都用新目录。[统一入口](../../../tests/p7/m4_transfer.py)逐题执行原程序、仅调参和允许结构修改三组。同一个模型使用相同的保证、方法库、可见信息、每组 64 次规则尝试、100000 燃料、120 秒、一个 Lean 线程和 4 GiB 采样阈值。计时范围为子进程生成到核验结束，不含外层收件与去重。采样无法提供内核硬限制。

`intake.json` 保留输入次序及拒绝原因。分组文件记录每次运行，`report.json` 汇总证明与资源观测。每组证明数的分母均为 `tasks`。只有前两组均为 `open` 且结构组为 `proved` 才列入 `structure_only`。三个组都由同一个 Lean 入口核验。重放比较全部确定性证据，独立保留计时和采样。缺失、污染、超时、无法核验或结构组未证时退出码为 2。进程意外终止时只保留已落盘的记录，缺失终报不能通过。

### 17.2 生成内部留出对照

[样本生成器](../../../tests/p7/m4_sample.py)在核对计划摘要后抽种子，先保存种子，再生成 3、4、5 个二元变量的环形需求约束。每档一个实例，不按结果筛选。由 `draw.json` 取出种子可在新目录用 `--seed` 重建。

```bash
python -B -m tests.p7.m4_sample --plan "$plan" --output "$work/draw"
files=("$work/draw/task3.json" "$work/draw/task4.json" "$work/draw/task5.json")
batch=$(transfer --plan "$plan" --tasks "${files[@]}")
transfer --plan "$plan" --batch "$batch" --tasks "${files[@]}" --output "$work/sample"
read -r receipt
transfer --plan "$plan" --batch "$batch" --tasks "${files[@]}" \
  --output "$work/replay" --replay "$work/sample/report.json" --expect "$receipt"
```

**复现四组扩样。** 用[迁移台账](../../development-status.md#17-m4-跨领域迁移台账)的四个种子按登记顺序重建。以下命令在新的 `work` 目录中执行，沿用上面的函数和计划变量。初次运行末行的回执对应本批次，不能换用三例试跑的摘要。

```bash
files=()
for seed in 4063728b4974c3538d5a85965ed5be3a 241cfbaa05fe39cc11dd501a9afac3af \
            6eda9670b282442cadca2575f83646c8 26f416cbdb4fa1601b8294ec7fd454fb
do
  python -B -m tests.p7.m4_sample --plan "$plan" --output "$work/$seed" --seed "$seed"
  files+=("$work/$seed/task3.json" "$work/$seed/task4.json" "$work/$seed/task5.json")
done
batch=$(transfer --plan "$plan" --tasks "${files[@]}")
transfer --plan "$plan" --batch "$batch" --tasks "${files[@]}" --output "$work/series"
read -r receipt
transfer --plan "$plan" --batch "$batch" --tasks "${files[@]}" \
  --replay "$work/series/report.json" --expect "$receipt" --output "$work/series-repeat"
```

### 17.3 接收外部候选

独立评估者在冻结后选题，记录时间、参与者、全部接触与尝试，独立保留计划、批次摘要和原始字节。将上节的文件数组换为评估者按登记次序提供的路径，省略生成步骤。不要提供答案、算法模板或引理提示。输入仅含 `model` 和 `ratio`，参见[示例](../../../examples/p7/m4/B05.json)。当前限固定决策整数最小化，最多六个变量、64 个点、每份文件 64 KiB。其他输入仍登记为未解决。

筛查涵盖五个公开模型、三道 M3 对照题及同批先前输入，忽略名称、行列顺序、费用、比率与约束的等比例改写。可能误拒相同约束的新目标，也无法识别所有等价重构。跨批接触、题目来源、保密边界与选题先后由独立评估者另行核对。外部输入始终标为 `unattested`。批次摘要本身不能证明独立性。

### 17.4 在 Lean 中复核破坏性决策

沿用第 17.1 节在仓库根目录创建的相对路径 `work`。以下命令只从公开文件提取模型，调用已有 Lean 定义。按文件中变量顺序检查漏访、超期、机器冲突、工序逆序、不开设就发货、漏收固定费及共同前缀不一致。集合覆盖另给一个可行费用 4，足以否定费用 10 的两倍保证。

```bash
proof="$work/Counterexamples.lean"
python -B - <<'PY' > "$proof"
from tests.p7.m4_transfer import CASES, PUBLIC, load
from formal.semantics import _literal
import json
print("import ORProof.Gap\nopen ORProof ORProof.Semantics")
for case in CASES:
    raw = json.dumps(load(PUBLIC/(case+".json"))["model"])
    print(f"def {case} : Task := readTask {_literal(raw)}")
PY
cat >> "$proof" <<'LEAN'
theorem rejected :
    safe B07 [1,0,0,0] = false ∧ safe B07 [0,0,0,1] = false ∧
    safe B08 [1,0,0,1] = false ∧ safe B08 [0,1,1,0] = false ∧
    safe B05 [0,0,2] = false ∧ cost B05 [1,0,2] = 7 ∧
    safe B09 [0,1,1,1] = false := by decide +kernel
theorem noDouble : ¬ Gap.Ratio B06 [0,0,0,1] 2 1 := by
  intro ratio
  have alt : Possible B06 [1,0,1,0] :=
    witness _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have bad := (ratio.2.2.2.2 _ alt.2).2
  exact (by decide +kernel :
    ¬ (1 : Int) * cost B06 [0,0,0,1] ≤ 2 * cost B06 [1,0,1,0]) bad
run_cmd ORProof.audit `rejected
run_cmd ORProof.audit `noDouble
LEAN
(cd formal && lake env lean "../$proof")
```

预期退出码为 0，审计输出含 `rejected` 和 `noDouble`。这些反例针对当前线性模型，模型中的路线列、作业开始时间和情景信息仍需从独立原始输入核对。

### 17.5 把领域决策和回溯结果带回原契约

在仓库根目录使用第 17.1 节的可信环境。新加入的 [Lean 声明](../../../library/p7/DomainTransfer.lean)和[实验入口](../../../tests/p7/m4_domains.py)改变了实验摘要。保留旧版记录，独立核对本版摘要再运行。命令使用 Bash，输出目录须为新路径。

```bash
work=$(mktemp -d .tools/m4-domain.XXXXXXXX)
plan=$(python -B -m tests.p7.m4_transfer)
printf '%s\n' "$plan"
python -B -m tests.p7.m4_domains --plan "$plan" --output "$work/first"
read -r receipt
python -B -m tests.p7.m4_domains --plan "$plan" --output "$work/replay" \
  --replay "$work/first/report.json" --expect "$receipt"
cmp "$work/first/Transfer.lean" "$work/replay/Transfer.lean"
python -B -m unittest tests.test_p7_m4_domains
```

将第一轮末行的 `receipt` 值交给 `read`。检查 `comparison/report.json` 中每题三个组的输入、生成程序、未证分支与资源观测。再看顶层 `report.json` 的选中点、费用、证明源码摘要及传递公理。重放会重建全部对照和领域定理，计时及采样单独保留。公理检查和声明范围由原 Lean 后端核对。

**复核顺序。** 先看 `Transfer.roles` 与各题的 `Recovery`，确认变量顺序、单位、双向可行性、费用与恢复点。再看 `Facility.globalCost`、`Routing.noMissedColumn`、`Cover.rounded` 与 `Shop.representations`。最后核对 `DP.knapsack`、`DP.stock`、`DP.continuationOptimal` 和 `DP.realized`，区分最优路径、所有状态的最优续策和每个可行点的回溯。各名称使用 `Transfer` 命名空间。

**拒绝对照。** [破坏性测试](../../../tests/test_p7_m4_domains.py)在内存中分别修改原时间窗、返回点、固定费、列池、日历、对偶价格、共同前缀与状态转移。每次都要看到相应声明在 Lean 中失败。将目标改成两倍保证会在装配时拒绝，因为本组只登记比率 1。此处实验仅覆盖表内公开输入，完整任务来源与独立性须按第 17.3 节另验。

### 17.6 重放七类符号迁移

先按[换机指南](../commands.md#11-在新电脑恢复工作区)准备 Python、Lean 和 `formal/bridge` 的 Mathlib 缓存。以下命令在仓库根目录运行。每轮使用新目录，第一次成功后把回执作为第二次的预期值。

```bash
set -e
work=$(mktemp -d .tools/m4-extension.XXXXXXXX)
plan=$(python -B -m tests.p7.m4_extensions)
printf '%s\n' "$work" "$plan"
receipt=$(python -B -m tests.p7.m4_extensions --plan "$plan" --output "$work/first")
printf '%s\n' "$receipt"
python -B -m tests.p7.m4_extensions --plan "$plan" --output "$work/replay" --expect "$receipt"
cmp "$work/first/Proof.lean" "$work/replay/Proof.lean"
cmp "$work/first/report.json" "$work/replay/report.json"
python -B -m unittest tests.test_p7_m4_extensions
```

先看 `plan.json` 的源码与目标摘要，再看 `Search.lean` 的备选顺序及 `Search.log` 中的 `PICK`。例如比较 `direct` 与 `revisedLaw`，检查概率改变后的首阶段选择。在 `Proof.lean` 中核对 `choose_dispatch` 的参数，未来目的地只能在选定位置之后出现。核对 `report.json` 中的两份传递公理清单和 [七类记录](../../development-status.md#172-m46-七类扩展迁移)。

`resources.json` 分列两轮 Lean 调用耗时、每组建模与定价耗时，单位为纳秒。三种表示均从相同的停靠点序列重新建模。费用相等是实验一致性检查，完整性另查 `pricing`、`originalCost` 与 `splitCost`。编译失败时查看对应的日志，搜索失败只说明当前候选未能证明目标。

### 17.7 冻结后选题与从头重放

[挑战入口](../../../tests/p7/m4_challenge.py)沿用第 17.3 节的两字段输入。新路径限 64 KiB ASCII JSON、最多六个有界整数变量、完整情景、固定决策、可行性和最小化比率。使用已有 Z3 后端和 Lean 工具链。无需提交 Lean 声明、候选点、算法或答案。取值组合不受第 17.3 节的 64 点限制。

**内部演练。** 在仓库根目录执行。首次输出与重放输出均使用新目录。若有前次接触史，在 `freeze` 后按批追加 `--prior 路径 回执`，路径指向前次的 `report.json`。内部抽题种子和输入摘要写入 `registered.json`。

```bash
root=$(mktemp -d .tools/m4-challenge.XXXXXXXX)
session="$root/study"
pin=$(python -B -m tests.p7.m4_challenge "$session" freeze)
registration=$(python -B -m tests.p7.m4_challenge "$session" rehearse "$pin")
python -B -m tests.p7.m4_challenge "$session" run "$registration" "$session"/task*.json > "$root/receipt"
receipt=$(cat "$root/receipt")
python -B -m tests.p7.m4_challenge "$session" replay "$registration" "$receipt" "$root/replay" "$session"/task*.json
cmp "$session/first/report.json" "$root/replay/report.json"
python -B -m unittest tests.test_p7_m4_challenge
```

**外部挑战。** 使用单独的冻结目录，省略 `rehearse`。由评估者先独立保存 `freeze.json` 及输出摘要，再自行选题。若已接触过任务，应如实记录并按原验收规则计失败。不能用内部重抽代替。简化登记文件仅支持同一评估者在交付前选题和保管，其他参与者、授权及交接过程另存完整记录。

1. 评估者在任务交付前提供登记 JSON。`freeze` 填冻结摘要，`actor` 填身份，`selected` 填带时区的 ISO 8601 时间，`draw` 为 `null`，`inputs` 为按登记顺序排列的原始文件 SHA-256 小写十六进制摘要数组。`contacts` 首项包含 `actor`、`at`、`role`，分别等于评估者、选题时间和 `select`。后续保管事件角色为 `custody`。
2. 执行 `python -B -m tests.p7.m4_challenge "$session" register selection.json`，独立留存 `registered.json` 和输出的登记摘要。之后才能交付原始文件。将上例的 `registration` 设为登记摘要，使用登记顺序的文件路径执行 `run`。保留首次目录，即使执行失败也不覆盖。
3. 独立环境检出同一源码，核对版本、原始字节、首次报告、回执与接触史。复制冻结和登记文件，在新目录运行 `replay`，不提供首次候选和证明作为搜索输入。核对 `contact.json`、`toolchain.json`、`timings.json` 及逐次证明日志。独立性、未申报接触及跨批历史完整性须另行审查。

**判读。** 每题按端点、全部情景、逐次修订三组运行。每组求解预算 10 秒，每次 Lean 调用上限 120 秒。只有明确的算术未证才触发第二策略。退出码 2 表示有未完成的对照、未解决的任务或未发生必要的修改。仍应重放已生成的报告。无完整回执的中断另行保留。外部记录始终标为 `unattested`，内部记录为 `development`。

### 17.8 运行三档规模与消融对照

从仓库根目录使用安装了 Z3、psutil 和 Lean 的环境。进程采样需要本机普通用户能够读取自己的子进程。预登记和执行时使用同一硬件与解释器，执行前先检查 `plan.json` 的源码清单、预算、种子、行数和顺序。该实验只使用本地合成数据。

```bash
python -B -m unittest tests.test_p7_m4_scale
work=$(mktemp -d .tools/m4-scale.XXXXXXXX)
pin=$(python -B -m tests.p7.m4_benchmark "$work/study")
printf '%s\n' "$work" "$pin"
python -B -m tests.p7.m4_benchmark "$work/study" --plan "$pin"
```

每次使用新目录。逐格输出写入 `first`，汇总保存在 `first/report.json`。进程超时、内存采样超限、缺失子进程观测和核验失败保留在分母内，存在未通过格时返回 2。若在汇总前中断，保留原目录并记录缺格。峰值为进程树 RSS 采样和，可能漏掉短峰或重复计算共享页。

复核时从 `cells` 按输入摘要和组名匹配，按 `state.metrics` 的数组顺序读取两版首次可行时间和费用。每格另留候选点、乘子、证明摘要、传递公理和日志。用 `draw(n, seed)` 重建两版模型，调用 `render(models, state["results"])` 可重建声明并交给 `kernel.audited_module`。检查 `paired_delta_ns` 时，正值表示该组比同输入的协同组耗时更久。硬件变化或重测须另存计划与回执。

### 17.9 汇总 M4 同版证据

[同版入口](../../../tests/p7/m4_review.py)重新读取九层要求、P7 工作包和安全首验表，在相同的冻结清单下运行三档规模、五类公开模型、七类扩展及定向场景。先准备前几节的工具链和进程采样权限。运行期间保持源文件与文档不变，不并行运行其他计时实验。

```bash
work=$(mktemp -d .tools/m4-review.XXXXXXXX)
pin=$(python -B -m tests.p7.m4_review)
printf '%s\n' "$work" "$pin"
python -B -m tests.p7.m4_review --plan "$pin" --output "$work/current"
```

`plan.json` 记录源码、文档、九层主责、全部安全项和各组预登记。依次检查 `scale/first/report.json`、`domains/comparison/report.json`、`domains/report.json`、`extensions/report.json` 以及 `scenarios.json`。顶层 `report.json` 绑定各组回执并列出未解项。定向场景没有覆盖的工作包不能据此判为失败或通过。两个实验采用同一输入时也要分别检查其量词、程序和定理。

如已有同一版本的完整普通回归通过回执，追加 `--regression 文件 --digest 文件的SHA256` 交给原回归检查器。失败、缺失或旧版回执不能签收。退出码 2 表示存在阻断项。独立选题、接触史、跨环境重放、层级评分和安全签收均由独立复核另行提供，入口不自动授予通过。S17 保持暂停。
