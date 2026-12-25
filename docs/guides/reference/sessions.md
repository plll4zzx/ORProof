# 研究会话与恢复

> 写作日期：2026-12-25
>
> 范围：从仓库根目录运行，按相应版本核对环境和输入。返回[原索引](../agent.md)。

## 16. 从保证生成加权覆盖路线

从项目根目录运行。输入为[权重与边](../../../examples/research/triangle.json)、[实例保证及编辑权限](../../../examples/research/goal.json)和尝试预算。指定 `--goal` 即不读取现成的路线文件。不指定时仍可重放原有的人工对照。首次保存需使用新路径。

```powershell
python -B -m frontends.research --problem examples/research/triangle.json --goal examples/research/goal.json --budget 16 --save .tools/cover-goal.json
python -B -m frontends.research --problem examples/research/triangle.json --goal examples/research/goal.json --budget 16 --replay .tools/cover-goal.json
python -B -m frontends.research --goal examples/research/goal.json --budget 16 --withdraw round.0.optimal
python -B -m frontends.research --goal examples/research/goal.json --budget 16 --withdraw-entry coordinate_charge@1
```

检查 `discovery.matches` 的代入、缺失前提、阻塞来源及生成结果。第三条命令撤销实例证据，仍可看到受阻的舍入推导。第四条命令撤销目录组件，在生成前排除依赖该组件的路线。实例标识按实际生成顺序编号，换目录后应从报告重新读取。

`selected` 指最先关闭原目标的证明。`discovery.recommendation` 指通过原保证且费用最低的候选，费用相同时按候选标识排序。两者都不代表已证明全局最优。每次生成和每次证明图检查各计一次尝试，增广次数另记。预算不约束墙钟时间。发现模式只支持原预算冷重放，拒绝用 `--resume` 增加预算。当前仅支持已登记的两类算法和实例级两倍保证。

### 16.1 保留预算的自主研究会话

在配置好 Lean 的可信工作区按[清单 172](../../legacy/README.md#172-研究引理调用审计)设置 `ORPROOF_BASELINE`。以下命令使用 POSIX shell。只传入[问题](../../../examples/p7/session/graph.json)、[保证与权限](../../../examples/research/goal.json)、总动作预算和冻结版本。每次保存使用新路径。两次读取时分别输入上一步独立保留的标准输出字段 `digest`。

```sh
mkdir -p .tools
session_dir=$(mktemp -d .tools/session.XXXXXX)
run_cover_session() {
  python -B -m frontends.research_session examples/p7/session/graph.json \
    --goal examples/research/goal.json --budget 24 --baseline "$ORPROOF_BASELINE" "$@"
}
run_cover_session --rounds 1 --save "$session_dir/first.json"
read -r first
run_cover_session --resume "$session_dir/first.json" --expect "$first" --save "$session_dir/full.json"
read -r full
run_cover_session --replay "$session_dir/full.json" --expect "$full"
```

第一次试删应被拒绝。续跑保留该记录，生成含恢复操作的程序，重新核验原实例的可行性和二倍保证。查看 `graph` 中的推导与代入、`seed` 中的起始程序和 `attempts` 中的修改、执行与证明。独立运行 `run_cover_session --withdraw round.0.optimal` 撤回舍入前提，或用 `run_cover_session --withdraw-entry tight_endpoints@1` 移除原始对偶路线。改变撤回项后须新开会话。

当前最多修订两轮。预算统计逻辑动作，重放会再次执行，实际耗时和资源另计。用 `python -B -m tests.p7.session_study` 输出三点简单图两组权重的全部结果，每行一个任务。该对照只用于开发，未评估跨问题迁移。

### 16.2 从未证条件生成引理并迁移程序结构

按[清单 172](../../legacy/README.md#172-研究引理调用审计)核对可信工作区并设置 `ORPROOF_BASELINE`。使用 Lean 4.19.0，在仓库根目录用 POSIX shell 运行。[请求](../../../examples/p7/session/transfer.json)分别给出人员配置和材料切割的模型、实例、最优性契约及分析。两个目标都不指定程序，共用一个候选库。人工提示保存在 `hints`，本例为空。程序和搜索规则由开发者提供。

```sh
mkdir -p .tools
work=$(mktemp -d .tools/transfer.XXXXXX)
run_transfer() {
  python -B -m frontends.research_transfer examples/p7/session/transfer.json \
    --baseline "$ORPROOF_BASELINE" "$@"
}
run_transfer --save "$work/report.json"
```

独立保存标准输出中的 `digest` 和 `proofs` 中状态为 `accepted` 的证明标识。依次输入这两个值。第一条命令用相同输入重建整个报告。第二条撤回已证引理，两个目标都应为 `withdrawn`，退出码为 2。

```sh
read -r digest
read -r lemma
run_transfer --replay "$work/report.json" --expect "$digest"
run_transfer --withdraw "$lemma" --save "$work/withdrawn.json"
```

查看 `conjectures` 中的原始猜想、Lean 日志与反馈关系。每个任务的 `retrieval` 记录装配结果，`trials` 记录循环位置、变量代入、完整候选程序及执行成本。采纳项的 `evidence.graph.dependencies` 应在 `ORProof.Auto.sourceOptimal` 下列出 `ORProof.Auto.discoveredStep`。只在审计名单中出现不足以证明实际使用。

一次程序装配、一次猜想核验、一次候选试跑或一次程序族核验各计一个逻辑动作。每轮独立运行，重放也会重新消耗资源。当前搜索限于顶层单位递增循环，批量步长搜索 2 至 4。只对样例步数严格减少的候选请求全输入证明。证明保证原问题的最优性，未保证所有输入都加速。

### 16.3 以相同预算比较算法与三项消融

[实验入口](../../../tests/p7/research_matrix.py)采用[算法对照](../commands.md#246-比较算法和证明成本)的三组程序和[自动重构](../commands.md#247-比较自动重构与直接求界)的仿射变换。每题三组程序各跑四种配置。完整组同时允许知识检索、自动重构与跨路线证明复用。其余组各关闭一项。只有结构组允许检索方法库，另外两组的关闭检索对照用于检查无关操作是否改变结果。

在可信的 POSIX 工作区配置 Python 3.11、Lean 4.19.0、Lake 与 `psutil`，确认可采样自己启动的子进程。以下命令先打印计划摘要。独立保留它，核对[输入及实验规则](../../../tests/p7/research_matrix.py)后在 `read` 处输入。输出目录须为新路径。

```sh
mkdir -p .tools
work=$(mktemp -d .tools/matrix.XXXXXX)
python -B -m tests.p7.research_matrix
read -r plan
python -B -m tests.p7.research_matrix --plan "$plan" --output "$work/first"
```

独立保存最后一行的 `receipt`，在下面的 `read` 处输入。导出命令只整理结果。重放命令启动新的 36 个进程，重新生成、证明和比较全部证据，保留两轮各自的观测。不同环境生成新的计划，不能直接套用旧回执。

```sh
read -r receipt
python -B -m tests.p7.matrix_results "$work/first/report.json" --expect "$receipt" --output "$work/results.csv"
python -B -m tests.p7.research_matrix --plan "$plan" --replay "$work/first/report.json" --expect "$receipt" --output "$work/second"
```

**如何读报告。** `plan.json` 保存输入、人工提示、库、预算及版本。编号文件按任务、配置、算法顺序保留各次运行。`report.json` 中的 `evidence.cells` 与 `observations` 按下标对应。查看 `trace.routes` 中用于判定的上下界和点，查看 `trace.graph` 中的候选程序、依赖与失败。`times.curve` 是核验前的可行费用变化，`certified_ns` 为整组证明闭合时刻。生成耗时已含仿射重构，避免重复相加。表中 `supporting_lower` 属于被选路线，`strongest_compared_lower` 可能来自另一条路线。

**预算与退出。** 每次规则上限 64，墙钟上限 120 秒，Lean 线程设置为 1。约每 20 毫秒采样一次工作进程及后代的 RSS 合计，读数超过 4 GiB 时中断。共享页可能重复计数，间隔内的峰值可能遗漏。此项不提供 S17 的硬限制保证。`open` 表示未证成目标，仍计入分母。出现中断、缺少子进程读数或直接求界与重构结论不一致时返回 2。摘要或证据不符时重放失败。


**读取本轮存档。** 只整理[首轮回执](../../../tests/p7/receipts/m3-matrix.json)时，使用下面的命令。输出须为新文件。重新执行时，只有在本地计划摘要与原登记相同时才能将存档用于严格重放。

```sh
python -B -m tests.p7.matrix_results tests/p7/receipts/m3-matrix.json --expect e510d0419d0dba683197b8b530b7985181464898940b034c1795193d2f15547d --output results.csv
```

### 16.4 在中断后按原授权续跑

按[清单 172](../../legacy/README.md#172-研究引理调用审计)设置 `ORPROOF_BASELINE`。使用可信 POSIX 宿主，由宿主管理[授权书](../../../examples/p7/session/grant.json)、状态目录和检查点。每个项目下的授权编号只初始化一次。同一授权必须一直使用原目录。不要向候选程序开放宿主命令或文件写权限。

```bash
mkdir -p .tools
state=$(mktemp -d .tools/host.XXXXXX)
research_host() {
  python -B -m frontends.research_host "$1" "$state" examples/p7/session/grant.json \
    --baseline "$ORPROOF_BASELINE" "${@:2}"
}
research_host init
```

上段函数使用 Bash。独立保存上一步的 `checkpoint`，在各次 `read` 时输入最新值。若上次运行被中断，先执行 `research_host inspect` 查看仍被扣留的额度和最新检查点。发生 `E_BUSY` 时等正在运行的宿主退出。不得使用旧检查点重试。

```bash
read -r initial
research_host advance --expect "$initial" --limit 19
read -r first
research_host advance --expect "$first" --limit 24
research_host inspect
```

`--limit` 是这次搜索允许到达的累计动作上限，须高于上次正常返回的范围。示例总额为 80，搜索上限为 24。首次预扣 19，执行 18。第二次预扣 43，旧范围复核使用 18，新范围使用 21，结余 23。若首次还发生过一次预扣 18 后的强制中断，结余为 5。日志中的 `charged` 包含复核动作，`result.spent` 仅表示本次新范围执行量。

授权中的 `engine` 也可取 `transfer`，此时 `request` 使用[迁移请求](../../../examples/p7/session/transfer.json)的完整对象。宿主可在空闲时使用 `research_host revoke --expect "$latest"` 终止后续授权，变量 `latest` 使用最近的检查点。撤权不会抹除已发生的消耗。

### 16.5 汇总同版 M3 开发证据

先按[第 16.3 节](../agent.md#163-以相同预算比较算法与三项消融)在当前版本独立运行并重放实验，保留两份不同的观测回执。以下命令沿用该节的 `work` 和首次运行的 `receipt`，依次读取第二份回执和首次汇总的 `digest`。

```bash
read -r second
review_m3() {
  python -B -m tests.p7.m3_review --baseline "$ORPROOF_BASELINE" \
    --matrix "$work/first/report.json" "$work/second/report.json" \
    --receipts "$receipt" "$second" "$@"
}
review_m3 --output "$work/review.json"
read -r review_digest
review_m3 --replay "$work/review.json" --expect "$review_digest" --output "$work/again.json"
```

入口核对同版 M1、M2 的登记表，再运行九层场景与 M3 首验安全项的相关测试。可附加 `--regression` 与 `--digest` 核对完整回归文件及其独立 SHA-256。带审计日志的回归还须提供 `--journal` 和 `--head`。失败或不完整的回归不能登记为通过。退出码 0 只表示登记场景执行成功，`acceptance` 保持开放。独立评分、前置签收及安全适用性须另外复核。
