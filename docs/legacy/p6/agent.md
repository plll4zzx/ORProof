# ORProof Agent 修订协议

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P6-01 至 P6-04 的版本权限、诊断、增量重验、反例回归、研究操作、持久化和中断恢复。下文示例在仓库根目录运行。

## 1. 宿主开放哪些修改

[命令行入口](../../../frontends/agent.py)从标准输入读取 UTF-8 JSON Lines。每行一个请求，每个请求返回一行 JSON。进程启动时固定问题、契约、计算模型、算法类、可信策略、引理目录和编辑位置。Agent 只能填写已经开放的位置。

### 1.1 查看双机调度的编辑位置

```powershell
'{"schema":"orproof.agent.v1","op":"inspect","node":"preference"}' | python -B -m frontends.agent
```

默认使用[输入顺序程序](../../../examples/program/greedy.json)和[双机编辑位置](../../../library/schedule_search.py)。`preference` 期望一个数值评分，允许读取机器编号和负载。`position` 可读的局部变量取决于当前程序。初始程序没有 `first`，加入扫描后才能引用它。

`--writable preference` 仅允许改变评分。单独指定 `--writable` 表示只读。即使某段辅助过程可以读一个输入，调用它的位置也必须有权读取该输入。局部写入、跨节点可见性、过程调用和类型由[补丁检查器](../../../core/synthesis/patches.py)核对。

### 1.2 用同一协议检查另一个问题

```powershell
'{"schema":"orproof.agent.v1","op":"inspect"}' | python -B -m frontends.agent --problem examples/step_capacity.json --contract examples/contracts/family_optimal.json --analysis examples/analysis/increments.json --program examples/program/increments.orp
```

传入 `--program` 后，[通用适配器](../../../core/synthesis/inspection.py)从程序主过程的选择语句提取评分位置。上例的 `score.3` 可读取 `capacity`、`count`、`delta`。只有宿主同时传入 `--guards` 时，选择守卫才可作为布尔表达式编辑。可用 `--writable` 进一步收紧范围。宿主还可用 `--catalog` 指定引理目录。`manifest.rules` 仅列出注册的签名和来源，应用引理仍需独立核验。

## 2. 版本与诊断

### 2.1 对象和操作

所有请求都包含 `schema` 和 `op`。返回的 `task` 标识分析任务，`workspace` 还绑定权限、模板、规则和预算。`head` 指向当前修订。`cursor` 绑定当前会话与写入次序，每次成功修改或撤销后更新。即使撤销回同一修订，原请求仍会过期。`cursor` 用于冲突检查，调用方身份和启动权限由宿主管理。

Table 2-1-1. [会话接口](../../../core/agent.py)的请求字段和结果。

| 操作 | 额外字段 | 主要结果 |
| --- | --- | --- |
| `inspect` | 可选 `revision`、`node` | 规范化程序、类型环境、节点权限、过程签名和待证目标 |
| `apply` | `cursor`、`patch` | 修订、改动位置、直接变化的声明、受影响的调用者和待证目标 |
| `explain` | `revision`、`goal`，可选 `index` | 当前目标的源码位置和作用域依赖，或指定检查中的执行诊断 |
| `compare` | `base`、`revision` | 两个历史修订的程序及声明差异，最近一次检查的目标、复用来源和执行变化 |
| `undo` | `cursor`、`task`、`base` | 当前指针回到直接父修订，保留其他分支 |
| `history` | 无 | 修订、指针变化、检查摘要、本进程拒绝总数和最近 64 条诊断 |
| `check` | `revision`，可选 `mode` 和 `limits` | 当前修订的执行、证明、资源消耗和未解目标 |
| `report` | `index` | 读取本进程计算的完整检查报告，编号从 0 开始 |
| `replay` | `revision`、`index`、`case`、`digest` | 在隔离进程里重新执行原输入和动作序列，核对轨迹身份 |
| `resume` | `cursor`、`ticket`，可选 `limits` | 重新执行最近一次中断检查或尚未恢复的指定研究请求 |

补丁沿用 `orproof.patch.v1`，其中 `task`、`base` 必须分别匹配任务与当前修订。每项编辑只允许一次 `fill`。同一请求内的所有修改一并编译，任一失败都不会移动指针。`status=ok` 且 `validation=typed` 仅说明程序通过结构和类型检查，`program_theorem=open` 仍需证明。

### 2.2 用机器诊断修复再撤销

以下 Python 客户端在同一进程内故意提交布尔评分，从诊断中取回请求，修复后检查版本变化并撤销。第二次写入使用成功回执中的新游标。

```python
import json
import subprocess
import sys

with subprocess.Popen(
    [sys.executable, "-B", "-m", "frontends.agent", "--writable", "preference"],
    stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
) as proc:
    def send(op, **fields):
        request = dict(schema="orproof.agent.v1", op=op, **fields)
        print(json.dumps(request), file=proc.stdin, flush=True)
        return json.loads(proc.stdout.readline())

    start = send("inspect", node="preference")
    patch = dict(schema="orproof.patch.v1", task=start["task"], base=start["head"],
                 edits=[dict(op="fill", node="preference", expression=True)])
    rejected = send("apply", cursor=start["cursor"], patch=patch)
    issue = rejected["result"]["diagnostic"]
    assert issue["code"] == "E_TYPE" and issue["expected"] == "Rat"
    assert issue["pointer"] == "/patch/edits/0/expression"
    fixed = issue["request"]["patch"]
    fixed["edits"][0]["expression"] = 0
    changed = send("apply", cursor=start["cursor"], patch=fixed)
    assert changed["status"] == "ok" and changed["head"] != start["head"]
    restored = send("undo", cursor=changed["cursor"], task=changed["task"], base=changed["head"])
    assert restored["head"] == start["head"] and restored["cursor"] != start["cursor"]
    proc.stdin.close()
```

`source` 保留检查器定位的源码或消息路径。对编辑内容内的错误，`pointer` 指向这次请求中的具体字段。若类型错误到后续固定语句才暴露，系统保留实际报错位置，`pointer` 可以为空。`editable` 列出可检查的位置。`E_STALE` 要求重新读取版本并核对差异。不能仅靠替换游标把旧补丁强加到新版本。

### 2.3 资源与证据边界

每行最多 65,536 字节，包含换行符。解析后最多 8,192 个值，嵌套深度最多 64。`--revisions` 默认最多保存 128 个不同修订，含初始版本。`--submissions` 默认允许 512 次成功提交。重复提交同一父版本上的相同编辑可重新指向既有修订，仍计入提交次数。耗尽后可继续查询与撤销。

默认仅保留进程内历史。使用 `--state` 记录成功的修订、撤销和检查。重新启动会创建新会话。参见[协议回归测试](../../../tests/test_agent.py)和[开发状态](../../development-status.md)。

## 3. 增量重验

### 3.1 对照同一程序的两条验证路径

运行[独立客户端](../../../examples/agent/audit.py)。它只通过 JSON Lines 提交请求。先对[容量优化程序](../../../examples/program/increments.orp)及容量为 4 的输入执行 `check`，再将评分从 `delta` 改为 `2 - delta`，以 `mode=audit` 执行对照。

```powershell
python -B examples/agent/audit.py
```

原程序默认选择两次 1，新程序默认选择一次 2。两条路径都重新执行程序并检查所有允许的动作。首次证明产生 7 条经 Lean 核验的声明。修改评分后，增量路径可复用这 7 条声明，冷启动路径重新提交整个证明模块。

Table 3-1-1. [检查模式](../../../core/recheck.py)和证据来源。

| `mode` | 行为 | 主要结果 |
| --- | --- | --- |
| `incremental` | 默认模式，核对上一份可用凭证 | `proof.reused_from` 标明复用来源 |
| `cold` | 不读取或写入进程内证明缓存 | 重新翻译并核验 |
| `audit` | 分别按上述两种模式检查同一修订 | `audit.cold` 保存独立结果，`audit.differences` 列出差异 |

这里的冷启动跳过 ORProof 结论缓存，仍可使用 Lean 已构建的通用库。两条路径各有一份相同的预算。核对当前命题、依赖、目标、执行结果、剩余目标和公理清单时排除计时与缓存命中信息。确定的差异会标为 `conflict`，并清除可复用凭证。超时或探索不完整时返回 `inconclusive`，不能据此确认两条路径相同。

### 3.2 复用条件

[证明适配器](../../../formal/incremental.py)从当前修订重建义务图和 Lean 源码。只在标量循环对所有合法动作量化且当前评分已通过全定义检查时，才允许忽略评分表达式比较两个程序。证明键仍绑定任务、假设、方向、契约、算法类、布局、守卫、动作量词、规则版本、解释器、翻译依赖、完整 Lean 源码和声明列表。命中时还要核对工具链。双机证明按完整程序身份核对。

复用的单位是完整证明模块。`proof.receipt` 始终保留原始证明主体。`proof.graph` 和 `proof.subject` 对应当前修订。`changes.rebound` 表示重新绑定了目标，`changes.removed` 单列不再生成的目标。`proof.scores` 记录本次重新检查的评分。`explain` 可按修订和证明目标编号查询依赖。当前仅支持已有的标量循环和双机移位证明规则。未识别结构保留为未证，Python 解释器和 Lean 模型之间的实现一致性仍待核验。

### 3.3 回归输入与资源

宿主用可重复的 `--data` 固定回归输入。默认双机任务使用 `[1,1,2]`。自定义 `--program` 未指定数据时只检查数学证明。每次检查均通过[独立执行进程](../../../core/agent_worker.py)重新构造任务并执行全部输入。若受限制而中断，保留已完成的记录并列出未访问输入。`cases` 记录路径覆盖、默认动作、计数、摘要和失败见证。`regression` 列出以前发现违例的输入在当前程序上的结果。原轨迹不能直接用于否定修订后的程序。

宿主通过 `--checks` 限制会话检查次数，默认 64。`check`、`replay` 和 `resume` 各占一次。请求可通过 `limits` 降低单次上限。`paths` 默认每个输入 1,000 条路径，`fuel` 和 `limit` 默认各 100,000，分别限制执行工作量和有限核验规模。`wall_ms` 和 `memory_bytes` 默认给执行进程 30,000 毫秒和 256 MiB。`modules` 默认允许一次新证明模块核验，设为 0 后只能复用已核验的模块。Lean 子命令另有[后端超时](../../../formal/kernel.py)。

`resources` 报告经过时间、执行进程用时和峰值内存、已探索路径数、证明目标数、复用数、Lean 模块核验调用数和剩余模块预算。`elapsed_ns` 包含翻译与后端等待，`peak_worker_bytes` 仅度量执行进程，不含主进程与 Lean。执行进程中断且没有返回测量时该值为空。

## 4. 保存与恢复

在同一目录下用相同参数启动两次，第二次会恢复修订图并重新核验已登记的检查。

```powershell
python -B -m frontends.agent --state agent-run.sqlite
```

[SQLite 日志](../../../core/journal.py)在同一事务中核对任务清单和事件序号并写入命令、目标修订与原始结果。另一个进程已推进时，落后的写入返回 `E_STALE`。重新打开后按顺序验证每个补丁与撤销操作，重建检查结果。旧数据库中的成功标志不会签发新结论。输入、规则、权限、预算或工具环境已变化时应建立独立日志。日志文件应由宿主保管，当前没有提供防止文件整体回滚的外部审计机制。

参见[增量与恢复测试](../../../tests/test_recheck.py)中的任务变更、缺失后端、并发写入、伪造结果和反例回归用例。

## 5. 从失败轨迹修复程序

### 5.1 让客户端只读机器报告

[修复客户端](../../../examples/agent/repair.py)只使用 Python 标准库和 JSON Lines。它启动宿主，定位失败，重放见证，提交修改，比较差异，撤销后再次提交同一补丁。随后它耗尽单次检查预算，退出宿主，再用新进程恢复并验证原修订。

```powershell
python -B examples/agent/repair.py
```

[初始程序](../../../examples/agent/stalled.orp)尝试在容量允许时增加已装入的件数。守卫允许本轮增量为 0。容量为 4 时，动作 0 使递减量连续两次为 7。[诊断](../../../core/feedback.py)在 `source` 指出失败的度量，在 `facts.choices` 给出出错迭代中最近至多 8 次选择的程序路径、合法动作和实际动作。`editable` 列出宿主允许修改的相关位置。`witness` 保留完整输入和实际动作序列。`replay` 给出重放请求所需的四个字段。

`E_DECREASE` 否定了该次执行上度量严格递减的结论。它不单独证明程序无限运行。客户端提出的候选保留原守卫并排除观察到的动作值。该规则只提供一个修复建议。若排除了所有合法动作，检查器会报告 `E_NO_ACTION`。只有原任务上的证明和回归都通过后，示例客户端才报告 `verified`。

### 5.2 检查中断和恢复

也可用两次独立调用观察中断。下列示例在临时目录使用一个新的 SQLite 文件。

```powershell
$state = Join-Path $env:TEMP ("orproof-" + [guid]::NewGuid().ToString() + ".sqlite")
python -B examples/agent/repair.py --state $state --pause
python -B examples/agent/repair.py --state $state --resume
```

Table 5-2-1. 容量案例在三个检查点的预期结果。

| 检查 | 执行证据 | 证明与待办 |
| --- | --- | --- |
| 原程序 | 动作序列 `[0]`，诊断 `E_DECREASE` | `decreaseOK` 未通过，终止性仍待证 |
| 修改后暂停 | 仅探索一条路径，`frontier` 为 `[[2]]` | 新模块额度为 0，返回 `pending` 和 `ticket` |
| 恢复后 | 两条路径均通过，原失败输入已回归 | `checkedLoop` 经 Lean 核验，独立冷启动结果一致 |

恢复凭据绑定工作区、任务、修订、程序、检查编号、检查模式和原限制。客户端从 `history` 取得当前会话的游标，提交最后一次检查的凭据。`resume` 默认使用宿主允许的单次预算，可再用 `limits` 收紧。恢复会从原输入重新执行，未探索路径用于说明缺口。持久化日志不会向解释器注入旧内存状态或导入成功结论。若总次数已经用完，仍可读取报告，不能通过恢复追加额度。

每份检查报告的 `trust` 记录任务和解释器依赖、输入假设、核验规则、后端、公理清单、动作量词和冷启动核验情况。`resumed_from` 指向上次检查。`comparison.checks` 在示例最终结果中对照原修订和修复后的检查，不把单次执行成功作为族证明。当前客户端只实现了针对递减失败的确定性修复策略，未验证任意失败类型的自动修复。参见[协议修复测试](../../../tests/test_repair.py)。

## 6. 用协议推导并核验性能界

### 6.1 从反例到紧性

运行[双机研究客户端](../../../examples/agent/research.py)即可在两个宿主进程中完成一次研究。客户端只读取公开样例和 JSON Lines 回复。标准输出包含程序、分支来源、目标、轨迹、逐行乘子、预算、证明文本和公理审计。

```powershell
python -B examples/agent/research.py
```

1. 搜索从输入顺序程序和[扫描补丁](../../../examples/synthesis/scan.patch.json)开始。输入 $[1,1,2]$ 时，两者的完工时间都是 3。当前乘子无法证明扫描程序的界，`analyze` 返回模型和未证目标。`concretize` 在真实执行上重算违反量 $3-4\times 2/3=1/3$。
2. `derive` 从目标推导充分条件，给出阈值 $t=2/3$ 和候选补丁。客户端提交补丁，并检查修订编号与搜索通过的候选相同。该输入的完工时间降为 2。
3. 在 `small` 分支，将 `left`、`right` 与 `work` 三行相加，得到 $2B+q-2z\geq 0$。`refine` 检查该非负组合并产生子模型。客户端用新行和 $2B/3-q\geq 0$ 各乘 $3/2$，给出 $4B-3z\geq 0$ 的证书。这里增加的是父模型的推论，不能借此排除真实执行。
4. 模块额度设为 0 时，上界尚未签发。重启后核对凭据和待证目标，恢复检查。Lean 检查六条分支及覆盖、支配、零基准和上界回传。
5. 还原等号点得到输入 $[2,2,2]$。`class_lower` 独立核对全部 8 种分配，得到 $B=3$ 和最优完工时间 4。`check_tightness` 在同一环境中重验程序上界、类下界和组合定理，返回 `kernel_tight_checked`、`gap` 为零和 `attainment.status` 为 `attained`。

这里的 $4/3$ 相对于最大工时与总工时一半向上取整二者的较大值 $B$。改用最优值后，这个输入只能给出 1 的类下界。改用 $[1,1,2]$ 为原任务提供下界时，两侧仍差 $1/3$，紧性保留为未证。

### 6.2 证据引用和接口

[研究请求](../../../core/research.py)使用 `orproof.agent.v1`，下表前七项均需指定 `revision`。每份研究报告的 `ref` 包含 `index` 与 `id`，后续请求原样传递。`scope` 绑定工作区、程序、修订、任务、契约、基准、计算模型、算法类和动作量词。`ref` 指向宿主重建的请求，报告中的状态由本次执行确定。

Table 6-2-1. 默认[双机适配器](../../../frontends/schedule_research.py)的操作与证据。

| 操作 | 研究参数 | 结果或限制 |
| --- | --- | --- |
| `synthesize` | `patches` | 从种子修订搜索至多 15 个显式补丁及其参数候选。`checkpoint` 保留筛选依据和未探索修订，搜索不移动当前指针 |
| `derive` | `target`、`unknown` | 目标编号来自 `manifest.task.target`，当前未知量为 `t`。投影定理仅说明上包络，应用补丁后仍需重验程序 |
| `analyze` | 可选 `parent`、`certificate` | 重新构造根模型或引用的子模型，核验已有证书或尝试生成分支乘子 |
| `refine` | `parent`、`branch`、`row`、`weights` | 父引用须来自分析或细化，新增行需给出名称、系数、常数、来源和有效组合。旧上界不会转入子模型 |
| `concretize` | `parent`、`point`，可选 `inputs` | 先检查点属于所引用的区域，再重放具体程序。某一输入没有匹配时保留抽象候选 |
| `class_lower` | `inputs` | 按原问题的可行解域独立枚举。返回 `requires_kernel` 时仍需内核证明 |
| `check_tightness` | `upper`、`lower`、`reference`、`algorithm_class` | 前两项分别引用分析与类下界，后两项取自 `scope`。只有完成组合才给出精确差距 |
| `research_report` | `ref` | 只读查询本次会话重建的报告。`history.research` 列出各次请求的未解目标和恢复关系 |

### 6.3 资源与可信边界

前七项操作和每次恢复各占一次 `--checks` 额度。除 `refine` 外可在 `limits` 中收紧 `manifest.analysis_adapter.limits` 所列的单次上限。搜索、具体化和枚举使用[隔离进程](../../../frontends/research_worker.py)，受时间、内存及相应工作量限制。紧性检查预留三个模块，分别核验上界、下界和组合。内存限额不覆盖宿主和 Lean。Lean 仍使用后端超时。

`pending` 表示该次请求留下的缺口。只有资源或后端中断才返回 `ticket`。恢复时提交当前游标和原凭据，宿主按原请求从头执行，预算可调至宿主上限。任务、规则、来源或权限变化后不能沿用原工作区，已消费的凭据不能再次执行。旧报告保留中断当时的状态，后续记录的 `resumed_from` 指向原引用。

当前分析规则针对离线双机程序，显式 `--program` 的通用编辑模式未注册该适配器。扫描结构和抽象点来自开发样例。Python 执行器与 Lean 语义的一致性仍待证明。参见[正反例与跨进程测试](../../../tests/test_agent_research.py)。
