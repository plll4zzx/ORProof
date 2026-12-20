# ORProof Agent 修订协议

> 写作日期：2026-12-20
>
> 范围：P6-01 和 P6-02 的版本权限、诊断、增量重验、反例回归和持久化。下文示例在仓库根目录运行。

## 1. 宿主开放哪些修改

[命令行入口](../frontends/agent.py)从标准输入读取 UTF-8 JSON Lines。每行一个请求，每个请求返回一行 JSON。进程启动时固定问题、契约、计算模型、算法类、可信策略、引理目录和编辑位置。Agent 只能填写已经开放的位置。

### 1.1 查看双机调度的编辑位置

```powershell
'{"schema":"orproof.agent.v1","op":"inspect","node":"preference"}' | python -B -m frontends.agent
```

默认使用[输入顺序程序](../examples/program/greedy.json)和[双机编辑位置](../library/schedule_search.py)。`preference` 期望一个数值评分，允许读取机器编号和负载。`position` 可读的局部变量取决于当前程序。初始程序没有 `first`，加入扫描后才能引用它。

`--writable preference` 仅允许改变评分。单独指定 `--writable` 表示只读。即使某段辅助过程可以读一个输入，调用它的位置也必须有权读取该输入。局部写入、跨节点可见性、过程调用和类型由[补丁检查器](../core/synthesis/patches.py)核对。

### 1.2 用同一协议检查另一个问题

```powershell
'{"schema":"orproof.agent.v1","op":"inspect"}' | python -B -m frontends.agent --problem examples/step_capacity.json --contract examples/contracts/family_optimal.json --analysis examples/analysis/increments.json --program examples/program/increments.orp
```

传入 `--program` 后，[通用适配器](../core/synthesis/inspection.py)从程序主过程的选择语句提取评分位置。上例的 `score.3` 可读取 `capacity`、`count`、`delta`。其余程序结构保持固定。宿主还可用 `--catalog` 指定引理目录。`manifest.rules` 仅列出注册的签名和来源，应用引理仍需独立核验。

## 2. 版本与诊断

### 2.1 对象和操作

所有请求都包含 `schema` 和 `op`。返回的 `task` 标识分析任务，`workspace` 还绑定权限、模板、规则和预算。`head` 指向当前修订。`cursor` 绑定当前会话与写入次序，每次成功修改或撤销后更新。即使撤销回同一修订，原请求仍会过期。`cursor` 用于冲突检查，调用方身份和启动权限由宿主管理。

Table 2-1-1. [会话接口](../core/agent.py)的请求字段和结果。

| 操作 | 额外字段 | 主要结果 |
| --- | --- | --- |
| `inspect` | 可选 `revision`、`node` | 规范化程序、类型环境、节点权限、过程签名和待证目标 |
| `apply` | `cursor`、`patch` | 修订、改动位置、直接变化的声明、受影响的调用者和待证目标 |
| `explain` | `revision`、`goal` | 当前目标的源码位置和作用域依赖，或该修订上的失败诊断 |
| `compare` | `base`、`revision` | 两个历史修订的程序及声明差异 |
| `undo` | `cursor`、`task`、`base` | 当前指针回到直接父修订，保留其他分支 |
| `history` | 无 | 修订、指针变化、检查摘要、本进程拒绝总数和最近 64 条诊断 |
| `check` | `revision`，可选 `mode` 和 `limits` | 当前修订的执行、证明、资源消耗和未解目标 |
| `report` | `index` | 读取本进程计算的完整检查报告，编号从 0 开始 |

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

默认仅保留进程内历史。使用 `--state` 记录成功的修订、撤销和检查。重新启动会创建新会话。参见[协议回归测试](../tests/test_agent.py)和[开发状态](development-status.md)。

## 3. 增量重验

### 3.1 对照同一程序的两条验证路径

运行[独立客户端](../examples/agent/audit.py)。它只通过 JSON Lines 提交请求。先对[容量优化程序](../examples/program/increments.orp)及容量为 4 的输入执行 `check`，再将评分从 `delta` 改为 `2 - delta`，以 `mode=audit` 执行对照。

```powershell
python -B examples/agent/audit.py
```

原程序默认选择两次 1，新程序默认选择一次 2。两条路径都重新执行程序并检查所有允许的动作。首次证明产生 7 条经 Lean 核验的声明。修改评分后，增量路径可复用这 7 条声明，冷启动路径重新提交整个证明模块。

Table 3-1-1. [检查模式](../core/recheck.py)和证据来源。

| `mode` | 行为 | 主要结果 |
| --- | --- | --- |
| `incremental` | 默认模式，核对上一份可用凭证 | `proof.reused_from` 标明复用来源 |
| `cold` | 不读取或写入进程内证明缓存 | 重新翻译并核验 |
| `audit` | 分别按上述两种模式检查同一修订 | `audit.cold` 保存独立结果，`audit.differences` 列出差异 |

这里的冷启动跳过 ORProof 结论缓存，仍可使用 Lean 已构建的通用库。两条路径各有一份相同的预算。核对当前命题、依赖、目标、执行结果、剩余目标和公理清单时排除计时与缓存命中信息。确定的差异会标为 `conflict`，并清除可复用凭证。超时或探索不完整时返回 `inconclusive`，不能据此确认两条路径相同。

### 3.2 复用条件

[证明适配器](../formal/incremental.py)从当前修订重建义务图和 Lean 源码。只在标量循环对所有合法动作量化且当前评分已通过全定义检查时，才允许忽略评分表达式比较两个程序。证明键仍绑定任务、假设、方向、契约、算法类、布局、守卫、动作量词、规则版本、解释器、翻译依赖、完整 Lean 源码和声明列表。命中时还要核对工具链。双机证明按完整程序身份核对。

复用的单位是完整证明模块。`proof.receipt` 始终保留原始证明主体。`proof.graph` 和 `proof.subject` 对应当前修订。`changes.rebound` 表示重新绑定了目标，`changes.removed` 单列不再生成的目标。`proof.scores` 记录本次重新检查的评分。`explain` 可按修订和证明目标编号查询依赖。当前仅支持已有的标量循环和双机移位证明规则。未识别结构保留为未证，Python 解释器和 Lean 模型之间的实现一致性仍待核验。

### 3.3 回归输入与资源

宿主用可重复的 `--data` 固定回归输入。默认双机任务使用 `[1,1,2]`。自定义 `--program` 未指定数据时只检查数学证明。每次检查均通过[独立执行进程](../core/agent_worker.py)重新构造任务并执行全部输入。若受限制而中断，保留已完成的记录并列出未访问输入。`cases` 记录路径覆盖、默认动作、计数、摘要和失败见证。`regression` 列出以前发现违例的输入在当前程序上的结果。原轨迹不能直接用于否定修订后的程序。

宿主通过 `--checks` 限制会话检查次数，默认 64。请求可通过 `limits` 降低单次上限。`paths` 默认每个输入 1,000 条路径，`fuel` 和 `limit` 默认各 100,000，分别限制执行工作量和有限核验规模。`wall_ms` 和 `memory_bytes` 默认给执行进程 30,000 毫秒和 256 MiB。`modules` 默认允许一次新证明模块核验，设为 0 后只能复用已核验的模块。Lean 子命令另有[后端超时](../formal/kernel.py)。

`resources` 报告经过时间、执行进程用时和峰值内存、已探索路径数、证明目标数、复用数、Lean 模块核验调用数和剩余模块预算。`elapsed_ns` 包含翻译与后端等待，`peak_worker_bytes` 仅度量执行进程，不含主进程与 Lean。执行进程中断且没有返回测量时该值为空。

## 4. 保存与恢复

在同一目录下用相同参数启动两次，第二次会恢复修订图并重新核验已登记的检查。

```powershell
python -B -m frontends.agent --state agent-run.sqlite
```

[SQLite 日志](../core/journal.py)在同一事务中核对任务清单和事件序号并写入命令、目标修订与原始结果。另一个进程已推进时，落后的写入返回 `E_STALE`。重新打开后按顺序验证每个补丁与撤销操作，重建检查结果。旧数据库中的成功标志不会签发新结论。输入、规则、权限、预算或工具环境已变化时应建立独立日志。日志文件应由宿主保管，当前没有提供防止文件整体回滚的外部审计机制。

参见[增量与恢复测试](../tests/test_recheck.py)中的任务变更、缺失后端、并发写入、伪造结果和反例回归用例。
