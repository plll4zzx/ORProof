# ORProof Agent 修订协议

> 写作日期：2026-12-20
>
> 范围：P6-01 的会话内修订、权限、类型诊断、比较和撤销。下文示例在仓库根目录运行。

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
| `history` | 无 | 修订、指针变化、拒绝总数和最近 64 条诊断 |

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

历史仅保存在当前进程。重新启动会创建新会话。当前接口提供静态目标和声明依赖，尚未提供持久化、增量证明复用和运行反例的完整修复流程。参见[协议回归测试](../tests/test_agent.py)和[开发状态](development-status.md)。
