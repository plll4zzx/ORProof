# Agent 修订与核验指南

> 写作日期：2026-12-20
>
> 范围：以 JSON Lines 查询目标、提交修改、重验、恢复中断并比较数学保证。

## 1. 开始一次修订

先读[文档权威性与冲突处理](../README.md#3-文档权威性与冲突处理)，确认原任务和验收基准。宿主固定问题、契约、信息权限、算法类、可编辑节点及可信策略。命令从仓库根目录运行。[协议入口](../../frontends/agent.py)每行接收一条 UTF-8 JSON 请求，返回一条响应。

```powershell
'{"schema":"orproof.agent.v1","op":"inspect","node":"preference"}' | python -B -m frontends.agent
```

先查看节点类型和允许动作，再从响应读取任务、基版及游标。不要从其他会话复制修订身份。当前默认示例是[双机调度](../examples/scheduling.md)。

## 2. 版本与诊断

Table 2-1-1. 一轮修订中的主要操作。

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

失败后先用 `explain` 查看目标位置和依赖，再选择补证明或改程序。`apply` 成功仅说明补丁可接受。验证结果须对应同一修订。历史分支仍可查询，回退不删除失败证据。

## 3. 增量重验

```powershell
python -B examples/agent/audit.py
```

Table 3-1-1. 重验模式。

| `mode` | 行为 | 主要结果 |
| --- | --- | --- |
| `incremental` | 默认模式，核对上一份可用凭证 | `proof.reused_from` 标明复用来源 |
| `cold` | 不读取或写入进程内证明缓存 | 重新翻译并核验 |
| `audit` | 分别按上述两种模式检查同一修订 | `audit.cold` 保存独立结果，`audit.differences` 列出差异 |

查看 `audit.differences`。若结论不一致，记录两份目标和依赖，暂停复用有争议的证据。修改评分、动作守卫和输入域导致的失效范围见[证明规范](../language/proofs.md)。

## 4. 保存与恢复

```powershell
python -B -m frontends.agent --state agent-run.sqlite
```

使用同一状态库恢复任务。先核对任务身份、最新指针、未完成的请求及资源上限。恢复的输入仍须满足原任务权限。多进程和旧版本诊断详见[原协议记录](../legacy/p6/agent.md#4-保存与恢复)。

## 5. 从失败轨迹修复程序

```powershell
$state = Join-Path $env:TEMP ("orproof-" + [guid]::NewGuid().ToString() + ".sqlite")
python -B examples/agent/repair.py --state $state --pause
python -B examples/agent/repair.py --state $state --resume
```

第一次运行保留未关闭目标。第二次继续时，检查递减失败、提交的守卫、原反例能否重放及剩余义务。客户端应通过协议读取机器记录，不从自然语言摘要推断证明状态。

## 6. 用协议推导并核验性能界

```powershell
python -B examples/agent/research.py
```

使用 `analyze` 取得分析上界，`class_lower` 计算独立下界，核对比较基准和算法类后用 `check_tightness` 组合。通过 `research_report` 查看证据引用。`requires_kernel` 仍要求内核核验。具体前提见[紧性理论](../theory/algorithm-analysis.md)及[原请求和证据记录](../legacy/p6/agent.md#6-用协议推导并核验性能界)。

完成开发时按[维护清单](../implementation-plan.md#51-交付时如何维护文档)更新现有规范、指南、案例和状态，不为普通修订单独创建阶段文档。
