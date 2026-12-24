# Agent 修订与核验指南

> 写作日期：2026-12-25
>
> 范围：以 JSON Lines 查询目标、提交修改、重验、恢复中断并比较数学保证。

## 1. 开始一次修订

先读[文档权威性与冲突处理](../README.md#3-文档权威性与冲突处理)，确认原任务和验收基准。宿主固定问题、契约、信息权限、算法类、可编辑节点及可信策略。命令从仓库根目录运行。[协议入口](../../frontends/agent.py)每行接收一条 UTF-8 JSON 请求，返回一条响应。

消息含换行最多 65,536 字节，深度最多 64 层，值节点最多 8,192 个。入口在解码前检查[结构上限](commands.md#260-编译修订和重放统一任务)。超长消息会整行丢弃，收到拒绝后可继续发送下一条请求。启动时宿主提供的模型文件另按模块限额检查。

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

**分支权重修复。** [示例客户端](../../examples/agent/branch.py)收到 `E_CORRESPONDENCE` 和路径 `/patch/weights` 后，按当前叶节点的父路径定位授权请求中的唯一分支动作。核对来源指针和左右分支后，从该分支已有的权重数组读取长度。诊断里的 `expected` 只说明类型。来源或维度不符时停止修复，不额外消耗尝试次数。

**请求拒绝诊断。** 工作区使用 `orproof.diagnostic.v2`。客户端在本地保留待提交请求，通过返回的 `pointer` 在本地副本中修改对应字段。旧客户端应移除对 `diagnostic.request` 的依赖。校验失败不返还原请求。`expected` 和 `actual` 只提供种类或公开类型名，`source`、`path` 和 `pointer` 只保留可识别的结构路径，遇到未登记的字段可为空。无法定位时重新查询节点结构。

`goal` 标识当前会话中的一次拒绝，用于 `explain` 查询。相同的失败请求再次提交会生成新标识。`history` 和 `explain` 读取同一条脱敏记录。完整模型、成功操作的状态库和其他执行报告仍须由宿主控制访问。

普通工作区与分支搜索宿主遇到非法启动参数时，以退出码 2 在标准错误中报告 `E_ARGUMENT`。读取文件失败时以退出码 1 返回错误类别，不附带用户路径或参数值。分支搜索的拒绝响应也只保留错误码、结构位置和类型摘要。

## 3. 增量重验

```powershell
python -B examples/agent/audit.py
```

Table 3-1-1. 重验模式。

| `mode` | 行为 | 主要结果 |
| --- | --- | --- |
| `incremental` | 默认模式，核对上一份可用凭证 | `proof.reused_from` 标明复用来源 |
| `cold` | 不以缓存作证明依据，也不写入新回执 | 重新翻译并核验 |
| `audit` | 分别按上述两种模式检查同一修订 | `audit.cold` 保存独立结果，`audit.differences` 列出差异 |

**何时需要重新申请证明预算。** 独立重验已调用后端却超时或缺少完整审计时，本次结果为 `incomplete`，停止复用该模块。若执行本身正常，下一次只给 `modules=0` 会得到 `unknown`。给一次模块核验预算并通过后，后续请求才可复用。若本次独立重验仅因 `modules=0` 跳过，`audit.status` 仍是 `inconclusive`，相同依赖下已有的有效证明保留。规则、任务或信任策略变化会中断复用，切回原设置也需要重验。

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

## 7. 选择比例搜索动作

用[查询命令](commands.md#244-从比例保证反推程序和证明)读取 `parent`、`baseline` 和 `allowed`。每个动作引用相同的原始版本，按数组顺序比较相互独立的方案。`change_program` 使用初始下界，`provide_proof` 的 `add` 指向一个原有情景，`joint` 使用加强后的界重新推导费用阈值。宿主固定 `allow`、`fuel`、模型和比例。Agent 不能自行提交下界值、局部范围或替代契约。

未提供 `body` 时，程序改动由库生成。也可以为包含程序改动的动作附上语句数组。可读 `index`，只能写入新建的局部状态，须产生自然数 `picked`。固定出口再次检查取值范围与守卫，随后检查原模型上的可行性和费用。下面给出容量例中可放入 `body` 的条件更新。数字 20 来自初始费用上限 100 除以单位费用 5。

```json
[
  ["state", "picked", "index"],
  ["if", ["<", 100, ["*", 5, "index"]], [["update", [["picked", 20]]]], []]
]
```

`routes` 保存每条路线的动作、程序、界和比较。`graph.proposals` 区分 Agent 提交的代码和库生成的代码。`graph.nodes` 中 `apply/` 加规则名可查新增语句、实际执行、失败位置和费用。`saved_cost` 与 `raised_lower` 以原始方案为参照。未改进的方案会保留。单次搜索可用 `--replay` 重建整份报告。要继续前一轮尚未执行的规则，使用第 8 节的会话入口。

## 8. 中断恢复与累计预算

`python -B -m frontends.agent --gap examples/gap/capacity.json --state agent-run.sqlite --gap-budget 13` 启动一个比例研究会话。每条请求带 `schema` 值 `orproof.agent.v1`。每次写操作都要传最新回复中的 `cursor`。重启后先发 `inspect` 取得新游标。完整客户端见[分段运行示例](commands.md#245-中断和恢复比例研究会话)。

Table 8-1-1. 比例会话的主要操作及请求字段。

| 操作 | 需要提交的字段 | 返回内容 |
| --- | --- | --- |
| `inspect` | 可选 `revision` | 冻结模型、初始程序、可写位置、可选动作、当前计划与待用票据 |
| `apply` | `cursor`、`patch` | 按顺序追加备选路线，建立不可变的计划修订 |
| `undo` | `cursor`、`task`、`base` | 移动到父计划，保留已用预算和历史检查 |
| `check` | `cursor`、当前 `revision`，可选 `limits.rules` | 核验已执行部分，返回成本、可复用步数、完整报告与票据 |
| `resume` | `cursor`、`ticket`，可选 `limits.rules` | 从已核对的前缀继续，票据只可用一次 |
| `compare` | `base`、`revision` | 比较两个计划的最近结果、各路线费用、全域界和入选方案 |
| `history`、`report` | 前者无附加字段，后者传 `index` | 历史、预算和恢复开销，或指定检查报告 |
| `explain` | `index`、`goal` | 返回该次报告中指定图节点及其前提，如 `apply/route001` |
| `replay` | `cursor`、`index`、`digest` | 空缓存重算并比对，扣除该报告全部规则尝试数 |

`patch.schema` 为 `orproof.gap-patch.v1`，`task` 和 `base` 分别取回复的 `task` 和 `head`，`edits` 从 `result.allowed` 按优先顺序选取。可附第 7 节的 `body`。计划内的各条路线都以冻结的原程序为对照。一次编辑中的任一动作越权会拒绝整次编辑。`--writable` 不跟名称时锁定程序位置，证明改动仍须有宿主授权。

`--gap-budget` 控制累计规则尝试数，`--checks` 限制检查次数。`limits.rules` 只能分配剩余预算。`cost` 是本次新增工作，`report.work` 是该计划截至本轮的逻辑工作量。`history.recovery` 单列启动重建的开销。每轮 Lean 都重新核验已产生的目标。票据的 `pending` 为 `verification` 时，直接用 `resume` 重试证明，不填新增规则额度。即使规则余额为零也可以重试，但仍需剩余检查次数。协议回复 `ok` 表示请求已处理，只有 `report.status` 为 `proved` 且有相应 Lean 证据时才可报告数学保证成立。

恢复时宿主核对 `--gap-policy` 指定的策略版本、权限、预算、源码及任务身份。传入 `--expect-state` 可将日志和外部保存的检查点比对。未保存外部检查点时，内部一致性检查无法区分一份整体回滚的旧数据库与其当时的真实状态。

## 9. 对照实验的归因

使用[对照入口](commands.md#246-比较算法和证明成本)读取相同宿主的各组结果。`original` 保留原程序并尝试加强证明，`parameter` 额外允许单参数截断，`structure` 还能修改控制流。检索返回的 `proposal_only` 只允许尝试动作。按 `evidence.cells` 核对任务、配置与通过核验的结论，逐条检查 `result.rows` 中的 `saved_cost` 与 `raised_lower`，再按程序修订去重。一个解可以有多条证明。

报告程序改进时要同时列出新增达标、失去达标、共同达标三类样本，以及全部搜索工作和入选程序的执行步数。只在共同达标题上报告费用差。失败和超时保留在分母。独立实验的规则预算按组从头计费，不沿用第 8 节的会话检查点。

使用[重构对照](commands.md#247-比较自动重构与直接求界)时，`full` 表示启用精确仿射重构，`no_reformulation` 表示直接求界。两组冻结同一份程序计划。按 `trace.routes` 的 `bound` 找到 `trace.graph.nodes` 中对应的 `apply/` 节点。其 `evidence.reformulation.candidate` 保存收紧依据和变换，`report.terminal` 是目标模型的解，`report.transfer` 才包含原单位的下界。即使原费用比较合格，仍要核对 Lean 的 `ratio` 声明。不要把子问题的恢复点直接交给业务方。

完成开发时按[维护清单](../implementation-plan.md#51-交付时如何维护文档)更新现有规范、指南、案例和状态，不为普通修订单独创建阶段文档。

## 10. 固定契约下的分支修订

按[运行示例](commands.md#254-按权限修复分支证明)启动宿主。每行消息都使用 `orproof.agent.v1`。先发 `inspect`，从回复读取任务 `task`、当前证明回执 `head` 和写入游标 `cursor`。每次写入都将最新的 `head` 作为 `base`，原样带上 `task` 与 `cursor`。拒绝也可能消耗预算。撤销即使回到相同的 `head`，仍须更新游标。

Table 10-1-1. 固定分支会话的操作与计费。

| 操作 | 附加输入 | 结果和成本 |
| --- | --- | --- |
| `inspect` | 无 | 返回宿主策略、目标模型、条款、根候选和当前请求，不计费 |
| `apply` | 三个写入字段及 `patch` | 授权后扣一次尝试，申请切分还扣一次切分。重建数学证据，核验通过且全局界未退化才接纳新版本 |
| `check` | 三个写入字段 | 扣一次尝试，在空缓存中重建完整证明并比对当前回执 |
| `undo` | 三个写入字段 | 返回父版本，不返还尝试和切分，不可撤销初始树 |
| `report` | 无 | 返回可独立重验的当前 `receipt`，不计费 |

`obligations` 列出每个待证叶节点的 `path`、节点身份、乘子位置 `source`、祖先路径、目标模型已有界 `current`、所需界 `missing` 和当前可选动作 `allowed`。以下是[两变量示例](../language/modeling.md#64-固定契约和叶节点权限)的一次 `patch`。`source` 指向 `inspect` 的 `result` 内部，诊断路径指向对应请求字段。

```json
{"kind":"weights","path":"L","method":"provided","weights":[0,1]}
```

`weights` 动作也可以用 `dual`，此时省略乘子。`split` 动作另传 `variable` 与整数 `cut`，取值必须在返回区间内。使用 `provided` 时提交 `left` 与 `right`，使用 `reuse` 时沿用父乘子，使用 `dual` 时分别请求两侧证据。后端没有给出候选时沿用父乘子，`result.proof.fallback` 列出回退位置。未发生任何改变会返回 `E_UNCHANGED`。

`status` 是请求结果，`met` 是当前原保证是否成立。`remaining` 给出累计余额。越权、过期或非法切点在计费前拒绝。通过权限检查后，错误乘子、较弱的全局界或核验中断仍消耗已登记额度。此时 `pending` 保存未提交为新证明的请求，可在有余额时修改后重试。新尝试会替换它。额度耗尽仍能读取所有未证目标，`allowed` 为空。

重新启动后先读 `inspect`。宿主重建已提交证明，未完成请求不会自动执行。重启前的游标失效。多个进程竞争同一日志时，写入冲突返回 `E_STALE`。旧进程应重新加载日志再发起修订。日志与外部检查点的保管边界见[详细设计](../detailed-design.md#841-整数分支的受限修订)。

## 11. 自主选择分支与证明动作

按[对照命令](commands.md#255-比较自主分支搜索)先登记再运行。两组都使用第 10 节的 `inspect`、`apply` 和 `check`。选择器可以看到目标模型的方向、费用系数、约束系数和右端项，当前叶的乘子、区间、列号、可用编辑、已有界和所需界，以及剩余尝试次数。宿主不把实例名、当前可行解、可行费用、旧分支树或已知最优值传给选择器。两组的[选择规则](../detailed-design.md#682-从行乘子选择下一次切分)与预算在登记后固定。

读取报告时按 `traces` 中的 `arm` 区分策略，按 `history` 的顺序检查每个动作。`choice.reason` 给出差距、松弛点和选取依据，`choice.edit.column` 是从零开始的列号。`evidence` 为空值表示只有计费登记。空对象表示动作已完成且没有额外求解器证据。`after` 中的 `shortfall` 是原单位里到目标界还差多少，`gap` 是与当前可行值的距离，`open` 保存待证叶节点。

`stop` 为 `paused` 时可继续。`met` 表示保证成立并已复验，`reserve_check` 表示最后一次尝试用于复验，`no_candidate` 表示规则无法再提出新动作。`check_incomplete` 表示复验中断。后面三种均不能据此断言数学目标不可达。两组完整核验后，`comparison.original_gain` 为第二组相对第一组在原单位中的改善量，正数表示界更强，只有达标者进入 `qualified`。

`observations` 单独记录启动恢复、决策、后端调用、Lean 核验和诊断。`calls` 汇总实际进入求解检查的次数。`lean_ns` 合计各尝试返回的 Lean 时间，不含启动和重建成本。若进程在记录前退出，`missing` 标出没有观测的尝试，汇总只涵盖已记录部分。

## 12. 从部分确定的坐标选择切点

[扩展实验](commands.md#256-从局部取等条件选择分支)增加 `forced` 策略。原有两组选择器及其登记保持不变。执行端使用第 11 节相同的匿名反馈和权限。选择理由为 `forced_distance` 时，从 `trace.history` 读取 `choice.reason` 的[条件证据](../language/proofs.md#6-局部取等条件证据)。以 `choice.edit.column` 查找主元行，再按 `terms` 的序号查 `origins` 和 `equality.atoms`。

比较时 `against.ordered` 和 `against.fractional` 分别以旧组为第一项、新组为第二项。`original_gain` 为正表示新组改善了原单位的界。若 `qualified` 为空，两组均未满足原保证。`observations.conditional_checks` 另列本进程条件核验的耗时。`restored` 为真时，该次核验发生在重建阶段。其余条件核验计入控制器时间，不能再次加到总时间中。切分后核验全局界的时间仍记在 `lean_ns`。

需要判断分支理由是否符合当前叶节点时，按[独立核验命令](commands.md#257-核验叶节点与坐标证明)重放。先核对 `links` 中编辑前的分支回执、路径和乘子，再读 `coordinates`。`checked` 只说明该叶在未取整费用取等时必有这些坐标，且所选分数值排除了整数点取等。判断原保证是否满足仍须查看原报告的 `met` 和对照中的 `qualified`。例如 p0033 的两次理由都成立，但原保证仍未达到。

## 13. 方法实例与撤销

[研究宿主](../../frontends/branch_methods.py)在执行和重放时都先用匿名反馈检索候选，再和原选择器独立产生的动作比较。命令行入口用于重放。Python 宿主可通过 `ResearchHost.advance()` 在执行下一步前检查建议。当前适配器以原有选择规则为对照，不能从报告向选择器注入新策略。

[分支适配器](../../core/synthesis/branch_methods.py)先检索全部匹配方法，再为原实验保留 `forced_coordinate@1`。`forward` 为真说明两次检索在这个方法上得到一致结果。多路线选择见[第 16 节](#16-从保证生成加权覆盖路线)和 [M3 设计](../detailed-design.md#933-从目标选择多种研究方法)。

Table 13-1-1. `orproof.branch-methods.v1` 的阅读顺序。

| 字段 | 核对要点 |
| --- | --- |
| `registration`、`report`、`reference`、`versions` | 核对原登记、第三组报告、原两组报告和本次使用的研究代码 |
| `decisions[].queries` | 按路径读取目标、正向匹配结果、缺失前提和撤销原因。修复乘子或保留复验预算时可以没有方法实例 |
| `proposal` | 查看建议切分、两个新子目标和定理尚待证明的坐标前提。建议自身一直是 `proposal_only` |
| `instance`、`links` | 通过 `instance.link` 查找实际核验的 Lean 回执。只证明本叶整数点不能达到未取整界。局部界和原目标的达标情况另查 |
| `arms`、`against` | 按三组分别统计全部尝试。`finished` 为假时只完成计费登记。`fallback` 列出沿用旧乘子的项。超时等后端观测保留在 `observation`，不参与证明。`feasible_gain` 为空表示未搜索新可行解 |
| `dependencies` | 键名标识具体来源或记录。沿 `requires` 追溯引用，`revision` 标识该版本 |

[重放命令](commands.md#258-检索研究方法与追踪撤销影响)返回的 `impact` 与原回执分开。`withdrawn` 接受条目版本列表。`replace` 把来源键映射到替代内容，值为 `null` 可模拟移除非空来源。若只改一片叶的乘子，使用该实例的 `price` 键。`invalidated` 列出需要重做的实例，`retained` 列出本次变更未触及的实例，`causes` 逐项列出变更源。修改适用范围或提交新的任务时仍需重新核验。

## 14. 用任务声明提交修订

先按[统一任务命令](commands.md#260-编译修订和重放统一任务)读取 `task_ref`、`revision_ref`、`editable_nodes`、`goal_refs` 和 `origin_map`。宿主提供任务声明和准许导入的目录，Agent 只能提交修订。此入口面向本地受控研究，不提供操作系统级沙箱或身份认证。

[调度修改](../../examples/tasks/schedule-changes.json)用 `expression` 替换指定评分。原有的可选机器和契约不变。[背包修改](../../examples/tasks/pack-changes.json)用 `body` 替换授权的递归过程，调换最大值的两个参数。过程数量和签名保持不变。不能把评分修改伪装成契约更新。

`orproof.revise.v1` 的 `task` 和 `base` 分别取当前任务和父修订标识。`edits` 是同次提交的操作列表，每个位置最多修改一次。批次最多 32 次修订。重用旧父版本、越权位置或未经核对的引用都会使整次调用失败。若宿主需要改变契约或输入，重新装配任务，再从新任务的根修订开始。

读报告时先看 `history` 中失效、新增和保留的目标。`same_instance_claim` 只表示相邻修订的证明模块和决策相同。`proof.lemma` 指向本次实际使用的引理版本。检查 `execution.status` 和 `proof.status` 区分执行、证明与反例，不能仅凭 `replayed` 将未解目标标为通过。

核对[源输入回执](../language/proofs.md#9-统一任务的源输入回执)时，向量任务读取 `proof.source_check`，两期排程读取 `proof.original`。`sourceExit` 也可证明一次违例，须结合 `proof.status` 解读。排程无共同解时，`originalExit` 证明无解，不能据此逐情景换解或启动采购。

修订后先查看 `history[].dependencies` 中哪些过程实现受影响，再读[局部引理回执](../language/proofs.md#10-局部引理与失效范围)。按 `changed[].causes` 找到改动的语句或接口。对 `retry` 中的目标读取 `proof.local.goals` 的假设和结论。若没有可选动作，先看 `progress_or_fallback`。即使选择器在“存在合法动作”这一前提下成立，也不能替代动作存在性证明。

### 14.1 接入此前没有实现过的算法

每次提交新算法都先执行[冻结与接入规则](../implementation-plan.md#151-v02-五阶段开发与周末目标)。在干净候选上用 `python -B -m checks.freeze --expect "$ORPROOF_BASELINE"` 核对事先保存的清单，接入后再跑一次。比较 `changed`、`deleted`、`prohibited` 和 `additions`，逐项复核新增声明、证明源码和测试。源码一致不能代替 Lean 核验。若入口拒绝，把失败和所缺通用能力一起登记，先解决该缺口，再继续接入。

对于确定性标量程序，先试[自动核验](compose.md)。提交新的 ORProof 源文，保留原任务，核对计划列出的原契约、入口和行号。每段循环自行提供不变量与下降量。把计划和报告摘要分别留存。若入口不支持所需指令，记录缺少的通用规则。

先区分两种权限。修订入口可以替换宿主开放的选择守卫、评分表达式和辅助过程。若算法需要重写主过程，宿主须另行装配任务，保留原始问题、保证、输入和旧版标识。比较两版前核对契约、单位、动作范围、信息时点和计费方式。新任务不能沿用旧任务的签收结果。

1. **提交计算。** 用 ORProof 写出候选及恢复步骤。先检查空输入、并列、放弃和边界值，再运行[局部核验](commands.md#26518-检查跨循环的标记读取)。标记读取安全仍可能漏解。
2. **在证明前固定目标。** 用 [`family_evidence goal`](commands.md#26512-在提交证明前生成目标)从任务生成命题，保存义务标识。精确最大化需要同时证明返回值可达和任何可行解都不更优。列清从搜索空间回到原决策变量所需的引理。
3. **找出必须补的证明。** 先试已经核对的证明包。[搜索过程替换](../examples/facility-location.md#53-只换程序能否从扫描改成二分查找)只改程序。[两次扫描](../language/proofs.md#2218-两次扫描怎样证明最优性)另补了数学引理和连接具体指令的 Lean 证明。缺少一般推导时按前提和结论补引理。缺少语言语义时记录阻塞及所缺原语。不要在 Python 入口按算法名确认结论。
4. **分开验收各项主张。** 由宿主核对证明包、引用源码和摘要，在可信的本地环境[运行和重放](commands.md#26519-核对班次衔接的程序族)。比对义务标识、依赖和失败位置。至少试一次不影响正确性的变化和一次保持样例答案却破坏保证的变化。检查成本时单独验证计量单位与边界输入。

**先试用程序自己的断言。** 对单个顶层标量循环，用 `invariant` 写明每次回到入口仍成立的关系，`decreases` 给出非负且严格下降的度量。检查最后一次回到入口和零次执行。用[公共入口](../language/proofs.md#2222-循环次数未知时怎样直接使用程序断言)尝试证明每个返回点的可行性和对所有可行对手的比较。修改算法时更新任务的程序绑定。换模型时还须重新审查证明配置。沿用相同的证明文件也要重新生成命题并核对新义务。

**处理随输入增长的循环。** 对需要数学前缀函数的扫描，先写出处理前 $i$ 项后各寄存器的数学值，包括暂未使用的累加量。用 [`stack_stream`](../language/proofs.md#2221-只写前缀不变量怎样核对循环) 核对初态、每个守卫分支、下降量和下一次入口。连续扫描需分别给出不变量。若控制流改变而不变量仍成立，先用旧证明源文重新核对新程序。若状态含义也改变，保留仍适用的数学引理，另写新程序对应的证明。用[同一契约下的四份任务](commands.md#26521-用同一契约核对不同扫描程序)核查做法。

证明包包含可执行 Lean 源码。当前流程不向受限修订接口开放任意源码。即使定型栈程序的数学定理成立，源文翻译、宿主执行器及实际性能也各有独立的验证范围。

### 14.2 在冻结核验器上衔接多段循环

**先确认失败层次。** 在清单 167 上，`python -B -m frontends.compose examples/p7/sequence/queues-task.json` 返回 `E_CAPABILITY`，因为有两个循环。原 [ScalarWhile](../../library/p7/ScalarWhile.lean) 在第一段退出后尝试直接返回，不能接到第二个循环头。清单 168 已在[统一入口](compose.md#21-连续循环与跨任务复用)自动组合后继规则。以下保留手选配置的复核方法。[连续循环规则](../../library/p7/SequenceOptimal.lean)走已有的 `family_evidence` 入口，按真实后继指令选择再次进入归纳证明或核验返回。每段从上一段退出的机器状态开始，重新检查入口不变量、守卫、保持性和非负下降量。不能把上一段的下降量当成下一段的初值。

Table 14-2-1. 本次复用的组件边界。

| 组件 | 前提与读取 | 结果与写入 | 费用口径 |
| --- | --- | --- | --- |
| 标量循环 | 从实际循环头读取寄存器、断言和下降量，进入新段时无旧循环记录 | 每次回边重证断言及严格下降，退出时保留守卫为假的事实 | 包括最后一次守卫检查 |
| 条件与更新 | 从当前帧取守卫与右式，分支分别核验 | 只提交指令指定的写入，保留真实后继和路径 | 按实际路径计读、写、比较及指令 |
| 连续阶段 | 读取当前程序计数器和后继指令，下一段须重新满足入口条件 | 沿用同一组标量寄存器，最终返回仍须满足原契约 | 复用证明规则不减免程序实际执行费用 |

**复现。** 用已核对的本地 Lean 4.19.0 环境，从仓库根目录执行。先独立核对[源码清单](../legacy/README.md#172-研究引理调用审计)、[人员配置](../../library/p7/QueueStages.json)和[材料切割](../../library/p7/CutStages.json)两份配置与其中的 Lean 文件。报告保存到新的目录。以下命令用于 macOS 或 Linux。

```sh
base=c8f2c441bb97bcf17c91f4952ee6195edcf21b7068f3f04af6aa941b362b6757
queue=b291569dd9e59fde5f557d748ca2bc7f943e78f3e778acf7d3db126f7a172726
cut=a53cfda10912e22aa32a4049e973369745adf83e2b8d4af49138e95fc408e267
python -B -m checks.freeze --expect "$base"
mkdir -p .tools
out=$(mktemp -d .tools/sequence.XXXXXX)
for name in weak repair short queues batch
do
  python -B -m frontends.family_evidence run "examples/p7/sequence/$name-task.json" --baseline "$base" --profile QueueStages.json --profile-pin "$queue" --shared 6 --report "$out/$name.json"
done
python -B -m frontends.family_evidence run examples/p7/sequence/cut-task.json --baseline "$base" --profile CutStages.json --profile-pin "$cut" --shared 6 --report "$out/cut.json"
python -B -m unittest tests.test_p7_sequence
```

`recorded` 只表示报告已保存。另看 `typed_family`、`instance` 和 `cold`。重放时将 `run` 换为 `replay`，保留任务、配置、共享前缀、报告和基线，另用 `--expect` 提交独立留存的报告摘要。

**先看未解命题。** [断言不足版](../../examples/p7/sequence/weak.orp)和[补证版](../../examples/p7/sequence/repair.orp)接收两批人员需求 $a,b$，最多安排 12 人。雇用一人花费 2，每缺一人损失 5。命题中的 `v0`、`v1` 是两批需求，`v2` 是当前人数。用报告内的义务标识关联源码位置与依赖。

```sh
python -B - "$out/weak.json" <<'PY'
import json, sys
with open(sys.argv[1], encoding="utf8") as stream:
    task = json.load(stream)["task"]
for goal in task["proof"]["local"]["goals"]:
    if goal["status"] == "open":
        site = task["compiled"]["origin_map"][goal["obligation"]]
        print(site["line"], goal["kind"], goal["proposition"], goal["uses"])
PY
```

第 5 行只知道人数非负，推不出 $12-\mathrm{hired}\ge0$。第 7 行还需要 $\mathrm{hired}\le\min(12,a+b)$。因此给第一段加一条 `invariant hired <= min(12, a + b)` 就能同时关闭两个目标，计算过程不变。原 [queues](../../examples/p7/sequence/queues.orp) 使用更强的第一批人数上界。两种证明都成立，义务标识各自独立。

**再看反例。** [提前停止版](../../examples/p7/sequence/short.orp)的八个局部义务都通过，但第二段少处理一人。当 $a=0,b=1$ 时，返回 0 人花费 5，安排 1 人只需 2。完整最优性证明仍须开放。仅凭局部通过不能推断最终质量。三段[分批程序](../../examples/p7/sequence/batch.orp)在第二段加入条件分支。[切割程序](../../examples/p7/sequence/cut.orp)改为最大化 $5x+2y$，要求 $2x+y\le a$、$x\le b$ 且两种产量均为 0 到 8 的整数。两者使用同一份 Lean 入口。

当前规则只处理现有标量策略支持的连续顶层循环。任意嵌套和通用不变量合成仍未覆盖。两份配置分别绑定问题、单位和原始契约，不得相互替换。

## 15. 请求受限核验

由宿主按[受限环境步骤](commands.md#263-在受限环境中核验实例)部署。Agent 只提交一份 JSON 请求。不得指定文件、命令、密钥或用户身份。下例选择宿主已批准的修订序列。

```json
{"schema":"orproof.guarded-request.v1","case":"schedule","purpose":"verify_instance","operation":"run","expect":null}
```

收到 `verified` 后先检查 `claim`，它可以是 `proved` 或 `refuted`。要复核同一结论，保留原始 `evidence`，把 `operation` 改成 `replay`，将该标识填入 `expect`。`replayed` 表示完整报告与原证据相符。`rejected` 时按授权或版本问题交由宿主处理，禁止回退到普通命令。任何状态均不授予外发、修改或采用权限。

`busy` 表示宿主正在处理其他请求，`stopped` 表示宿主已停止核验。遇到任一状态均结束本次调用，保留脱敏请求标识。不要循环重试、改变工具链或切换路径。状态查询和[故障复位](commands.md#263-在受限环境中核验实例)由宿主负责，Agent 请求中不能携带状态目录或复位参数。

## 16. 从保证生成加权覆盖路线

从项目根目录运行。输入为[权重与边](../../examples/research/triangle.json)、[实例保证及编辑权限](../../examples/research/goal.json)和尝试预算。指定 `--goal` 即不读取现成的路线文件。不指定时仍可重放原有的人工对照。首次保存需使用新路径。

```powershell
python -B -m frontends.research --problem examples/research/triangle.json --goal examples/research/goal.json --budget 16 --save .tools/cover-goal.json
python -B -m frontends.research --problem examples/research/triangle.json --goal examples/research/goal.json --budget 16 --replay .tools/cover-goal.json
python -B -m frontends.research --goal examples/research/goal.json --budget 16 --withdraw round.0.optimal
python -B -m frontends.research --goal examples/research/goal.json --budget 16 --withdraw-entry coordinate_charge@1
```

检查 `discovery.matches` 的代入、缺失前提、阻塞来源及生成结果。第三条命令撤销实例证据，仍可看到受阻的舍入推导。第四条命令撤销目录组件，在生成前排除依赖该组件的路线。实例标识按实际生成顺序编号，换目录后应从报告重新读取。

`selected` 指最先关闭原目标的证明。`discovery.recommendation` 指通过原保证且费用最低的候选，费用相同时按候选标识排序。两者都不代表已证明全局最优。每次生成和每次证明图检查各计一次尝试，增广次数另记。预算不约束墙钟时间。发现模式只支持原预算冷重放，拒绝用 `--resume` 增加预算。当前仅支持已登记的两类算法和实例级两倍保证。

### 16.1 保留预算的自主研究会话

在配置好 Lean 的可信工作区按[清单 172](../legacy/README.md#172-研究引理调用审计)设置 `ORPROOF_BASELINE`。以下命令使用 POSIX shell。只传入[问题](../../examples/p7/session/graph.json)、[保证与权限](../../examples/research/goal.json)、总动作预算和冻结版本。每次保存使用新路径。两次读取时分别输入上一步独立保留的标准输出字段 `digest`。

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

按[清单 172](../legacy/README.md#172-研究引理调用审计)核对可信工作区并设置 `ORPROOF_BASELINE`。使用 Lean 4.19.0，在仓库根目录用 POSIX shell 运行。[请求](../../examples/p7/session/transfer.json)分别给出人员配置和材料切割的模型、实例、最优性契约及分析。两个目标都不指定程序，共用一个候选库。人工提示保存在 `hints`，本例为空。程序和搜索规则由开发者提供。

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

[实验入口](../../tests/p7/research_matrix.py)采用[算法对照](commands.md#246-比较算法和证明成本)的三组程序和[自动重构](commands.md#247-比较自动重构与直接求界)的仿射变换。每题三组程序各跑四种配置。完整组同时允许知识检索、自动重构与跨路线证明复用。其余组各关闭一项。只有结构组允许检索方法库，另外两组的关闭检索对照用于检查无关操作是否改变结果。

在可信的 POSIX 工作区配置 Python 3.11、Lean 4.19.0、Lake 与 `psutil`，确认可采样自己启动的子进程。以下命令先打印计划摘要。独立保留它，核对[输入及实验规则](../../tests/p7/research_matrix.py)后在 `read` 处输入。输出目录须为新路径。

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


**读取本轮存档。** 只整理[首轮回执](../../tests/p7/receipts/m3-matrix.json)时，使用下面的命令。输出须为新文件。重新执行时，只有在本地计划摘要与原登记相同时才能将存档用于严格重放。

```sh
python -B -m tests.p7.matrix_results tests/p7/receipts/m3-matrix.json --expect e510d0419d0dba683197b8b530b7985181464898940b034c1795193d2f15547d --output results.csv
```

### 16.4 在中断后按原授权续跑

按[清单 172](../legacy/README.md#172-研究引理调用审计)设置 `ORPROOF_BASELINE`。使用可信 POSIX 宿主，由宿主管理[授权书](../../examples/p7/session/grant.json)、状态目录和检查点。每个项目下的授权编号只初始化一次。同一授权必须一直使用原目录。不要向候选程序开放宿主命令或文件写权限。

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

授权中的 `engine` 也可取 `transfer`，此时 `request` 使用[迁移请求](../../examples/p7/session/transfer.json)的完整对象。宿主可在空闲时使用 `research_host revoke --expect "$latest"` 终止后续授权，变量 `latest` 使用最近的检查点。撤权不会抹除已发生的消耗。

### 16.5 汇总同版 M3 开发证据

先按[第 16.3 节](#163-以相同预算比较算法与三项消融)在当前版本独立运行并重放实验，保留两份不同的观测回执。以下命令沿用该节的 `work` 和首次运行的 `receipt`，依次读取第二份回执和首次汇总的 `digest`。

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

## 17. 复核 M4 跨领域迁移

**运行范围。** 在可信本地工作区使用 Python 3.11、psutil 7.2.2 和 Lean 4.19.0。用[源码清单 172](../legacy/README.md#172-研究引理调用审计)核对核心。实验按[迁移计划](../implementation-plan.md#17-m4-跨领域迁移分步计划)另行绑定实验程序、方法库、样本和预算。只使用有权处理的非敏感输入。报告会保留原始任务内容和执行轨迹。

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

将首次运行末行的 `receipt` 值交给 `read`。每次都用新目录。[统一入口](../../tests/p7/m4_transfer.py)逐题执行原程序、仅调参和允许结构修改三组。同一个模型使用相同的保证、方法库、可见信息、每组 64 次规则尝试、100000 燃料、120 秒、一个 Lean 线程和 4 GiB 采样阈值。计时范围为子进程生成到核验结束，不含外层收件与去重。采样无法提供内核硬限制。

`intake.json` 保留输入次序及拒绝原因。分组文件记录每次运行，`report.json` 汇总证明与资源观测。每组证明数的分母均为 `tasks`。只有前两组均为 `open` 且结构组为 `proved` 才列入 `structure_only`。三个组都由同一个 Lean 入口核验。重放比较全部确定性证据，独立保留计时和采样。缺失、污染、超时、无法核验或结构组未证时退出码为 2。进程意外终止时只保留已落盘的记录，缺失终报不能通过。

### 17.2 生成内部留出对照

[样本生成器](../../tests/p7/m4_sample.py)在核对计划摘要后抽种子，先保存种子，再生成 3、4、5 个二元变量的环形需求约束。每档一个实例，不按结果筛选。由 `draw.json` 取出种子可在新目录用 `--seed` 重建。

```bash
python -B -m tests.p7.m4_sample --plan "$plan" --output "$work/draw"
files=("$work/draw/task3.json" "$work/draw/task4.json" "$work/draw/task5.json")
batch=$(transfer --plan "$plan" --tasks "${files[@]}")
transfer --plan "$plan" --batch "$batch" --tasks "${files[@]}" --output "$work/sample"
read -r receipt
transfer --plan "$plan" --batch "$batch" --tasks "${files[@]}" \
  --output "$work/replay" --replay "$work/sample/report.json" --expect "$receipt"
```

**复现四组扩样。** 用[迁移台账](../development-status.md#17-m4-跨领域迁移台账)的四个种子按登记顺序重建。以下命令在新的 `work` 目录中执行，沿用上面的函数和计划变量。初次运行末行的回执对应本批次，不能换用三例试跑的摘要。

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

独立评估者在冻结后选题，记录时间、参与者、全部接触与尝试，独立保留计划、批次摘要和原始字节。将上节的文件数组换为评估者按登记次序提供的路径，省略生成步骤。不要提供答案、算法模板或引理提示。输入仅含 `model` 和 `ratio`，参见[示例](../../examples/p7/m4/B05.json)。当前限固定决策整数最小化，最多六个变量、64 个点、每份文件 64 KiB。其他输入仍登记为未解决。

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

在仓库根目录使用第 17.1 节的可信环境。新加入的 [Lean 声明](../../library/p7/DomainTransfer.lean)和[实验入口](../../tests/p7/m4_domains.py)改变了实验摘要。保留旧版记录，独立核对本版摘要再运行。命令使用 Bash，输出目录须为新路径。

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

**拒绝对照。** [破坏性测试](../../tests/test_p7_m4_domains.py)在内存中分别修改原时间窗、返回点、固定费、列池、日历、对偶价格、共同前缀与状态转移。每次都要看到相应声明在 Lean 中失败。将目标改成两倍保证会在装配时拒绝，因为本组只登记比率 1。此处实验仅覆盖表内公开输入，完整任务来源与独立性须按第 17.3 节另验。

### 17.6 重放七类符号迁移

先按[换机指南](commands.md#11-在新电脑恢复工作区)准备 Python、Lean 和 `formal/bridge` 的 Mathlib 缓存。以下命令在仓库根目录运行。每轮使用新目录，第一次成功后把回执作为第二次的预期值。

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

先看 `plan.json` 的源码与目标摘要，再看 `Search.lean` 的备选顺序及 `Search.log` 中的 `PICK`。例如比较 `direct` 与 `revisedLaw`，检查概率改变后的首阶段选择。在 `Proof.lean` 中核对 `choose_dispatch` 的参数，未来目的地只能在选定位置之后出现。核对 `report.json` 中的两份传递公理清单和 [七类记录](../development-status.md#172-m46-七类扩展迁移)。

`resources.json` 分列两轮 Lean 调用耗时、每组建模与定价耗时，单位为纳秒。三种表示均从相同的停靠点序列重新建模。费用相等是实验一致性检查，完整性另查 `pricing`、`originalCost` 与 `splitCost`。编译失败时查看对应的日志，搜索失败只说明当前候选未能证明目标。

### 17.7 冻结后选题与从头重放

[挑战入口](../../tests/p7/m4_challenge.py)沿用第 17.3 节的两字段输入。新路径限 64 KiB ASCII JSON、最多六个有界整数变量、完整情景、固定决策、可行性和最小化比率。使用已有 Z3 后端和 Lean 工具链。无需提交 Lean 声明、候选点、算法或答案。取值组合不受第 17.3 节的 64 点限制。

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

[同版入口](../../tests/p7/m4_review.py)重新读取九层要求、P7 工作包和安全首验表，在相同的冻结清单下运行三档规模、五类公开模型、七类扩展及定向场景。先准备前几节的工具链和进程采样权限。运行期间保持源文件与文档不变，不并行运行其他计时实验。

```bash
work=$(mktemp -d .tools/m4-review.XXXXXXXX)
pin=$(python -B -m tests.p7.m4_review)
printf '%s\n' "$work" "$pin"
python -B -m tests.p7.m4_review --plan "$pin" --output "$work/current"
```

`plan.json` 记录源码、文档、九层主责、全部安全项和各组预登记。依次检查 `scale/first/report.json`、`domains/comparison/report.json`、`domains/report.json`、`extensions/report.json` 以及 `scenarios.json`。顶层 `report.json` 绑定各组回执并列出未解项。定向场景没有覆盖的工作包不能据此判为失败或通过。两个实验采用同一输入时也要分别检查其量词、程序和定理。

如已有同一版本的完整普通回归通过回执，追加 `--regression 文件 --digest 文件的SHA256` 交给原回归检查器。失败、缺失或旧版回执不能签收。退出码 2 表示存在阻断项。独立选题、接触史、跨环境重放、层级评分和安全签收均由独立复核另行提供，入口不自动授予通过。S17 保持暂停。

### 17.10 用同一份原契约比较扫描和情景分离

第 17.9 节的五个公开输入各有一个情景。直接运行分离循环时，首次加入情景即加载全部约束。为了观察多次选择，再将同一模型逐行分组，保持变量、方向、费用和比率不变。只适用于全部情景共用同一决策的合取语义。下列对照不适用于期望目标或观测后可改变的动作。

在仓库根目录运行。每次建立新目录，不需要手写题目专用 Lean。最后一步对原始未拆分模型重新生成并核验命题。即使新分组上的证明通过，也须检查原模型的结果。

```bash
python -B - <<'PY'
from pathlib import Path
from tempfile import mkdtemp
from formal import kernel
from tests.p7 import m4_challenge as study, m4_transfer as public
from tests.p7.m4_symbolic import parse, encode, render

out = Path(mkdtemp(dir=".tools", prefix="public-cross-"))
print(out, study.build())
for key in public.CASES:
    model, ratio = parse((public.PUBLIC / (key+".json")).read_bytes())
    assert ratio == 1
    rules = [r for s in model["scenarios"] for r in s["rows"]]
    split = dict(model, scenarios=[dict(name=f"s{i}", rows=[r]) for i,r in enumerate(rules)])
    candidate, factor = parse(encode(dict(model=split, ratio=1)))
    for label, task in (("original", model), ("split", candidate)):
        result = study.trial(task, factor, "refine", out/f"{key}-{label}")
        study.save(out/f"{key}-{label}-report.json", result)
        print(key, label, result["status"], [s.get("cost") for s in result["history"]])
        if result["status"] != "accepted":
            continue
        source, names = render(model, ratio, result["history"][-1:])
        status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
        (out/f"{key}-{label}-host.lean").write_text(source, encoding="utf8")
        (out/f"{key}-{label}-host.log").write_text(log, encoding="utf8")
        print(key, label, "host", status)
PY
```

核对每次加入的情景和 `cut`、`progress` 声明。中间点的费用可能更低，但若违反尚未加入的约束，就不能作为原问题可行上界。最后重验只覆盖该点与原保证，未证明任意数据转换或整个提议过程的实现对应。

### 17.11 用同一入口运行新的 ORProof 策略

第 17.9 节的独立选题流程保持原状。以下为开发实验，复核源码为 `9465958`。先在仓库根目录激活项目环境，确认 `lean` 和 `lake` 指向 4.19.0。在同一个终端运行下列命令。

#### 17.11.1 单项执行

输入采用[公开模型](../../examples/p7/m4/B05.json)的格式。支持完整覆盖、共同决策、整数线性最小化和不小于 1 的比率。输入上限为 64 KiB、64 变量和 4096 个系数。文中的本地摘要用于复现，正式评估须在接触输入前登记摘要和接触史。

```bash
work=$(mktemp -d .tools/m4-control.XXXXXXXX)
task=examples/p7/m4/B05.json
digest=$(python -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$task")
python -B -m tests.p7.m4_close --output "$work/one" --input "$task" --digest "$digest" --program examples/p7/control/band.orp
```

输出目录须不存在。用 `--prior 上轮报告文件 上轮打印的摘要` 传入本入口的接触史，可重复指定。若提供历史报告，已接触的结构会被拒绝。六维及以下保持旧键。更高维度先归一化不等式方向和公因子，再按变量边界与系数排序。逐行排序丢失了跨行列对应，可能误拒不同模型。缺省不载入外部历史，单题成功不能认定为未见题。

[控制器](../../tests/p7/m4_control.py)调用现有 `program v1` 编译、执行和重放接口。可编辑[扫描](../../examples/p7/control/scan.orp)、[按违反行数分离](../../examples/p7/control/separate.orp)或[三次扫描选择情景](../../examples/p7/control/band.orp)。输入 `hits` 为违反行数，`gaps` 为违反量绝对值之和，`costs` 为原目标费用。索引从零开始。

- `loaded = 0` 时，每项代表一个情景。返回 0 提交当前点，返回 1 请求加载至多 64 个候选点，返回 `i + 2` 将第 i 个情景加入松弛问题。
- `loaded = 1` 时，每项代表一个候选点。返回 `i + 2` 提交第 i 个点。大盒会在展开前拒绝扫描。
- 分离时由宿主按目标方向取初始端点，执行松弛求解并反馈，至多每个情景加入一次。提交后必须在全部原始约束上证明保证。

查看 `run/execution.json` 中的决策、观测和控制流。查看 `run/report.json` 的 `attempts` 和同名 Lean 文件。小模型先用 `omega`，仅在明确的算术未证时切换到 `grind`。高维模型通过原始行的价格组合证明下界，尝试证明比率 1。线性松弛有间隙时可能无法闭合。出口码 2 表示未获证或拒绝输入。

[证明生成器](../../tests/p7/m4_codegen.py)只支持顺序循环、标量局部状态、条件分支、并行赋值、只读向量索引和有限算术运算。Lean 按本次执行的步数上限归约生成的控制流，检查索引域、循环不变量、秩和返回值，并从原模型重算反馈。分离还检查切割和缺失情景数递减。通用控制流义务、宿主求解实现和翻译正确性仍需单独证明。

#### 17.11.2 复现候选搜索和三档对照

```bash
python -B -m tests.p7.m4_close --output "$work/replay" --seed 373d6de150887f788616cd97e12660bb
```

省略种子时，入口写完 `plan.json` 后生成新开发样本。用 `inputs.json` 核对输入顺序和摘要。用 `report.json` 查看全部结果和接触记录。生成的程序保存在每个算例的策略目录内。搜索先在 12 道训练题上比较八个程序的修订次数，再对基线、单循环和双循环入选程序分别核验。训练得分不能直接授权返回候选解。

下列补充对照使用一个共享变量和三个需求组。对同一输入分别执行三种策略，比较 `moves`、`cost` 和原问题保证。

```bash
python -B - "$work" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
from tests.p7.m4_close import dense, save, single

out = Path(sys.argv[1])
model = dense(64)
model["objective"] = [10] + list(range(1, 64))
model["scenarios"] = []
for i, demands in enumerate(((7, 6, 5), (13, 12), (28,))):
    a = [1] + [int(j % 3 == i) for j in range(63)]
    rows = [dict(rule=f"d{k}", coefficients=a, sense="ge", rhs=b) for k, b in enumerate(demands)]
    model["scenarios"].append(dict(name=f"s{i}", rows=rows))
path = out/"shared.json"
save(path, dict(model=model, ratio=1))
digest = sha256(path.read_bytes()).hexdigest()
programs = [Path("examples/p7/control/separate.orp"), out/"replay/B07/gap/policy.orp",
            Path("examples/p7/control/band.orp")]
for i, source in enumerate(programs):
    single(out/f"shared{i}", path, digest, source)
PY
```

### 17.12 重放 M4.11 的求解请求与反馈

使用项目 Python 环境和 Lean 4.19.0。在仓库根目录执行。下列摘要来自公开文件，供开发重放。独立评估需要另行登记实际接触史。

```bash
work=$(mktemp -d .tools/m411.XXXXXXXX)
task=examples/p7/m4/B05.json
digest=$(python -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$task")
python -B -m tests.p7.m411 --input "$task" --digest "$digest" --output "$work/one"
```

[主程序](../../examples/p7/control/session.orp)与第 17.11 节的单轮策略使用不同的输入约定。程序初次收到空向量，返回 1 请求初始端点。之后每轮增加一个长度为 `loaded` 的反馈块，块内顺序与原情景一致。`n` 为已收到的向量总长，`hits`、`gaps` 和 `costs` 分别保存违反行数、违反量之和和原始费用。返回 `i + 2` 要求把情景 i 加入当前松弛并求解，返回 0 提交当前点。

[请求接口](../../tests/p7/m411.py)每次都用已收到的前缀从头运行程序。该设计允许在冻结运行时上重建状态，代价是重复执行前缀。不能用最后一次的步骤数代表总成本。每个请求均受本轮剩余时间和请求总数限制。初始点与求解目标取决于登记的保证。只求可行时使用常数目标，原始费用仍由原问题计算。比率任务必须重验原保证，求解失败不能自动改用可行性结论。

查看 `binding.json` 和 `report.json` 核对输入、版本、程序和证明尝试。查看 `execution.json` 中每个前缀的请求和反馈。Lean 文件中的 `transition` 核对控制流返回值，`prefixGoal` 从原模型重算反馈和已加入情景的可行性，并比较抽象策略选出的动作。终点的比率或可行性单独核验。

#### 17.12.1 生成新分支并重验

```bash
python -B -m tests.p7.m411_study --output "$work/study"
arm="$work/study/new0-candidate"
python -B -m tests.p7.m411 --input "$task" --digest "$digest" --program "$arm/algorithm.orp" --reference "$arm/report.json" --output "$work/edited"
```

可通过 `--seed` 重放 `draw.json` 中的种子。要复测登记的真实输入，在研究命令后加上 `--batch "$ORPROOF_MIPLIB_2017" --pilot "$ORPROOF_P0033"`，分别指向原登记目录和压缩文件。只使用本机已经具备的原始文件。程序按注册清单逐项核对来源，当前入口遇到未覆盖样本时保留报告并返回 2。

[结构搜索](../../tests/p7/m411_search.py)先在训练任务上尝试基本评分，再利用观察到的违反行数和违反量阈值生成嵌套分支。比较条件包括未完成数量、修订次数和树的大小。为检查迁移，另取训练动作与基线不同的最优分支程序。该组未必胜过基线。训练缓存只复用同题同序的松弛提议，测试重新求解。

`--reference` 只读上次回执中的评分树。重验会重新构造和证明引理，未指定时使用最大违反量。选择条件变化可能使原引理或参考动作失效。[程序族证明](../../library/p7/Feedback.lean)要求每个非空可采纳子问题的求解器满足其契约。它证明抽象策略的进度和终止，最优性、实际求解器的全输入正确性、宿主到 Lean 的完整编译对应需要其他证据。

### 17.13 重放 M4.12 的原生执行和整数界

在 POSIX 环境中准备支持溢出检查内建函数的 `/usr/bin/cc`、Lean 和项目 Python 环境。以下命令复用开发种子，每次写入新目录。两个环境变量分别指向已登记的 MIPLIB 2017 目录和 p0033 压缩文件。只运行算法实验时一并去掉两个数据参数。

```sh
work=$(mktemp -d .tools/m412.XXXXXXXX)
python -B -m tests.p7.m412 --output "$work/run" \
  --seed e168c903fde125bb51e03ba424b6426b \
  --batch "$ORPROOF_MIPLIB_2017" --pilot "$ORPROOF_P0033"
```

[实验入口](../../tests/p7/m412.py)先搜索再抽题。省略 `--seed` 会重新抽取开发题。核对 `version.json`、`search.json` 和 `draw.json` 中的冻结清单、候选、训练输入及抽题摘要。新抽题和种子重放都不能补作 M4.7 或 M4.8 的独立验收。

[原生执行器](../../tests/p7/m412_native.py)只处理单循环、标量状态和当前帧读取，使用有符号 64 位算术，反馈宽度为 1 到 64。查看各组的 `algorithm.orp`、`program.c`、`native.json` 与 `replay.json`。在线执行保留程序位置，将求解请求交给宿主。离线解释器从头重放各前缀，随后用 Lean 核验。控制耗时在相同反馈上交替测量七次，解释器包含出口检查。不要将两条路径的耗时差当作端到端加速。

[结构搜索](../../tests/p7/m412_search.py)在最多五个叶子的加乘表达式中按初始反馈去重。训练缓存只用于同题、同活动集和同一请求。优先减少失败、修订和运算次数，再取动作不同于基线的候选。查看 `report.json` 下的 `attempts` 和对应日志，检查失败及重试记录。

[整数界实验](../../tests/p7/m412_bounds.py)在各题目录保存证书和 Lean 审计日志。原模型上下界需除以 `scale`。`incidence_projection_only` 仅适用于投影，`unresolved` 保留排除原因。真实组只要有一题缺原模型证明，命令即返回 2。未提供真实数据的运行不计入该组。

### 17.14 重放 M4.13 的结构搜索和消融实验

沿用 17.13 的工具链和数据路径。在仓库根目录运行以下命令。省略两个数据参数可只跑算法实验，省略种子可重新抽取开发题。保留完整的输出目录，避免不同候选混用回执。

```sh
work=$(mktemp -d .tools/m413.XXXXXXXX)
python -B -m tests.p7.m413_study --output "$work/run" \
  --seed 81c54ac0a0ea4db2bf69d963287f111f \
  --batch "$ORPROOF_MIPLIB_2017" --pilot "$ORPROOF_P0033"
```

1. 在 `search.json` 中查看 [结构搜索](../../tests/p7/m413.py) 的训练结果和选定程序。先比较失败数，再比较求解请求数与累计输入行数之和，最后比较控制步数。该权重是实验选择，无法换算成实际求解时间。初始盒点和停止动作不计为求解请求。重复进入后续子问题的行按实际提交次数累计。
2. 在 `arms` 下查看 [命题发现](../../tests/p7/m413_infer.py) 的 `rejected` 和 `clauses`。反例为归纳步骤中的状态，可以是不可达状态。只有 Lean 检查过的命题才有证明效力。每个程序的 `foldAction` 将抽象归纳和实例动作联系起来。
3. 在 `draw.json` 中核对训练设计与各题的摘要。四个 `sample` 题各运行四组。`base` 为原结构，`loop` 改循环及位置编码，`partition` 只重组情景，`joint` 同时应用两项。三道 `wide` 题只运行原结构与联合方案。各组的 `grouped.json` 保留求解任务，`sourceRatio` 回到分组前的任务。
4. 在 `native.json` 和 `replay.json` 中核对各次请求。原生执行器单独保存各循环的度量。对形如 n 减游标的度量，下一帧到达时先补入新增的宽度，再检验是否严格下降。该实现支持当前帧的标量控制，不能读取任意历史帧。
5. 对真实组查看 `path.json`、`prices.json` 或 `tree.json` 及对应证书。整数点由[求解端](../../tests/p7/m413_integer.py)提出。对照 `improvedAllowed` 和 `improvedCost` 核对原模型可行性与费用。原模型证据不齐时进程返回 2，具体范围按各题的 `scope` 和 `status` 判断。

运行 `python -B -m unittest tests.test_p7_m413` 可单独复测嵌套循环、跨帧度量、缺失不变量、删行及错误费用。

### 17.15 把训练选出的结构迁移到登记的 MPS 对照题

先按 17.14 运行搜索。从该次 `draw.json` 取得 `design`，按此摘要绑定训练记录。下面命令沿用同一个 `work`。重跑搜索时计时可能变化，不能直接套用另一次搜索的摘要。

```sh
digest=$(python -B -c 'import json,sys; print(json.load(open(sys.argv[1]))["design"])' "$work/run/draw.json")
python -B -m tests.p7.m413_mps --design "$work/run/search.json" \
  --digest "$digest" --pilot "$ORPROOF_P0033" --output "$work/transfer"
```

[迁移入口](../../tests/p7/m413_mps.py)只读取两组策略参数。新运行重新构造程序、推导不变量、求解并生成 Lean 证据。原始 MPS 可行性及费用由 `RawTask.feasibleCost` 证明。另查 `transferred`，它要求原题与重组模型在所有点的约束判定和费用一致。即使同一决策在新旧模型都可行，改变约束仍可能破坏该证明。开发对照不提供最优性保证，不同运行的中间解和调用次数也可能不同。

### 17.16 复测 M4.14 的适用条件和误选代价

沿用 17.13 的编译环境。主实验使用 12 道历史训练题和 30 道生成题。先保存训练设计，再抽取开发输入并写入全部选择。以下命令使用历史种子复现比较。省略种子会重新抽题，省略两个数据参数可只运行开发题。

```sh
work=$(mktemp -d .tools/m414.XXXXXXXX)
python -B -m tests.p7.m414_study --output "$work/run" \
  --seed 9643e600611a11540c0ee56191cb5430 \
  --batch "$ORPROOF_MIPLIB_2017" --pilot "$ORPROOF_P0033"
```

包含真实组时，缺少原模型上下界的题会使命令返回 2。先检查 `report.json` 中的 `comparison.results` 和 `miplib.results`。失败、费用不同或超时的比较不能解释为收益。每次训练重算策略和证据，求解器的中间点、返回状态、运行时间和报告摘要可能变化。

1. 在 `design.json` 中检查 `plans`、训练记录 `records`、条件树 `policy` 和固定策略 `static`。分组后的累计行数加求解请求数是工作量指标。训练时优先减少失败，再最小化该指标，平局时比较控制步数。
2. 在 `predictions.json` 中检查输入摘要、分支路径和训练支持题数。`abandon` 保留原题分组，`adopt` 采用 M4.13 单行策略，`modify` 开头的策略重新生成分支并调整分组。每题对照去除重复策略。`regret` 表示选中方案比本题已比较方案中的最低工作量多出的数值。
3. 在各题目录核对 `algorithm.orp` 和 Lean 日志。分段评分方案的 `scoreCeiling`、`absorbing`、`jumpSound`、`skipExactly` 分别检查评分上界、任意后缀保持、触顶跳转和停止阈值的充要条件。
4. 对混合整数题查看 `witness.json` 中的候选轨迹和终止原因。分子向量用 `den` 还原，原始费用为 `cost / den`。证书报告中的上下界统一除以 `scale`。求解器返回 `cutoff_unknown` 只说明后续改进未决，已获证的区间单独保留。

使用上一步训练记录运行[全候选诊断](../../tests/p7/m414_diagnosis.py)。下列命令从该次预测文件读取设计摘要。单独复核历史设计时，须与台账记录的设计摘要比对。

```sh
digest=$(python -B -c 'import json,sys; print(json.load(open(sys.argv[1]))["design"])' "$work/run/predictions.json")
python -B -m tests.p7.m414_diagnosis --design "$work/run/design.json" \
  --digest "$digest" --output "$work/diagnosis"
```

诊断任务先固定选择，再执行全部候选。查看 `trials.json` 和报告中的 `failures`、`regrets`、`worst`。只有代价差最大的一对方案在 `chosen` 和 `best` 目录重新求解并交给 Lean。其余观测用于分析决策质量，不能充当数学验收。单独运行 `python -B -m unittest tests.test_p7_m414` 可检查分支、错误命题、变量类型和误选统计。

### 17.17 用已知算法和证明检查基础设施

准备 Lean 和本机 C 编译器。在仓库根目录运行以下命令，每次使用新的输出目录。

```bash
mkdir -p .tools
work=$(mktemp -d .tools/m415.XXXXXXXX)
python -B -m tests.p7.m415_audit --output "$work/full"
python -B -m unittest tests.test_p7_m415
```

先读 `report.json`。核对 `inventory`、两份 `controls` 的任务和程序身份、`family` 与 `without_library`。对照 `*-goals.json` 与 `*-proof.json` 区分义务和证明。再看 `census.json` 的 `library_imports`、`paths` 和 `programs`。静态导入路径需要结合调用条件复查。

单独检查反馈程序时，换入自己的两份输入。程序遵循 [compile_policy](../../tests/p7/m4_control.py) 的宿主契约。每帧给出等宽的 hits、gaps 和 costs，moves 从空前缀开始，每增加一帧给出一个预期动作。动作 0 结束会话。

```bash
python -B -m tests.p7.m415_audit --output "$work/trace" \
  --source examples/p7/audit/memory.orp --fixture examples/p7/audit/memory.json
```

若返回 2，先看 `trace.issue` 或未通过的对照。对照 `sites.json` 找出源行和义务，`calls.json` 只含已经与预期相符的前缀。修订后在新目录重跑。只有解释器重放和预期一致后才比较原生路径。Lean 对 `execution.lean` 的结论限于给定前缀的返回值。退出码 0 也保留 `agent=not_run` 和 `acceptance=open`。

### 17.18 复测过程调用和解恢复

先按上一节准备环境。下面的 [ORProof 程序](../../examples/p7/audit/procedure.orp)用带契约的过程返回动作。第 15 行的短路条件使越界读取不可达。把等号改成小于号后，首个非空前缀应在同一行报告 `E_INDEX`。

```bash
mkdir -p .tools
work=$(mktemp -d .tools/m415.XXXXXXXX)
python -B -m tests.p7.m415_audit --output "$work/calls" \
  --source examples/p7/audit/procedure.orp --fixture examples/p7/audit/memory.json
python -B -m unittest tests.test_p7_m415 tests.test_p7_m415_package
```

**提交数学定义和证明。** 使用本机审阅过的 Lean 源码。入口沿用 `formal.vector` 的本地库信任假设。Lean 构建可执行代码，摘要只绑定内容，不提供隔离。不要把未经审阅的外部源码直接交给该入口。

1. 任务方给出 [原题](../../examples/p7/audit/residual.json)和[目标谓词](../../library/p7/ResidualGoal.lean) `requirement : ORProof.Semantics.Task → Prop`。
2. 提交者按依赖顺序提供[定义及辅助引理](../../library/p7/Residual.lean)和[任务证明](../../library/p7/ResidualLemma.lean)。独立引理的出口为 `theorem extensionProof : requirement target`。入口从原题生成 `target`。
3. 需要原题最优解时，提供[恢复构造](../../library/p7/ResidualProof.lean) `solution : Solution (normalized target)`，同时指定待核对的原题解和目标值。可省略独立引理及其接口，参见[最大化实例](../../library/p7/ComplementProof.lean)。
4. 先生成 `scope.json` 和 `Replay.lean`，核对原题、目标、依赖次序、源码及生成的声明，再用同一摘要复核。每次输出到新目录。

```bash
set -- --task examples/p7/audit/residual.json \
  --interface library/p7/ResidualGoal.lean \
  --library library/p7/Residual.lean library/p7/ResidualProof.lean library/p7/ResidualLemma.lean \
  --point 3 6 --cost 12
pin=$(python -B -m tests.p7.m415_package "$@" --output "$work/review")
cat "$work/review/scope.json" "$work/review/Replay.lean"
```

审阅完毕后，在同一终端执行以下命令。

```bash
python -B -m tests.p7.m415_package "$@" --pin "$pin" --output "$work/result"
cat "$work/result/report.json"
```

只验证引理时，去掉 `ResidualProof.lean`、`--point 3 6` 和 `--cost 12`，重新生成摘要。在报告中核对 `scope.declarations` 和 `axioms`。只有 `extensionProof` 和对应宿主声明时，不产生最优性结论。证明失败时，用 `lean.log` 中的行号查询 `source_lines` 对应的库文件和源行。更改任务、依赖或提交内容后，重新审阅并核验。

### 17.19 核验扩展程序及展开前后的对应关系

在仓库根目录使用已配置的 Python、Lean 和本机 C 编译器。执行[扩展语法](../language/algorithms.md#6-在程序中声明引理求解子问题和恢复原解)的两个实例时，无需为每个实例另写 Lean 文件或 Python 适配器。

```bash
mkdir -p .tools
work=$(mktemp -d .tools/m415.XXXXXXXX)
d=examples/p7/audit
python -B -m tests.p7.m415_bridge --program "$d/dynamic.orp" --task "$d/residual.json" --output "$work/dynamic"
python -B -m tests.p7.m415_bridge --program "$d/shift.orp" --task "$d/complement.json" --output "$work/shift"
python -B -m tests.p7.m415_bridge --program "$d/dynamic.orp" --lemmas-only --output "$work/math"
python -B -m tests.p7.m415_audit --source "$d/recursive.orp" --fixture "$d/memory.json" --output "$work/feedback"
python -B -m unittest tests.test_p7_m415_bridge
```

先看 `report.json`，再查看展开为 v1 的 `program.json`、两份执行记录 `before.json` 和 `after.json`、证明文件 `Replay.lean` 与 `lean.log`。

- `instance_checked` 表示原题与对应义务均通过。使用 `solve` 时另核对 `children`。解释器的有限枚举上限设为 1，若其退出报告为 `unknown`，仍然保留原始记录。原题最优性须由 Lean 的 `original` 闭合。
- `lemmas_checked` 只说明该文件中声明的引理通过。该模式解析程序，不执行算法或核验原题。
- `trace_checked` 只覆盖反馈输入的给定前缀。这里的原生会话与上面的栈机证明分别记录。

在第一条核验命令中加上 `--depth 2` 并换用新目录，预期返回 2。查看 `issue.diagnostic` 中的 `E_BUDGET` 及递归调用位置。若出现 `E_RANK`，检查递减量和更新式。若子问题出现 `E_PRE`，先核对区间下界是否大于上界。修订后在新目录重新核验。

### 17.20 统一检查、执行和证明

从仓库根目录运行。使用[当前清单](../legacy/README.md#177-成本记录与二元原模型证明)固定版本。证明和证明重放需要 Lean。每次使用新输出目录，省略 `--output` 时命令会在 `.tools` 下分配目录。

```sh
work=$(mktemp -d)
d=examples/p7/audit
for action in check run prove
do
  python -B -m orproof "$action" --program "$d/dynamic.orp" --task "$d/residual.json" --output "$work/$action"
done
python -B -m orproof prove --program "$d/dynamic.orp" --task "$d/residual.json" --replay "$work/prove" --output "$work/replay"
python -B -m orproof lemmas --program "$d/dynamic.orp" --output "$work/math"
```

三个动作共享 `ir.json` 的修订标识。检查成功返回 `lowered`。执行返回 `executed`，得到 x 为 3、y 为 6。默认枚举预算为 1，退出检查仍为 `unknown`。证明返回 `instance_checked` 后，才有 Lean 核验的原题最优值 12。单独检查引理不会生成原题结论。

- 修改源码后用 `--previous "$work/check"` 查看 `report.json` 中的 `parent` 和 `changed`。这个比较不授予证明复用。用 `--replay` 时保持输入、动作和选项一致。入口重新生成并比对回执及相应产物，不执行旧目录里的 Lean 文件。
- 直接执行保留调用栈。用 `--fuel 4` 检查工作预算耗尽的位置。固定任务的执行或证明另加 `--compare-depth 8` 时才生成展开对照 `after.json`。超出深度返回 `E_BUDGET`，度量未递减返回 `E_RANK`。
- 常规程序接受文本或 v1 结构化 JSON。以下向量程序使用已有的受审引理库。只传入已经审查过的本地 Lean 文件。带导入关系的任务清单继续用 `python -B -m orproof task compile examples/tasks/pack-95.json`，保留原有清单格式。

```sh
printf '%s\n' '{"n":3}' > "$work/n.json"
python -B -m orproof prove --program examples/program/initialize.orp \
  --problem examples/initialize.json --contract examples/contracts/family_optimal.json \
  --analysis examples/analysis/initialize.json --data "$work/n.json" \
  --reviewed-lemma library/Initialize.lean --output "$work/family"
```

这里的 `family_checked` 对应已有向量程序族定理。带扩展声明和动态求解的实例证明仍限于给定模型。

### 17.21 核验动态整数子问题

使用[当前清单](../legacy/README.md#177-成本记录与二元原模型证明)和仓库中指定的 Lean 工具链。默认适配器依赖 [Z3](../../requirements-backend.txt)。`check` 只检查程序，`run` 先用 Lean 核验每个子问题的证据，`prove` 另外证明原题及解恢复。

```sh
work=$(mktemp -d)
d=examples/p7/audit
for action in check run prove
do
  python -B -m orproof "$action" --program "$d/coupled.orp" --task "$d/residual.json" --output "$work/$action"
done
python -B -m orproof prove --program "$d/coupled.orp" --task "$d/residual.json" --replay "$work/prove" --output "$work/replay"
python -B -m orproof prove --program "$d/offset.orp" --task "$d/complement.json" --output "$work/offset"
```

检查 `requests.json` 中的模型、参数、回复及审计结果。第一题从循环读取 9，返回 3 和 6。第二题对目标方向取反并加偏移，恢复结果为 8。查看 [语言说明](../language/algorithms.md#64-动态整数子问题)了解映射条件。

- `program.json` 在尚未求解处保留阻止继续执行的断言。每次从头执行到下一处断言，提取参数，核验通过才填入解。前缀步数单独记为 `prefix_steps`。每次前缀和最后一次运行各受 `--fuel` 限制。
- `Child0.lean` 核验第一个请求。后续调用按序编号。`specialized.json` 是填好解的程序。最后的 `Replay.lean` 证明栈机实际记录了相同的动态参数和返回值，并核验各子问题、投影、恢复和原题。重放会重新求解并比较记录，多个等价最优解也可能导致回执不一致。
- 外部程序用 `--solver /absolute/path/to/adapter` 指定。只执行自己信任的本地程序。每次调用从标准输入读一个 JSON 请求，向标准输出写一个 JSON 回复。默认 `--timeout-ms 10000` 按单次求解进程计时，包含启动，不含 Lean 证明。超时归为 `budget`，工具启动或进程异常归为 `tool_or_environment`。

[请求生成](../../orproof/integer.py)使用 `orproof.integer.v1`。请求包含 `id`、程序修订、调用序号、前缀摘要、时间预算和模型。`model.variables` 给出整数列顺序，`objective` 给出系数，`rows` 每行先给关系，再给系数和右端。`offset` 用于原题费用折算，不计入子目标。回复使用 `orproof.reply.v1`，包括与请求标识相等的 `request`、后端名称 `backend`、状态 `status` 和证据对象 `certificate`。

Table 17-21-1. 求解器返回状态

| 状态 | 证据字段 | 核验后的处理 |
| --- | --- | --- |
| `optimal` | 整数数组 `point` 和整数 `value` | 证明可行、目标相等和全局最优后继续 |
| `infeasible` | `method` 为 `omega` | Lean 重新证明不存在整数可行点，原题保持开放 |
| `unbounded` | 整数基点 `point` 和方向 `ray` | 对所有非负整数步长证明可行及持续改进，原题保持开放 |
| `unknown` | `reason` | 不生成数学结论 |

[适配器实现](../../orproof/solver.py)和[拒绝测试](../../tests/test_p7_integer.py)提供可运行对照。错误的请求标识、证据缺失和无法通过 Lean 的候选都会停止该次执行。

### 17.22 从失败程序到程序族重验

准备好 Lean 环境并固定[当前清单](../legacy/README.md#177-成本记录与二元原模型证明)。以下命令在 Bash 中运行。先单独检查[量词与集合声明](../language/algorithms.md#65-整数集合索引与量词)，再核验一份故意写错守卫的程序。

```bash
work=$(mktemp -d)
src=examples/p7/audit/quantified.orp
scalar=(--problem examples/step_capacity.json --analysis examples/analysis/increments.json --contract examples/contracts/family_optimal.json)
python -B -m orproof lemmas --program "$src" --output "$work/math"
python -B -m orproof prove "${scalar[@]}" --program examples/program/obligations/guard.orp --output "$work/bad"
```

最后一条命令预期退出码为 2。读取 `$work/bad/feedback.json`。按 `pending` 中的标识查找 `goals`，这里的 `progress` 要求在满足循环条件时存在可行动作。第 7 行把增量下限设为 2。当容量为 2 时，最多只能增加 1。重放见证给出 `E_NO_ACTION`。

```bash
python -B -m orproof prove "${scalar[@]}" --program "$src" --previous "$work/bad" --output "$work/good"
python -B -m orproof prove "${scalar[@]}" --program "$src" --previous "$work/bad" --replay "$work/good" --output "$work/replay"
```

修订文件把下限改回 1，并用索引函数表达资源消耗。查看 `$work/good/feedback.json`。两个数学引理和十条程序目标均通过。对同任务且能生成路径目标的旧程序，入口用旧中间表示重新定型和核验，只在本次进程内复用已接受的证明。随后另建冷启动证明器，比较去除工作记录后的结果。更换任务或超出路径后端范围时不报告这种复用。

Table 17-22-1. 反馈字段与修订方法

| 字段 | 说明 |
| --- | --- |
| `stage`、`issue`、`diagnostics` | 区分解析、定型、数学引理、程序族和重放等失败阶段。自动算术策略给出的可能反例仍需验证 |
| `goals`、`pending`、`bindings` | 按来源、分支路径、前提和目标查找待证条件。标量路径中 `p.i0` 对应 capacity，`s.v0` 对应 count |
| `witnesses` | 独立执行并重放得到的失败输入和轨迹摘要。可用 `--data` 提供一个具体输入。省略时仅对单整数参数尝试 0 至 12。没有找到见证时仍保留待证目标 |
| `declaration_changes`、`changes` | 前者跟踪声明和传递依赖，后者按路径位置区分保留、改变、增删和未解决的目标 |
| `work`、`cold_work`、`cold_checked` | 分别给出增量核验、冷启动和对照结果。命中数不计前序重验的成本，不能直接换算为提速比例 |
| `boundary` | 区分路径树、栈机执行与原生实现对应。程序族证明的细节另见 `family.json` |

用相同入口生成[向量程序族证明](../language/algorithms.md#66-全输入程序族证明)。这里无需提供实例或受审引理文件。

```bash
python -B -m orproof prove --program examples/program/obligations/select.orp \
  --problem examples/independent.json --contract examples/contracts/family_optimal.json \
  --analysis examples/analysis/select.json --output "$work/select"
python -B -m orproof prove --program examples/program/pack_scan.orp \
  --problem examples/knapsack.json --contract examples/contracts/family_feasible.json \
  --analysis examples/analysis/scan.json --output "$work/scan"
```

第一条命令核验最优性，第二条只核验可行性。只有 `family_checked` 时才采信对应程序族的证明和步数界。修改回执或反馈文件后，`--replay` 将拒绝重放。

### 17.23 按同版预算重建对照

使用[当前清单](../legacy/README.md#177-成本记录与二元原模型证明)、Lean 和 [Z3](../../requirements-backend.txt)。先冻结程序、测试、工具版本与预算，再选择种子。下方使用[本轮记录](../development-status.md#1717-m415-成本原模型与跨任务对照)的种子重放。输出放在源码清单之外，每次分配新目录。

```bash
mkdir -p .tools
work=$(mktemp -d .tools/controls.XXXXXXXX)
python -B -m tests.p7.u12 --freeze "$work/lock.json"
python -B -m tests.p7.u12 --freeze "$work/lock.json" --seed 486609777 \
  --output "$work/check"
python -B -m tests.p7.u12 --freeze "$work/lock.json" --seed 486609777 \
  --output "$work/rebuilt" --replay "$work/check"
```

[跨任务脚本](../../tests/p7/u12.py)先运行只有题面与保证的 C 组，再运行去掉引理的 B 组和带参考证明的 A 组。每个目录保存输入、生成程序、会话证据和成本。重放重新构造证明，只比较旧回执，不执行其中的代码。新题没有参考程序和证明，A、B 标记为 `not_supplied`。C 使用固定的联合整数建模脚本，不能据此为 Agent 打分。

**读取成本。** 上节各命令也会生成 `cost.json`。用 `status`、`issue` 和预算筛选同条件记录。每项的 `exclusive_ns` 之和为 `elapsed_ns`。对照根目录的 `costs.json` 已将会话时间拆成各阶段，避免再累加子目录时间。脚本构造时间为 `scripted_research`，缺少 Agent 观测时 `research_ns` 为 `null`。退出前能执行清理代码的中断可留下部分记录，强制终止后缺失的记录保持未知。耗时不参与确定性回执比较。

**原模型重验。** 按[原文登记](commands.md#2501-复核-miplib-2017-开发样本)准备输入，把环境变量 `MPS_DIR` 指向本地样本目录。以下命令只核验 glass-sc 和 cod105，不下载数据。

```bash
python -B -m tests.p7.u11 --directory "$MPS_DIR" --output "$work/original"
python -B -m tests.p7.u11 --directory "$MPS_DIR" --output "$work/again" \
  --replay "$work/original"
```

[原模型脚本](../../tests/p7/u11.py)先匹配预登记、压缩包和原文摘要，再生成候选点与计数证书。每题保留 `proposal.json`、`Replay.lean`、`lean.log` 与成本。仅在根目录 `report.json` 对应记录为 `accepted` 时读取上下界。投影界和未通过核验的候选不计入原问题结论。
