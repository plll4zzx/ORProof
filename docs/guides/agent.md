# Agent 修订与核验指南

> 写作日期：2026-12-27
>
> 范围：以 JSON Lines 查询目标、提交修改、重验、恢复中断并比较数学保证。

新程序使用 [orproof 统一命令](agent.md#1720-统一检查执行和证明)。[维护入口](maintenance.md)汇总依赖、版本与验收检查。下方带链接的章节标题通往相应专项命令。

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
base=1c9b23359f1586eee5e585a8e2febc0e39e53f1b77140c9117ad9d308bf7529c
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

## [16. 从保证生成加权覆盖路线](reference/sessions.md#16-从保证生成加权覆盖路线)

### [16.1 保留预算的自主研究会话](reference/sessions.md#161-保留预算的自主研究会话)

### [16.2 从未证条件生成引理并迁移程序结构](reference/sessions.md#162-从未证条件生成引理并迁移程序结构)

### [16.3 以相同预算比较算法与三项消融](reference/sessions.md#163-以相同预算比较算法与三项消融)

### [16.4 在中断后按原授权续跑](reference/sessions.md#164-在中断后按原授权续跑)

### [16.5 汇总同版 M3 开发证据](reference/sessions.md#165-汇总同版-m3-开发证据)

## 17. 复核 M4 跨领域迁移

**运行范围。** 在可信本地工作区使用 Python 3.11、psutil 7.2.2 和 Lean 4.19.0。用[源码清单 172](../legacy/README.md#172-研究引理调用审计)核对核心。实验按[迁移计划](../implementation-plan.md#17-m4-跨领域迁移分步计划)另行绑定实验程序、方法库、样本和预算。只使用有权处理的非敏感输入。报告会保留原始任务内容和执行轨迹。

### [17.1 冻结后运行公开对照](reference/transfer.md#171-冻结后运行公开对照)

### [17.2 生成内部留出对照](reference/transfer.md#172-生成内部留出对照)

### [17.3 接收外部候选](reference/transfer.md#173-接收外部候选)

### [17.4 在 Lean 中复核破坏性决策](reference/transfer.md#174-在-lean-中复核破坏性决策)

### [17.5 把领域决策和回溯结果带回原契约](reference/transfer.md#175-把领域决策和回溯结果带回原契约)

### [17.6 重放七类符号迁移](reference/transfer.md#176-重放七类符号迁移)

### [17.7 冻结后选题与从头重放](reference/transfer.md#177-冻结后选题与从头重放)

### [17.8 运行三档规模与消融对照](reference/transfer.md#178-运行三档规模与消融对照)

### [17.9 汇总 M4 同版证据](reference/transfer.md#179-汇总-m4-同版证据)

### [17.10 用同一份原契约比较扫描和情景分离](reference/studies.md#1710-用同一份原契约比较扫描和情景分离)

### [17.11 用同一入口运行新的 ORProof 策略](reference/studies.md#1711-用同一入口运行新的-orproof-策略)

#### [17.11.1 单项执行](reference/studies.md#17111-单项执行)

#### [17.11.2 复现候选搜索和三档对照](reference/studies.md#17112-复现候选搜索和三档对照)

### [17.12 重放 M4.11 的求解请求与反馈](reference/studies.md#1712-重放-m411-的求解请求与反馈)

#### [17.12.1 生成新分支并重验](reference/studies.md#17121-生成新分支并重验)

### [17.13 重放 M4.12 的原生执行和整数界](reference/studies.md#1713-重放-m412-的原生执行和整数界)

### [17.14 重放 M4.13 的结构搜索和消融实验](reference/studies.md#1714-重放-m413-的结构搜索和消融实验)

### [17.15 把训练选出的结构迁移到登记的 MPS 对照题](reference/studies.md#1715-把训练选出的结构迁移到登记的-mps-对照题)

### [17.16 复测 M4.14 的适用条件和误选代价](reference/studies.md#1716-复测-m414-的适用条件和误选代价)

### [17.17 用已知算法和证明检查基础设施](reference/studies.md#1717-用已知算法和证明检查基础设施)

### [17.18 复测过程调用和解恢复](reference/studies.md#1718-复测过程调用和解恢复)

### [17.19 核验扩展程序及展开前后的对应关系](reference/studies.md#1719-核验扩展程序及展开前后的对应关系)

### 17.20 统一检查、执行和证明

从仓库根目录运行。使用[当前清单](../legacy/README.md#234-研发方案与文档入口)固定版本。证明和证明重放需要 Lean。每次使用新输出目录，省略 `--output` 时命令会在 `.tools` 下分配目录。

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

这里的 `family_checked` 对应已有向量程序族定理。标量程序可用[区间求解和跨文件声明](#1725-复核数学模块和组合程序族)建立程序族证明。多变量动态整数求解仍限于给定模型。

### 17.21 核验动态整数子问题

使用[当前清单](../legacy/README.md#234-研发方案与文档入口)和仓库中指定的 Lean 工具链。默认适配器依赖 [Z3](../../requirements-backend.txt)。`check` 只检查程序，`run` 先用 Lean 核验每个子问题的证据，`prove` 另外证明原题及解恢复。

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

[请求生成](../../orproof/integer.py)使用 `orproof.integer.v1`。请求包含 `id`、程序修订、静态调用位置、前缀摘要、时间预算和模型。`model.variables` 给出整数列顺序，`objective` 给出系数，`rows` 每行先给关系，再给系数和右端。`offset` 用于原题费用折算，不计入子目标。回复使用 `orproof.reply.v1`，包括与请求标识相等的 `request`、后端名称 `backend`、状态 `status` 和证据对象 `certificate`。

Table 17-21-1. 求解器返回状态

| 状态 | 证据字段 | 核验后的处理 |
| --- | --- | --- |
| `optimal` | 整数数组 `point` 和整数 `value` | 证明可行、目标相等和全局最优后继续 |
| `infeasible` | `method` 为 `omega` | Lean 重新证明不存在整数可行点，原题保持开放 |
| `unbounded` | 整数基点 `point` 和方向 `ray` | 对所有非负整数步长证明可行及持续改进，原题保持开放 |
| `unknown` | `reason` | 不生成数学结论 |

[适配器实现](../../orproof/solver.py)和[拒绝测试](../../tests/test_p7_integer.py)提供可运行对照。错误的请求标识、证据缺失和无法通过 Lean 的候选都会停止该次执行。

### 17.22 从失败程序到程序族重验

准备好 Lean 环境并固定[当前清单](../legacy/README.md#234-研发方案与文档入口)。以下命令在 Bash 中运行。先单独检查[量词与集合声明](../language/algorithms.md#65-整数集合索引与量词)，再核验一份故意写错守卫的程序。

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

修订文件把下限改回 1，并用索引函数表达资源消耗。查看 `$work/good/feedback.json`。两个数学引理和十条程序目标均通过。对同任务且能生成路径目标的旧程序，入口用旧中间表示重新定型和核验，只在本次进程内复用已接受的证明。随后另建冷启动证明器，比较去除工作记录后的结果。更换任务、改变导入关系或改变程序所用声明的绑定时，路径后端全量核验。跨文件修改见[依赖复核](#1732-复核跨文件数学依赖)。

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

使用[当前清单](../legacy/README.md#234-研发方案与文档入口)、Lean 和 [Z3](../../requirements-backend.txt)。先冻结程序、测试、工具版本与预算，再选择种子。下方使用[本轮记录](../development-status.md#1717-m415-成本原模型与跨任务对照)的种子重放。输出放在源码清单之外，每次分配新目录。

```bash
mkdir -p .tools
work=$(mktemp -d .tools/controls.XXXXXXXX)
python -B -m experiments.cross_task --freeze "$work/lock.json"
python -B -m experiments.cross_task --freeze "$work/lock.json" --seed 486609777 \
  --output "$work/check"
python -B -m experiments.cross_task --freeze "$work/lock.json" --seed 486609777 \
  --output "$work/rebuilt" --replay "$work/check"
```

[跨任务脚本](../../experiments/cross_task.py)先运行只有题面与保证的 C 组，再运行去掉引理的 B 组和带参考证明的 A 组。每个目录保存输入、生成程序、会话证据和成本。重放重新构造证明，只比较旧回执，不执行其中的代码。新题没有参考程序和证明，A、B 标记为 `not_supplied`。C 使用固定的联合整数建模脚本，不能据此为 Agent 打分。

**读取成本。** 上节各命令也会生成 `cost.json`。用 `status`、`issue` 和预算筛选同条件记录。每项的 `exclusive_ns` 之和为 `elapsed_ns`。对照根目录的 `costs.json` 已将会话时间拆成各阶段，避免再累加子目录时间。脚本构造时间为 `scripted_research`，缺少 Agent 观测时 `research_ns` 为 `null`。退出前能执行清理代码的中断可留下部分记录，强制终止后缺失的记录保持未知。耗时不参与确定性回执比较。

**原模型重验。** 按[原文登记](commands.md#2501-复核-miplib-2017-开发样本)准备输入，把环境变量 `MPS_DIR` 指向本地样本目录。以下命令只核验 glass-sc 和 cod105，不下载数据。

```bash
python -B -m benchmarks.miplib.binary --directory "$MPS_DIR" --output "$work/original"
python -B -m benchmarks.miplib.binary --directory "$MPS_DIR" --output "$work/again" \
  --replay "$work/original"
```

[原模型脚本](../../benchmarks/miplib/binary.py)先匹配预登记、压缩包和原文摘要，再生成候选点与计数证书。每题保留 `proposal.json`、`Replay.lean`、`lean.log` 与成本。仅在根目录 `report.json` 对应记录为 `accepted` 时读取上下界。投影界和未通过核验的候选不计入原问题结论。

### 17.24 重放动态调用和多级恢复

按[当前基线](../legacy/README.md#234-研发方案与文档入口)配置环境。以下命令在仓库根目录用 Bash 执行。两个程序使用相同的[固定任务](../../examples/p7/audit/complement.json)。

```sh
base=examples/p7/audit
out=$(mktemp -d .tools/g123-XXXXXXXX)
python -B -m orproof prove --task "$base/complement.json" --program "$base/dispatch.orp" --request-limit 2 --output "$out/first"
python -B -m orproof prove --task "$base/complement.json" --program "$base/dispatch.orp" --request-limit 2 --replay "$out/first" --output "$out/replay"
python -B -m orproof prove --task "$base/complement.json" --program "$base/levels.orp" --output "$out/levels"
python -B -m unittest tests.test_p7_g123
```

1. 检查 `first/report.json` 的 `visits`。序列 [0, 0, 1] 表示三次访问、两次独立请求。每个编号指向 `children` 的一条记录。默认 `--request-limit` 为 64，调为 1 会在第二个不同请求前停止。每次求解仍受 `--timeout-ms` 约束，每次执行受 `--fuel` 约束。
2. 检查 `levels/requests.json`。唯一请求的 `parents` 按从外到内的顺序记录两层父模型，`model` 是待解的末层。查看 `levels/Replay.lean` 的逐层提升、投影、合成目标和原题结论。必须用 `prove` 才能核验[多级恢复](../language/algorithms.md#642-多级分解)。

### 17.25 复核数学模块和组合程序族

按[当前基线](../legacy/README.md#234-研发方案与文档入口)核对环境，在仓库根目录用 Bash、Python 3.11、Lean 和 Z3 执行。保留 [Batch.orp](../../examples/p7/audit/Batch.orp) 和 [Pairs.orp](../../examples/p7/audit/Pairs.orp) 与入口文件的相对位置。

```bash
base=examples/p7/audit
out=$(mktemp -d .tools/g456-XXXXXXXX)
args=(--problem examples/step_capacity.json --contract examples/contracts/family_optimal.json --analysis examples/analysis/increments.json)
python -B -m orproof lemmas --program "$base/Batch.orp" --output "$out/math"
for name in increments batches; do
  python -B -m orproof check "${args[@]}" --program "$base/$name.orp" --output "$out/$name-check"
  python -B -m orproof prove "${args[@]}" --program "$base/$name.orp" --output "$out/$name"
  python -B -m orproof prove "${args[@]}" --program "$base/$name.orp" --replay "$out/$name" --output "$out/$name-cold"
done
printf '%s\n' '{"capacity":5}' > "$out/input.json"
python -B -m orproof prove "${args[@]}" --program "$base/batches.orp" --data "$out/input.json" --output "$out/trial"
python -B -m orproof run "${args[@]}" --program "$base/batches.orp" --data "$out/input.json" --limit 100 --output "$out/run"
for name in recursive nested combined; do
  python -B -m orproof prove "${args[@]}" --program "examples/program/obligations/$name.orp" --data "$out/input.json" --output "$out/$name"
done
python -B -m unittest tests.test_p7_g456
```

1. 对照两个程序的 `ir.json`。两者应有相同的依赖原文和摘要、不同的程序与修订身份。检查 `Math.lean` 中的引理实例化与 `feedback.json` 中的导入链。
2. 打开 `batches/Family.lean`，核对各调用的 `requires`、各归纳位置的 `cut`、区间保证 `solverOptimal` 和执行对应 `executionFamily`。只有完成 Lean 审计的程序才能取得 `family_checked`。
3. 对照 `batches` 和 `trial` 的 `report.json`。前者没有请求轨迹，后者另有具体轨迹核验。`trial/family.json` 中应有决策 `x = 2`。两者的 `native_refinement` 均保持 `open`。后三份旧程序在同一实例上分别有 2、2、3 条合法路径。
4. 在临时目录复制模块与入口，修改依赖后用 `--previous` 查看变化。使用 `--replay` 指向旧回执应拒绝。[测试](../../tests/test_p7_g456.py)还覆盖缺失依赖、循环、冲突、错误前提与篡改程序或轨迹。

### 17.26 稀疏模型与增量重验

先按[当前基线](../legacy/README.md#234-研发方案与文档入口)设置环境变量。以下命令分别核对[整数模型](../../examples/p7/miplib/sparse-ip.json)和[松弛模型](../../examples/p7/miplib/sparse-lp.json)，再从输入重放。

```bash
out=$(mktemp -d)
ip=examples/p7/miplib/sparse-ip.json
lp=examples/p7/miplib/sparse-lp.json
python -B -m orproof sparse --model "$ip" --projection "$lp" --output "$out/pair"
python -B -m orproof sparse --model "$ip" --projection "$lp" --replay "$out/pair" --output "$out/replay"
```

检查 `report.json` 中 `original` 与 `projection` 的[证书](../language/algorithms.md#69-稀疏线性与整数证书)，目标分别为 2 和 3/2。`transfer` 保持 `unclaimed`。重放逐项核对输入、回执和生成的证明文件，不比较计时。自动提议若选中不同的等价证书，旧回执也会失配。

用[固定构造](../../tests/test_p7_g789.py)比较同一修订的两种核验方式。中间行系数加倍，对应乘子减半，其他行不变。

```bash
python -B - "$out" <<'PY'
import json, sys
from pathlib import Path
from tests.test_p7_g789 import chain
for n in (16, 128, 1024):
    for name, edit in (("old", False), ("new", True)):
        (Path(sys.argv[1]) / f"{n}-{name}.json").write_text(json.dumps(chain(n, edit)))
PY
for n in 16 128 1024; do
    python -B -m orproof sparse --previous "$out/$n-old.json" --model "$out/$n-new.json" \
        --budget 16777216 --output "$out/check-$n"
done
```

成功时 `cold_checked` 为真。`cost.json` 按父版、增量、全量分列，`--budget` 限制每次核验实际提交的 Lean 源码字节。`--timeout` 默认对每个 Z3 查询给出 10000 毫秒。若状态为 `open`，先查 `issue.stage` 和 `issue.reason`，编译失败时再看对应目录中的 `failure.log`。重试使用新目录。

### 17.27 分发研究输入与重验修订

[研究入口](../../orproof/research.py)使用 `orproof.research.v1` 输入包。组织者准备一个 JSON 对象，包含 `problem`、`contract`、`analysis` 三份完整声明、`data` 实例或 `null`、`budget` 和 `candidate`。适用范围沿用 `prove` 的标准问题与程序族证明。`budget` 包含正整数 `attempts`、`fuel`、`limit`。每条修订链最多 32 次提交，`fuel` 和 `limit` 用于已有执行和反例诊断。各组共用上限，编译时间和 Agent 推理成本另计。

候选对象包含入口名 `entry` 和从文件名到 UTF-8 源文的 `files`。提交完整快照，至多 128 个同目录 `.orp` 文件，源码合计不超过 1 MiB。文件名主体使用 ASCII 字母、数字和下划线，不能以数字开头。JSON 请求还受现有报告大小与深度限制。

Table 17-27-1. 组织者与外部进程分别使用的材料

| 操作 | 输入 | 输出和复核点 |
| --- | --- | --- |
| `--prepare` | 含完整参考的文件 | 组织者保留计划和三个摘要，单独发放各自的包和摘要 |
| `--packet` | 本组包和 `--expect` 指定的包摘要 | A 默认提交完整参考。B 只收到算法骨架，需补下降项和契约。C 从题目与保证出发。B、C 未提交时为 `not_submitted` |
| `--candidate` 和 `--previous` | 新候选和同组父目录 | 每次用新目录。按序读取 `history.json` 和各次的 `proof/feedback.json`，核对 `parent`、`first_failure` 及剩余次数 |
| `--replay` | 本组原回执目录和已固定的包 | 从输入重建历史，包括开放目标。内容不符返回 `receipt mismatch` |
| `--compare` | 组织者原始参考、计划摘要与依次排列的 A、B、C 目录 | 冷重建三组，检查 `reference_checked`、`algorithm_controlled` 和 `observations` |

以下 Bash 命令在仓库根目录重放[固定输入](../../tests/test_p7_research_api.py)。先按[清单 228](../legacy/README.md#228-二元变量界)设置环境。示例由同一个开发进程组织，不得将生成所有候选的脚本或参考目录发给独立受测者。

```bash
set -e
out=$(mktemp -d .tools/research-XXXXXXXX)
echo "$out"
python -B - "$out" <<'PY'
from pathlib import Path
import json, sys
from tests.test_p7_research_api import reference, trial
out = Path(sys.argv[1])
for name, obj in (("ref",reference()), ("first",trial()), ("next",trial(True))):
    (out/(name+".json")).write_text(json.dumps(obj))
PY
research() { python -B -m orproof research "$@"; }
research --prepare "$out/ref.json" --output "$out/issued" > "$out/ids.json"
cat "$out/ids.json"
python -B - "$out" <<'PY'
from pathlib import Path
import json, sys
from tests.test_p7_research_api import ranks
out = Path(sys.argv[1])
b = json.loads((out/"issued/B.json").read_text())
(out/"ranks.json").write_text(json.dumps(ranks(b["given"])))
PY
research_id() {
    python -B -c 'import json,sys; r=json.load(open(sys.argv[1])); k=sys.argv[2]; print(r["plan"] if k=="plan" else r["packets"][k])' "$out/ids.json" "$1"
}
research --packet "$out/issued/A.json" --expect "$(research_id A)" --output "$out/A"
research --packet "$out/issued/B.json" --expect "$(research_id B)" --candidate "$out/ranks.json" --output "$out/B" || test $? -eq 2
research --packet "$out/issued/C.json" --expect "$(research_id C)" --candidate "$out/first.json" --output "$out/C0" || test $? -eq 2
research --packet "$out/issued/C.json" --expect "$(research_id C)" --previous "$out/C0" --candidate "$out/next.json" --output "$out/C"
research --compare "$out/ref.json" --expect "$(research_id plan)" --receipts "$out/A" "$out/B" "$out/C" --output "$out/comparison"
```

B 和 C 的首次提交预期退出码为 2。核对 B 的 `E_INVARIANT`、C 的 `Price.orp` 第 3 行以及最后的 `replayed`。打开 `C/1/proof/family.json` 中 `observations` 的 `paths`，容量 5 时应为 `x = 2`。重放已修订的 C 组可执行以下命令。

```bash
research --packet "$out/issued/C.json" --expect "$(research_id C)" --replay "$out/C" --output "$out/cold"
```

修订链预算不防止重新开链。组织者需另行登记首次尝试、外部资源消耗和所有分支。对照结果保留 `attribution=undetermined`，固定输入不能说明 Agent 能否独立发现程序或证明。

### 17.28 同版证据汇总

[汇总程序](../../checks/m416.py)冻结测试清单和源码内的预算参数。先用 `--plan` 查看摘要，再与[本版记录](../development-status.md#150-m417-完整行索引与联合证明)核对。环境不同需要独立登记新计划。每次使用空白输出路径。

```bash
python -B -m checks.m416 --plan
plan=afffc7eceb04058f22b657f4d9c38fed8df80786c2194d831b6257484dac7bb6
audit=$(mktemp -d .tools/m416-XXXXXXXX)
python -B -m checks.m416 --expect "$plan" --output "$audit/run"
```

单独保存命令打印的 `digest`。复查时输入同次运行独立保存的摘要，换版后单独核对新记录。

```bash
read -r digest
python -B -m checks.m416 --expect "$plan" --verify "$audit/run" --digest "$digest"
```

`--verify` 重建计划、核对测试集合与各组回执并重算汇总。实际重跑使用新路径执行 `--output`。`cost.json` 单列各组耗时，未计入确定性报告摘要。`coverage` 给出组级证据，`pending` 列出缺项。完整回归、九层评分和独立复核仍需分别提供证据。

### 17.29 复核不变式修改

先完成[同题重放](#1727-分发研究输入与重验修订)。保留首次 B 组目录，用两个新目录分别记录诊断分支。以下命令沿用上文的 Bash 函数和 `out`。同一上限下只允许沿一条链继续提交，两个分支均单列为开发实验。

```bash
python -B - "$out" <<'PY'
from pathlib import Path
import json, sys
out = Path(sys.argv[1])
for name in ("weak", "strong"):
    b = json.loads((out/"ranks.json").read_text())
    source = b["files"]["batches.orp"]
    contract = '''  requires 0 <= slots and 0 <= room
  ensures result <= slots
  ensures 2 * result <= room
  ensures room < 2 * result + 2 or result == slots
  decreases slots'''
    source = source.replace("  decreases slots", contract)
    outer = "invariant 0 <= count"
    inner = "invariant 0 <= used"
    if name == "strong":
        outer += " invariant count <= 7 invariant used <= capacity invariant used == 2 * count"
        inner += " invariant used <= target invariant target <= capacity invariant target == 2 * (count + batch)"
        inner += " invariant 1 <= batch invariant count + batch <= 7"
    for rank, claims in (("7 - count", outer), ("target - used", inner)):
        end = " decreases " + rank
        source = source.replace(end, " " + claims + end)
    b["files"]["batches.orp"] = source
    (out/(name+".json")).write_text(json.dumps(b))
PY
for name in weak strong; do
    research --packet "$out/issued/B.json" --expect "$(research_id B)" --previous "$out/B" \
        --candidate "$out/$name.json" --output "$out/$name" || test "$name" = weak
done
```

对照各目录 `report.json` 的 `attempts[1]` 与 `1/proof/feedback.json`。两条链首个错误相同，新提交的 `same_algorithm` 均为真。弱版有开放目标，强版取得 `family_checked`。未发现反例不代表完成全输入证明。

### 17.30 定位开放目标并重验

先按[清单 228](../legacy/README.md#228-二元变量界)设置环境。以下 Bash 命令从[同一个程序](../../tests/test_p7_cut_feedback.py)生成两个版本。仅改变不变式，保留循环、递归、调用、求解和实例。第一次与最后一次预期返回 `open`，中间修订和重放应为 `family_checked`。

```bash
set -e
out=$(mktemp -d .tools/cut-feedback-XXXXXXXX)
echo "$out"
python -B - "$out" <<'PY'
from pathlib import Path
import sys
from tests.test_p7_cut_feedback import annotated
out = Path(sys.argv[1])
for name, strong in (("weak", False), ("strong", True)):
    folder = out/name
    folder.mkdir()
    for file, text in annotated(strong).items():
        (folder/file).write_text(text, encoding="utf8")
(out/"case.json").write_text('{"capacity":5}')
PY
prove_cuts() {
    python -B -m orproof prove --problem examples/step_capacity.json \
        --contract examples/contracts/family_optimal.json --analysis examples/analysis/increments.json \
        --limit 100 --data "$out/case.json" "$@"
}
prove_cuts --program "$out/weak/batches.orp" --output "$out/before" || test $? -eq 2
prove_cuts --program "$out/strong/batches.orp" --previous "$out/before" --output "$out/after"
prove_cuts --program "$out/strong/batches.orp" --previous "$out/before" --replay "$out/after" --output "$out/replay"
prove_cuts --program "$out/weak/batches.orp" --previous "$out/after" --output "$out/reverse" || test $? -eq 2
```

按下列次序检查 `before/feedback.json`。

1. 先看 `classification`、`witnesses` 和 `direct`。本例为 `proof_open`，没有得到具体反例，首个直接失败为 `cut0`。能定位未完成的分支仍不足以断定命题为假。
2. 在 `goals` 中找到 `kind` 为 `cut0` 的项。`owner` 记录算法入口，`source` 指向第 23 行的返回语句。两条 `branches` 中的 `steps` 经第 16 行外层循环到达返回处。`hypotheses`、`target` 是 Lean 的实际前提和结论，`lean_line`、`lean_column` 是生成文件位置。按 `bindings` 将 `p.i0` 对回 `capacity`，在过程 `Pack` 中将 `v0`、`v1` 对回 `count`、`used`。
3. 查看 `proof_graph`。`depends` 是声明依赖，`blocked_by` 给出现在阻断该节点的直接上游。`localCuts` 受 `cut0` 阻断，`familyBound` 和 `solverOptimal` 依赖 `localCuts`，`executionFamily` 再依赖 `familyBound`。`contracts` 给出局部证明用到的过程或循环编号。调用契约与引用已证定理分开记录。
4. 检查 `after/feedback.json` 中的 `work.hits`、`work.changed` 和 `cold_checked`。本例复用 `requires3_3`、`cut3`、`cut4`。`parent_bytes` 为重建可复用部分的字节数，`submitted_bytes` 为新根模块字节数，`cold_work` 单列全量核验。不能只按命中数量推算总耗时。检查 `reverse` 确认原来的开放分支再次出现。

图中箭头由被引用的定理指向使用它的定理。只画出该样例的主要依赖。`entryValid` 和 `segments` 各自有局部审计记录，仍不足以完成依赖 `cut0` 的结论。

```mermaid
flowchart LR
  A["cut0 直接失败"] --> B["localCuts 受阻"]
  C["cut1 至 cut4 局部审计"] --> B
  B --> D["familyBound 受阻"]
  B --> E["solverOptimal 受阻"]
  F["entryValid 局部审计"] --> D
  D --> G["executionFamily 受阻"]
  H["segments 局部审计"] --> G
```

Fig. 17-30-1. 弱不变式下的证明依赖与受阻链

Table 17-30-1. 组合程序与数学引理的反馈状态

| 状态 | 含义 | 下一步 |
| --- | --- | --- |
| `direct_failure` | Lean 在该声明内报告错误 | 读取 `errors` 和 `branches`，核对变量、量词与假设 |
| `blocked` | 在已记录依赖链上观察到上游失败传播 | 先查 `blocked_by`，修订后重验 |
| `locally_audited` | 整体失败，但本项与宿主对应声明有完整的局部公理记录 | 不得据此签收或加载旧二进制 |
| `unknown` | 缺少足够审计或归因信息 | 查看工具输出和资源上限 |
| `proved` | 相应证明模块已通过核验 | 仍需检查任务、修订和整体状态 |

`pending` 包括直接失败、受阻和证据不足的目标。`direct`、`blocked` 和 `unknown` 可用于分开安排修订。若 `classification` 为 `missing_annotation`，先补齐源语言要求的声明。`counterexample` 对应具体反例，`potential_search` 表示势函数搜索未完成，`unsupported`、`budget`、`tool_or_environment` 和 `evidence` 分别提示能力边界、资源、工具及回执问题。固定任务的子求解器沿用原分类。未归因时保留 `undetermined`。

只有程序族根结论、宿主检查和适用的独立重验都满足现有核验条件时，才使用程序族保证。分支定位和依赖分类属于诊断信息，不能替代 Lean 证明。

### 17.31 对照动作分支和实际反例

[多动作测试](../../tests/test_p7_cut_feedback.py)允许选择 0 或 1，两者均可用。第一份候选在动作 1 时直接返回 0，其他情况下按容量分段。第二份候选对两个动作都按容量分段。用同一份全动作契约核对。

```bash
python -B -m unittest -v tests.test_p7_cut_feedback.Feedback.test_alternative_return_and_impossible_fallback
```

在错误候选的 `report.json` 中查看 `issue.branches`。`actions` 逐项给出选择指令的定型路径与动作编号，`path` 和 `source` 给出失败发生位置。`feedback.json` 的 `witnesses` 来自另外的实例执行。分支中的动作记录只说明当前待证条件沿哪条路径展开。判断路径是否在具体输入上可达，要再看实例证据。不能因求解某个允许动作失败而改用只证明默认动作的契约。

### 17.32 复核跨文件数学依赖

先按[清单 228](../legacy/README.md#228-二元变量界)固定环境。以下 Bash 命令在副本中把 `space` 的函数体从 `2 * n` 改成 `n + n`。父版只做定型，证明必须从本轮生成的内容开始核验。

```bash
out=$(mktemp -d .tools/math-change-XXXXXXXX)
echo "$out"
cp examples/p7/audit/{Batch,Pairs,batches}.orp "$out/"
args=(--program "$out/batches.orp" --problem examples/step_capacity.json --contract examples/contracts/family_optimal.json --analysis examples/analysis/increments.json)
python -B -m orproof check "${args[@]}" --output "$out/base"
sed 's/2 \* n/n + n/' examples/p7/audit/Pairs.orp > "$out/Pairs.orp"
python -B -m orproof prove "${args[@]}" --previous "$out/base" --output "$out/new"
python -B - "$out/new/feedback.json" <<'PY'
import json, sys
f = json.load(open(sys.argv[1]))
print(f["status"],f["math_work"],f["work"]["hits"],f["cold_checked"])
PY
```

预期 `family_checked`。`math_work.changed` 列出 `space`、`grows`、`extra`。数学层没有共同声明，只做全量核验，`math_work.cold_checked` 为假。程序层只命中 `cut4`，与独立全量核验一致，顶层 `cold_checked` 为真。对照 `ir.json` 的 `modules`、入口的 `uses` 和 `feedback.json` 的 `proof_graph` 可以从一处程序引用追到定义。

```bash
python -B -m unittest -v tests.test_p7_math_modules
```

[四组对照](../../tests/test_p7_math_modules.py)还覆盖插入声明后的编号变化、前提修改、无关引理、展开不变的函数改写和失败传播。`math_work.hits` 来自本轮临时模块的实际导入。`parent_bytes` 统计共享部分，`submitted_bytes` 统计根模块，`cold_bytes` 统计另行全量核验的输入。观察总成本时还要计入共享部分编译和工具启动。复查旧修订时保持 `--previous` 与原调用一致，`--replay` 仍要求完整修订身份匹配。

### 17.33 复核共享批次失败隔离

先按[清单 228](../legacy/README.md#228-二元变量界)配置环境。以下 Bash 命令从[跨文件用例](../../tests/test_p7_isolation.py)生成父版，只修改一条无关引理。两次命令都会因 `bad` 未证而返回 2。保留失败目录。

```bash
out=$(mktemp -d .tools/isolate-XXXXXXXX)
echo "$out"
python -B - "$out" <<'PY'
from pathlib import Path
import sys
from tests.test_p7_isolation import BASE, ENTRY
p = Path(sys.argv[1])
(p/"Shared.orp").write_text(BASE)
(p/"Trial.orp").write_text(ENTRY)
PY
python -B -m orproof lemmas --program "$out/Trial.orp" --output "$out/parent" || test "$?" = 2
sed 's/n == n/n <= n/' "$out/Trial.orp" > "$out/edit"
mv "$out/edit" "$out/Trial.orp"
python -B -m orproof lemmas --program "$out/Trial.orp" --previous "$out/parent" --shared-policy compare --output "$out/runs" || test "$?" = 2
python -B - "$out/runs/comparison.json" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    comparison = json.load(f)
for policy in ("cold","batch","isolate"):
    row = comparison["policies"][policy]
    print(policy,row["modules"]["count"],row["modules"]["submitted_bytes"],
          round(row["elapsed_ns"]/1e9,3),row["math_hits"])
PY
```

`comparison.json` 分别记录 `cold`、`batch` 和 `isolate`。三者使用相同的父版、修订和输入预算。每个子目录包含独立回执。单独重跑某项时，把 `compare` 替换为对应策略并使用新目录。默认策略为 `isolate`。成本汇总适用于数学与组合程序核验，其他后端的独立证明成本未纳入这一接口。

在 `runs/isolate/feedback.json` 中核对 `direct`、`blocked` 和 `math_work`。`bad` 直接失败，`dependent` 受阻，`twice`、`good` 和 `separate` 命中。`attempts` 中首个批次保持开放，第二批次核验通过。组合程序的同类记录在 `work` 下，`excluded` 按分段编号列出排除项。`cost.json` 的 `modules.attempts` 依次记录共享批次、隔离重试、根模块和独立全量核验。模块耗时已包含在总耗时中。

```bash
python -B -m unittest -v tests.test_p7_isolation
```

核对组合程序的 `cut0` 仍失败、无关分段命中、汇总结论仍受阻。故意将失败引理送入重试时，第二次审计仍应拒绝，最终命中为空。

### 17.34 复核连续修订会话

按[清单 228](../legacy/README.md#228-二元变量界)准备环境。`--program` 指定首版，随后按顺序重复 `--revision`。各版从各自入口的同级目录加载数学文件。下列 Bash 命令只改 `edit`，保留直接失败的 `bad` 和受阻的 `dependent`。末版预期返回 2。

```bash
out=$(mktemp -d .tools/chain-XXXXXXXX)
echo "$out"
python -B - "$out" <<'PY'
from pathlib import Path
import sys
from tests.test_p7_isolation import BASE, ENTRY
for i,claim in enumerate(["n == n","n <= n","n <= n + 1","n <= n + 2"]):
    p = Path(sys.argv[1])/str(i)
    p.mkdir()
    (p/"Shared.orp").write_text(BASE)
    (p/"Trial.orp").write_text(ENTRY.replace("n == n",claim))
PY
args=(lemmas --program "$out/0/Trial.orp" --revision "$out/1/Trial.orp" --revision "$out/2/Trial.orp" --revision "$out/3/Trial.orp")
python -B -m orproof "${args[@]}" --shared-policy compare --output "$out/runs" || test "$?" = 2
cat "$out/runs/cost.json"
```

默认执行 `session`。加 `--shared-policy compare` 时，依次比较逐版全量 `cold`、逐版重新隔离 `isolate` 和同进程连续复用 `session`。本入口适用于数学核验和组合程序证明。省略 `--revision` 时仍按[单次对照](#1733-复核共享批次失败隔离)运行。

打开 `runs/series.json`，核对每版的 `parent`、`revision`、`status`、`control` 和 `retained`。三组同一位置的 `control` 必须一致。第 3、4 版的 `retained.math` 应包含 `twice`、`good` 和 `separate`。打开 `runs/session/2/feedback.json`，`math_work.attempts` 应显示 `retained` 且提交字节为零。该版 `cost.json` 仍有根模块和全量核验两次提交。顶层 `cost.json` 汇总各步耗时、提交数和字节，包含首版与重试，不含外层文件读取与汇总写入。

用新进程重新执行整条历史并比对证据。确保重放路径中生成了 `series.json`，不要仅凭退出码判断。

```bash
python -B -m orproof "${args[@]}" --shared-policy compare --replay "$out/runs" --output "$out/replay" || test "$?" = 2
cmp "$out/runs/series.json" "$out/replay/series.json"
python -B -m unittest -v tests.test_p7_revisions
```

[组合程序对照](../../tests/test_p7_revisions.py)先改初始化语句，再改外层循环契约。前者允许独立分段复用，后者需要重新分组。封存字节被修改时，预期在导入前拒绝。

**三版组合程序。** 以下 Bash 命令连续修改入口初始化，保留同一组较弱的循环不变式。使用新目录，末版预期仍然开放。

```bash
out=$(mktemp -d .tools/sections-XXXXXXXX)
echo "$out"
python -B - "$out" <<'PY'
from pathlib import Path
import sys
from tests.test_p7_cut_feedback import annotated
for i in range(3):
    p = Path(sys.argv[1])/str(i)
    p.mkdir()
    for name,text in annotated(False).items():
        (p/name).write_text(text.replace("state count = 0","state count = 0"+" + 0"*i))
PY
args=(--problem examples/step_capacity.json --contract examples/contracts/family_optimal.json --analysis examples/analysis/increments.json --program "$out/0/batches.orp")
python -B -m orproof prove "${args[@]}" --revision "$out/1/batches.orp" --revision "$out/2/batches.orp" --shared-policy compare --output "$out/runs" || test "$?" = 2
cat "$out/runs/cost.json"
```

`runs/session/2/feedback.json` 应保留 `cut0` 的直接失败及 `familyBound` 的阻塞。检查 `runs/series.json` 末版的 `retained`，数学部分保留 `space`，程序部分保留第 1 至 4 段的 10 条局部定理。

### 17.35 复核自定义定理和程序契约

按[清单 228](../legacy/README.md#228-二元变量界)准备环境，在仓库根目录用 Bash 执行。只修改副本中的证明引用。数学声明和程序分别见[证明构造](../language/algorithms.md#611-程序契约引用定理)和[完整程序](../../examples/p7/construction/Pack.orp)。

```bash
mkdir -p .tools
out=$(mktemp -d .tools/construct-XXXXXXXX)
cp examples/p7/construction/*.orp "$out/"
printf '%s\n' '{"capacity":5}' > "$out/input.json"
python -B -m orproof lemmas --program "$out/Facts.orp" --output "$out/math"
python -B -m orproof lemmas --program "$out/Reasoning.orp" --output "$out/induction"
args=(--program "$out/Pack.orp" --problem examples/step_capacity.json
      --contract examples/contracts/family_optimal.json
      --analysis examples/analysis/increments.json --data "$out/input.json" --limit 100)
python -B -m orproof prove "${args[@]}" --output "$out/full"
python -B -m orproof run "${args[@]}" --output "$out/run"
sed '/^prove Product /d' examples/p7/construction/Pack.orp > "$out/Pack.orp"
python -B -m orproof prove "${args[@]}" --previous "$out/full" --output "$out/removed" || test "$?" = 2
```

比较 `full/report.json` 和 `removed/report.json` 的 `lowered`。前者应为 `family_checked`，后者为 `open`。查看 `removed/feedback.json` 中的 `direct` 和 `blocked`，确认直接失败为 `cut2`，`familyBound` 受阻。保留 `run/report.json` 单独核对实例结果。更多拒绝路径见[构造测试](../../tests/test_p7_construction.py)。

### 17.36 复核对象状态与执行对应

先按[清单 228](../legacy/README.md#228-二元变量界)准备环境。从仓库根目录用 Bash 执行。前两次命令核对[缓冲区组合](../../examples/p7/construction/Batches.orp)的闭合整数表达式。最后两次命令分别核对[标量程序](../../examples/p7/construction/StatePack.orp)的全输入保证和具体执行。

```bash
mkdir -p .tools
out=$(mktemp -d .tools/object-XXXXXXXX)
src=examples/p7/construction
python -B -m orproof evaluate --program "$src/Batches.orp" --output "$out/run"
python -B -m orproof evaluate --program "$src/Batches.orp" --replay "$out/run" --output "$out/replay"
printf '%s\n' '{"capacity":5}' > "$out/input.json"
args=(--program "$src/StatePack.orp" --problem examples/step_capacity.json
      --contract examples/contracts/family_optimal.json
      --analysis examples/analysis/increments.json --data "$out/input.json" --limit 100)
python -B -m orproof prove "${args[@]}" --output "$out/contract"
python -B -m orproof run "${args[@]}" --output "$out/instance"
```

`run` 和 `replay` 应返回 `total = 3`、`sum = 21`。对照 `Replay.lean` 的 `stateEq` 定理、`Execution.lean` 的执行命令和 `Evaluation.lean` 的 `observed` 等式。检查 `report.json` 的 `state_correspondence` 和 `evaluation_axioms`。单次执行的 `family` 保持 `open`。另查 `contract/feedback.json` 的 `cut2`，其依赖包含 `math.save` 和 `math.rotateState`。程序族应为 `family_checked`，容量 5 的实例返回 `x = 2`。

[拒绝测试](../../tests/test_p7_object_state.py)分别破坏执行翻译、调换更新顺序、修改导入声明及伪造执行结果。只在副本中做反例，每次使用新的输出目录。

### 17.37 外部对象与结构化输出

按[清单 228](../legacy/README.md#228-二元变量界)核对环境。从仓库根目录用 Bash 运行[库存程序](../../examples/p7/construction/ReadStock.orp)与[外部实例](../../examples/p7/construction/stock.json)。执行和重放分别使用新目录。

```bash
mkdir -p .tools
out=$(mktemp -d .tools/stock-XXXXXXXX)
src=examples/p7/construction
python -B -m orproof evaluate --program "$src/ReadStock.orp" --data "$src/stock.json" --output "$out/run"
python -B -m orproof evaluate --program "$src/ReadStock.orp" --data "$src/stock.json" --replay "$out/run" --output "$out/replay"
python -B -m unittest tests.test_p7_external_objects
```

`before` 保留库存 10、1，`orders` 返回原请求列表，`moved` 表示固定移动 4 后的库存 6、5。两个仓位标签保持 1、2。本例尚未遍历请求。查看 `ir.json` 中的 `model`，对照 `Evaluation.lean` 的完整对象等式。修改数据副本后重放旧回执应返回 `revision mismatch`，具体反例见[外部对象测试](../../tests/test_p7_external_objects.py)。

### 17.38 对象条件分支与列表循环

使用[清单 228](../legacy/README.md#228-二元变量界)的环境。先用[单笔入口](../../examples/p7/construction/Order.orp)核对等量发货，再用[列表入口](../../examples/p7/construction/Orders.orp)核对超量请求被拒。两者共用[同一策略与证明](../../examples/p7/construction/Dispatch.orp)。

```bash
src=examples/p7/construction
python -B -m orproof evaluate --program "$src/Order.orp" --data "$src/order.json"
python -B -m orproof evaluate --program "$src/Orders.orp" --data "$src/stock.json"
python -B -m unittest tests.test_p7_dispatch
```

单笔请求 10 应得到库存 0、11。列表请求 4、3、5 应得到 3、8。修改数据副本使任一初始库存为负，`valid` 应未证。对照 [A2 验收表](../implementation-plan.md#1134-双仓调拨的验收与拒绝路径)检查每个前缀。输出的实例状态与 Lean 中的任意输入定理分开读取。

### 17.39 核对动态拆单与状态更新

按[清单 228](../legacy/README.md#228-二元变量界)准备 Python、Z3 和 Lean。先重放[运力为 4 的实例](../../examples/p7/construction/split.json)，再减少一次必要求解的预算。三次运行均从源程序重建。

```bash
mkdir -p .tools
out=$(mktemp -d .tools/split-XXXXXXXX)
src=examples/p7/construction
args=(--program "$src/Split.orp" --data "$src/split.json")
python -B -m orproof evaluate "${args[@]}" --output "$out/full"
python -B -m orproof evaluate "${args[@]}" --replay "$out/full" --output "$out/replay"
python -B -m orproof evaluate "${args[@]}" --request-limit 2 --output "$out/short" || test "$?" = 2
```

查看 `report.json` 的 `prefixes`。决策应为 4、3、3，发货仓依次剩余 6、3、0。最后 `baseline` 和 `result` 均返回库存 0、11。预算为 2 时只提交前两步，`last_checked_state` 为 3、8，未签发 `output`。对照[拒绝测试](../../tests/test_p7_solve_fold.py)检查伪造见证、错误更新、零上界跳过与旧证据篡改。

`requests.json` 保存请求及回复，`ChildN.lean` 证明第 N 个求解请求的最优性。跳过求解的列表位置在 `visits` 中记为 `null`。`ProbeN.lean` 读取已处理 N 笔后的状态，`PrefixN.lean` 核验完整记录和参考前缀。`cost.json` 的 `prefix_steps` 对本入口计已处理元素数。每步均重新提交 Lean 模块，耗时不代表优化后的性能。

### 17.40 查找与限容入栈

在仓库根目录运行[选择程序](../../examples/p7/construction/SelectRun.orp)，保持与 `Select.orp` 同目录。例题只需要 Python 和 Lean。

```bash
src=examples/p7/construction
python -B -m orproof evaluate --program "$src/SelectRun.orp" --data "$src/select.json"
python -B -m unittest tests.test_p7_selection
```

[实例](../../examples/p7/construction/select.json)按输入顺序选出 7、3、8，首项为 7。容量为 2，栈顶为 3，下一项为 7，剩余容量为 0。对照[选择测试](../../tests/test_p7_selection.py)检查空结果、更换谓词和不扣减容量的错误更新。

### 17.41 递归遍历与显式栈

按[清单 228](../legacy/README.md#228-二元变量界)准备环境。在仓库根目录执行以下命令。

```bash
src=examples/p7/construction
python -B -m orproof evaluate --program "$src/TreeRun.orp"
python -B -m orproof evaluate --program "$src/BudgetTree.orp" --data "$src/tree.json"
python -B -m unittest tests.test_p7_recursive
```

[两种遍历](../../examples/p7/construction/TreeRun.orp)都应访问 7、3、5、9，共四个节点，结束时栈为空。[限容程序](../../examples/p7/construction/BudgetTree.orp)在下一步超过容量时保留原状态。`bounded` 对任意合法初态证明容量上限。完成性另行核验。[测试](../../tests/test_p7_recursive.py)将容量从 3 降为 2 时，`stackComplete` 失败。降为 0 时，初始根节点已无法入栈，先检查 `initialFits`。两种失败都不能使用部分访问记录作为结果。

输出中的 `sufficient` 为 3。[容量证明](../../examples/p7/construction/StackBound.orp)中的 `complete` 适用于任意树。把当前已有的栈尾长度加到这个值上，即可获得保证完成的容量。未满足充分条件时仍需单独核对实际执行。

### 17.42 核对结构折叠

查看执行目录的 `report.json`。树例的 `fold_correspondence` 应列出 `Tree`。在 `Replay.lean` 中核对 `foldEq0` 的全称量词和 `host_foldEq0` 的声明检查。编号取决于声明顺序。[折叠对照](../../tests/test_p7_fold_agreement.py)只让样例访问叶子，再调换未访问分支的两个递归结果。期望在 `foldEq0` 拒绝执行，且不返回观测值。

```bash
python -B -m unittest tests.test_p7_fold_agreement tests.test_p7_recursive
```

在 Windows 上显式指定后缀为 `.py` 的外部整数求解器时，使用当前解释器的隔离模式运行脚本。其他可执行文件仍直接启动。核对提交字节数时按二进制读取 `Replay.lean`，不要转换换行符。

### 17.43 同一容量问题的两条执行路径

[原问题](../../examples/step_capacity.json)要求在容量范围内装入尽可能多的物品。每件占两个单位，最多装七件。[标量程序](../../examples/p7/construction/ScalarPack.orp)在循环内调用自然数过程 `Increase`。[对象程序](../../examples/p7/construction/ObjectPack.orp)对记录执行七次条件更新。两者的停止位置可以不同，本次比较最终决策。

```bash
python -B -m unittest -v tests.test_p7_scalar_call
```

[对照测试](../../tests/test_p7_scalar_call.py)同时核对原始输入摘要、退出状态、标量程序的最优性结论和记录更新的对应定理。标量程序的 `prove` 检查所有合法输入。对象程序的 `dominates` 证明任何可行件数都不超过构造结果。两者的实例执行均保留 `family=open`。只修改过程返回值，检查组合证明中的受阻目标。只修改对象守卫，检查恰好装满时的最优性。

### 17.44 定位被覆盖的写入

在 `Replay.lean` 中查找 `updates`。每个 `machine` 从同一份初态和更新函数列表执行。除最终状态等式 `stateEq` 外，`updateEq` 的后缀 0 表示初态，随后按源码顺序逐项核对更新函数，最后检查列表长度。更新等式对任意进入该步的状态成立。

```bash
python -B -m unittest tests.test_p7_update_plan
```

[覆盖测试](../../tests/test_p7_update_plan.py)先加 1 再清零。只在执行实现里改为加 2，最终状态仍为零。第一处失败 `updateEq1_1` 对应第 5 行的 `count` 字段。查看 `issue.source`、`issue.field` 和 `issue.obligation`。额外插入保持原状态的操作时，长度检查也会拒绝。

### 17.45 核对固定费用与下界

按[清单 228](../legacy/README.md#228-二元变量界)准备环境，从根目录运行。参见[量词与保证](../language/algorithms.md#620-量词与变换保证)。

```bash
src=examples/p7/construction
python -B -m orproof evaluate --program "$src/ShipRun.orp" --data "$src/shipment.json"
python -B -m orproof evaluate --program "$src/WeakCharge.orp"
python -B -m orproof lemmas --program "$src/BoundRun.orp"
python -B -m unittest tests.test_p7_universal_domain
```

[运输输入](../../examples/p7/construction/shipment.json)给出运量 3 和启运标记 1。原费用与编码费用均为 11。[执行程序](../../examples/p7/construction/ShipRun.orp)只验证可行性与费用恢复，不保证该候选最优。[弱化模型](../../examples/p7/construction/WeakCharge.orp)的编码费用为 5，原费用为 0。

[下界样例](../../examples/p7/construction/BoundRun.orp)允许自然数 0 至 4，最小化自身。下界为零时，候选 2 满足加性误差 2。乘性因子为 2 时，候选 0 通过，候选 1 未证。[回归测试](../../tests/test_p7_universal_domain.py)还覆盖量词嵌套、变量遮蔽、作用域泄漏和漏掉启运约束。

### 17.46 核对整数取整和路径证书

使用[清单 228](../legacy/README.md#228-二元变量界)，在仓库根目录运行。两例的数学范围见[取整与路径比较](../language/algorithms.md#621-取整与路径比较)。

```bash
src=examples/p7/construction
python -B -m orproof evaluate --program "$src/RoundRun.orp" --data "$src/demand.json"
python -B -m orproof evaluate --program "$src/PathRun.orp"
python -B -m unittest tests.test_p7_universal_domain tests.test_p7_conjunction
```

[覆盖输入](../../examples/p7/construction/demand.json)需求为 5。[执行结果](../../examples/p7/construction/RoundRun.orp)中的 `scaledLower` 和 `scaledCost` 分别为 5 和 6，单位为半件。实际件数 `integerCount` 为 3。

[路径样例](../../examples/p7/construction/PathRun.orp)中 `through` 为中间顶点列表。经 1 到达终点的费用为 5，直达费用为 9。若只将直达费用降到 4，旧势函数不再有效。将终点势同步改为 4 后应选择直达，输出空列表。详见[变体测试](../../tests/test_p7_conjunction.py)。

### 17.47 复核剪枝与动态规划

按[清单 228](../legacy/README.md#228-二元变量界)配置环境。下列命令在仓库根目录执行。证明结构见[匿名函数与搜索](../language/algorithms.md#622-匿名函数与搜索)。

```bash
src=examples/p7/construction
python -B -m orproof evaluate --program "$src/SearchRun.orp"
python -B -m orproof evaluate --program "$src/SpacingRun.orp" --data "$src/weights.json"
python -B -m unittest tests.test_p7_abstraction
```

[搜索例](../../examples/p7/construction/SearchRun.orp)选中 2。完整枚举有四个叶子，搜索只比较两个。将右子树下界改为零并同步更新下界证明中的常量后，搜索比较四个叶子，结果不变。扩大可行域而保持树不变时，检查 `exhaustive`。

[排程例](../../examples/p7/construction/SpacingRun.orp)对[收益列表](../../examples/p7/construction/weights.json)返回第 1、3、5 项，收益和回放值均为 14，冲突数为零。[变体测试](../../tests/test_p7_abstraction.py)覆盖错误界、非法初始解、漏解、回报错误和动作标记错误。

### 17.48 设施选址与在线库存

在仓库根目录执行。先按[清单 228](../legacy/README.md#228-二元变量界)固定受保护源码。

```bash
src=examples/p7/construction
python -B -m orproof evaluate --program "$src/FacilityRun.orp"
python -B -m orproof evaluate --program "$src/OnlineRun.orp" --data "$src/rewards.json"
python -B -m unittest tests.test_p7_abstraction
```

[设施例](../../examples/p7/construction/FacilityRun.orp)的松弛值以半个站点计量，`halfUnits` 为 3。逐项取整开三个站点，`exactCount` 为 2。检查 `approximation` 和 `reducedBest` 两个不同目标。

[在线例](../../examples/p7/construction/OnlineRun.orp)对[收益序列](../../examples/p7/construction/rewards.json)返回立即接受首单的收益 1 和离线收益 10。未见后续需求时，首单决策只依赖首项。把收益改为 0 或超过公布的上限，检查 `rangeOk` 失败且未输出收益。

### 17.49 登记候选与核对分组回执

[登记入口](../../orproof/cohort.py)供组织者使用。先在干净 Git 副本中按[清单 228](../legacy/README.md#228-二元变量界)固定版本。以下是单题公开开发对照的协议示例。正式评估需另行登记真实 Agent 配置、资源范围、允许操作和评审规则。

```json
{
  "slots": 1,
  "agent": "local public control",
  "operations": ["prove", "run"],
  "budget": {"attempts": 2, "fuel": 100000, "limit": 100},
  "resources": {"seconds": 1800},
  "scoring": "original family guarantee",
  "retry": "keep both attempts"
}
```

将示例保存为工作目录外的 `protocol.json`。在仓库根目录用 Bash 运行，`work` 指向独立评估目录。保存每一步标准输出的 `digest`，分别作为后续命令的 `freeze_id` 和 `roster_id`。摘要应由组织者独立保管。

```bash
python -B -m orproof cohort --freeze "$work/protocol.json" --expect "$ORPROOF_BASELINE" --output "$work/seal"
python -B -m orproof cohort --select "$work/selection.json" --parent "$work/seal/freeze.json" --expect "$freeze_id" --output "$work/issued"
python -B -m orproof cohort --assess "$work/issued/roster.json" --expect "$roster_id" --receipts "$work/receipts" --output "$work/review"
```

**选题与发放。** 冻结后选题。`selection.json` 是长度等于 `slots` 的数组。每项含 `source`、`reviewer`、带时区的 ISO 8601 时间 `selected_at`、重合检查 `overlap` 和完整 `reference`。重合情况取 `public`、`screened` 或 `unknown`。参考材料格式沿用[研究接口](../../orproof/research.py)的 `--prepare` 输入，预算必须与登记值一致。参见[登记测试](../../tests/test_p7_cohort.py)。

**提交与重验。** 每组只能接收自己编号下的一个输入包及该包摘要。按第 17.27 节的 `research --packet` 流程提交。组织者将各组最后一次完整回执目录放在 `receipts/1/A`、`receipts/1/B` 和 `receipts/1/C`，后续题目按编号递增。无回执的目录留缺。仅有缺席声明时在对应目录放一份 `absence.json`，包含包摘要 `packet`、原因 `reason` 和状态 `status`。状态可为 `skipped`、`timeout` 或 `unknown`，这些声明未独立核实。

**解释结果。** `assessment.json` 逐题保留本地重放、首次失败、末版执行和成本。分组比率用分子与分母两项表示。缺交保留在登记题数中，无已确认尝试时按尝试计算的比率为空。手工声明的时刻、身份、信息隔离与外部资源执行均需另行复核。本地成功不签发独立验收。候选包含 Git 提交和文档摘要，更新文档后须重新登记。

### 17.50 复核公开题与执行异常

登记时按解码后的原问题对照 [examples](../../examples/) 下顶层格式为 `orproof.problem.v1` 的 JSON 文件。对象键顺序、实例与保证变化不影响这项检查。命中时必须填 `public`。题单与逐题结果的 `public_matches` 列出匹配路径。未命中时仍须独立检查改名、等价变换、文档和开发记录。

若本地证明重放成功后末版执行异常，保留证明、首次失败和重放成本。在 `execution` 中查阅 `unverified` 和原因。汇总的 `execution_unverified` 单列这些异常，`execution_attempts` 仅计收到结果的运行。登记总数保持不变。参见[拒绝测试](../../tests/test_p7_cohort.py)。

### 17.51 从最终状态定位到字段

按[更新测试](../../tests/test_p7_object_state.py)和[覆盖写入测试](../../tests/test_p7_update_plan.py)检查 `feedback.json`。在 `goals` 中按 `kind` 查找 `updateEq` 开头的条目。`state` 指初始化，`update` 带有字段名，`length` 核对更新总数并指向机器声明。每项保留定义名、源码位置、导入链和对应的 Lean 报错。

若 `issue.obligation` 指向 `stateEq`，同一机器还有逐步等式失败，`issue.first_update` 给出源码顺序最早的失败步骤。若错误写入后来被覆盖，最终等式仍可成立，此时直接查看 `issue.obligation` 对应的 `updateEq`。前者与后者都需要修复并重验。

### 17.52 核对每次写入和输入域

沿用第 17.43 节的标量程序和容量数据。将对象入口换成 [PackSteps.orp](../../examples/p7/construction/PackSteps.orp)，核对 `changes` 与标量 `before.json` 中每次辅助过程返回值、每次 `update` 的赋值。容量为 4 时依次写入 1、2，容量为 0 时序列为空。

[测试](../../tests/test_p7_scalar_call.py)还把记录值改成更新前的数量，核对 `orderStep` 失败。输入容量为负数时，两边均报告 `input`、`E_RANGE` 和 `/data/capacity`。标量燃料为 5 时在首次写入前耗尽，对象执行没有相同的燃料计数规则。不可把这组结果扩大到所有错误和原生执行器。

### 17.53 同答案反例与八题材料登记

[固定费用例](../../examples/p7/construction/SameAnswer.orp)令零运输在两种编码下都取得最小值。零运输仍启运的候选在放宽模型中可行，费用为 5，恢复后费用为 0。将 `allValues` 的前提从 `encoded` 改为 `weakened`，检查同一最优值下的错误推导、错误回执和修复。参见[修订测试](../../tests/test_p7_universal_domain.py)。

[八题登记表](../../examples/p7/miplib/llm4mip.json)按[公开研究计划](../implementation-plan.md#1139-八个公开实例的分组复核)固定表 4 的八个结果包及首批两份模型。按发布方的使用条件在本地准备文件，禁止将模型或解随项目发布。下列 Bash 命令只下载材料并列出归档内容，不解包或运行外部脚本。使用独立的新目录。

```bash
export ORPROOF_LLM4MIP=$(mktemp -d)
python -B - <<'PY'
import os, subprocess
from pathlib import Path
from benchmarks.miplib.llm4mip import registered
root = Path(os.environ["ORPROOF_LLM4MIP"])
for case in registered():
    urls = [case["archive"]["url"]]
    if "local_model" in case:
        urls.append(case["model_url"])
    for url in urls:
        subprocess.run(["curl", "--fail", "--location", "--max-filesize", "5000000",
                        "--output", root/url.split("/")[-1], url], check=True)
PY
python -B -m benchmarks.miplib.llm4mip "$ORPROOF_LLM4MIP" --save "$ORPROOF_LLM4MIP/report.json"
python -B -m benchmarks.miplib.llm4mip "$ORPROOF_LLM4MIP" --expect "$ORPROOF_LLM4MIP/report.json"
python -B -m unittest tests.test_p7_public_materials tests.test_p7_universal_domain
```

`matched` 核对压缩包摘要与文件数，`profiled` 核对模型摘要、名称、维数、变量类型和显式连续下界。未登记的六份模型单列。对照[读取器](../../benchmarks/miplib/sparse_rows.py)只在显式开启时接受连续列的单个 `LO`，保留原始十进制文本。摘要不符、缺失或结构检查失败时，保存全部八项状态并返回非零。数学翻译与独立认证均须另验。

### 17.54 逐行核对公开候选与开通费用

先按第 17.53 节准备原始模型。在 Bash 中用以下命令取得 MIPLIB 公开候选。不要将候选解发给自主研究组。按[候选测试](../../tests/test_p7_point_replay.py)固定两个压缩包的摘要，按[提示重建测试](../../tests/test_p7_point_proposal.py)核对新生成的解。

```bash
export ORPROOF_LLM4MIP_POINTS="$ORPROOF_LLM4MIP"
root=https://miplib.zib.de/downloads/solutions
for item in dfn-bwin-DBE/3 neos-2629914-sudost/2
do
  name=${item%/*}
  curl --fail --location --max-filesize 2000000 --output "$ORPROOF_LLM4MIP_POINTS/$name.sol.gz" "$root/$item/$name.sol.gz" || exit 1
done
python -B -m unittest -v tests.test_p7_point_replay tests.test_p7_point_proposal
```

[Lean 程序](../../library/p7/SparsePoint.lean)直接读取解压后的空格分隔 MPS 和 SOL。只支持单目标、单 RHS 和单个边界组，约束类型为 `E`、`L`、`G`。默认下界为 0，整数列必须显式给出上界。未列出的解坐标为 0。按十进制精确解析数值，拒绝重复项、未知坐标、越界、非整数、违反约束及错误目标。遇到其他格式不得自行删除记录。

```bash
lean --run library/p7/SparsePoint.lean model.mps point.sol
lean --run library/p7/SparsePoint.lean model.mps candidate.sol opening 100 815840
src=examples/p7/construction
python -B -m orproof evaluate --program "$src/SupportRun.orp" --data "$src/opening.json"
```

第二条命令只用于二元开通变量承担全部费用的模型，要求缩放后费用均为非负整数。先核对 `objective`、`scale`、`threshold` 和 `deficit` 与[对照输入](../../examples/p7/construction/opening.json)一致，再读[条件下界](../language/algorithms.md#624-开通数量与费用下界)。`point_checked` 只表示该求值器接受了候选。行比较与逻辑谓词的等价已证明，整份 MPS 解码、聚合量与通用定理的绑定仍待证明。

### 17.55 复核网络设计的条件下界

先按第 17.54 节构造精确可行候选。使用第 17.53 节的原始模型和该候选，执行以下命令。

```bash
lean --run library/p7/SparsePoint.lean model.mps candidate.sol network 100 815840
(cd formal/bridge && lake env lean ../../library/p7/TreeCover.lean)
python -B -m unittest -v tests.test_p7_network_tree tests.test_p7_point_proposal tests.test_p7_point_replay
```

[网络计算](../../library/p7/SparsePoint.lean)按系数识别 2 至 12 个顶点的全对需求网络，要求双向容量相等，同一物理边的方案互斥。子树与外界之间只有一条连接边时，容量须覆盖两个方向中较大的跨割需求。程序按顶点子集和根递推，比较所有根的费用。公开例十个根均返回 7362379 分。

[designLower](../../library/p7/TreeCover.lean)在开通费用界、正需求割容量界、端点合法和所有拆分都满足势函数不等式等条件下证明费用下界。删除价格阈值前提时证明失败。尚未从原始流平衡逐项推出割条件，也未核验计算表满足全部递推不等式。`optimality=open` 继续保留。

### 17.56 从四色解到下界证明

一个求解器交回四色方案后，复核者还要回答两个问题。它是否满足原模型的每一行？能否排除所有只用三色的方案？[演示入口](../../tests/p7/assignment_demo.py)分别保存这两类证据。

在干净的 Git 副本中，按[清单 228](../legacy/README.md#228-二元变量界)设置 `ORPROOF_BASELINE`，使用 Python 3.11、[后端依赖](../../requirements-backend.txt)和 Lean 4.19。在仓库根目录运行以下命令。每次换一个尚不存在的输出目录。

```bash
cd formal
lake build ORProof ORProof.Expected ORProof.StackDecode ORProof.Semantics ORProof.FamilyCost ORProof.StackPaths
cd ..
python -B -m tests.p7.assignment_demo proof --out .tools/colors-proof
python -B -m tests.p7.assignment_demo chromaticindex512-7 --download --out .tools/colors-512
python -B -m tests.p7.assignment_demo all --download --out .tools/colors-all
python -B -m unittest -v tests.test_p7_assignment_demo
```

第一项演示只检查数学证明和反例。后两项从 MIPLIB 取原始模型和第 1 份公开解，默认缓存在 `.tools/public-assignment`。离线运行时去掉 `--download`，用 `--data` 指向含同名 `.mps.gz` 和 `.sol.gz` 的目录。[输入清单](../../examples/p7/miplib/assignment.json)分别固定压缩文件和解压内容的 SHA-256。上游文件变动会中止实验。仓库不分发这些文件。

表 17-56-1. [MIPLIB 2017 基准集](https://miplib.zib.de/tag_benchmark.html)的四个公开对照。行数不含目标行。

| 实例 | 难度 | 行数 | 变量数 | 本次证据 |
| --- | --- | ---: | ---: | --- |
| [chromaticindex512-7](https://miplib.zib.de/instance_details_chromaticindex512-7.html) | Easy | 33,791 | 36,864 | 公开解为 4，投影下界为 4 |
| [chromaticindex1024-7](https://miplib.zib.de/instance_details_chromaticindex1024-7.html) | Easy | 67,583 | 73,728 | 同一条下界定理，另验全模型的解为 4 |
| [markshare2](https://miplib.zib.de/instance_details_markshare2.html) | Hard | 7 | 74 | 可行值 1，未排除 0 |
| [nursesched-medium-hint03](https://miplib.zib.de/instance_details_nursesched-medium-hint03.html) | Hard | 14,062 | 34,248 | [基线下界 34](#1757-复核排班题的整数下界)，[加入割后下界 60](#1759-用稀疏证书复核整数界)，可行值 115 |

**检查上界。** [SparsePoint](../../library/p7/SparsePoint.lean)用有理数检查整数性、变量界、每一行与目标值。排班题公开文件报告 115.0000000000012。演示保留原文件，按十进制就近取整生成独立的 `.candidate.sol`，再按原模型完整复验。取整本身不保证可行。

**检查下界。** 给定 `groups.txt` 中的列名，运行时检查全部列为二元变量，目标为四个启用变量之和。它从矩阵系数恢复 12 个四选一等式，逐色核对启用关系和 21 对互斥关系。原行中额外的非负项可以舍去。若另一项系数变负，删除它就可能加强约束，[拒绝测试](../../tests/test_p7_assignment_demo.py)覆盖了这一情形。

[FourResources](../../examples/p7/miplib/FourResources.orp)把每条边所选颜色映射到已启用颜色中的序号。`bounded` 证明序号小于启用数，`distinct` 证明冲突边序号不同，`coreBound` 排除少于四个序号的分配，`projected` 合并这些结论。删去边 (0,6) 和 (0,7) 之间的冲突后，按清单顺序分配 `0 0 0 1 1 2 2 2 1 0 1 0` 即可。`missingConflict` 核验这个局部反例。它不声称完整模型删掉一行后就有三色解。

**直接重放。** 用第二项演示生成的文件运行 Lean，检查数学部分。此命令不读取 MPS，不复核投影。

```bash
cd formal
lake env lean ../.tools/colors-512/proof/Replay.lean
cd ..
```

**故意漏掉一对冲突。** 在新副本的 `.tools` 目录已存在时，用下面的命令保留到 `coreBound` 为止的证明，把第一对互斥条件换成更弱的正数条件。原文件不变。预期得到 `status=open`，定位在 `coreBound` 的 `omega` 步骤。三色反例说明这里的命题确实为假，单凭自动证明失败无法得出这个判断。

```bash
python -B -c "from pathlib import Path; s=Path('examples/p7/miplib/FourResources.orp').read_text(encoding='utf8').split('theorem projected(')[0]; Path('.tools/WeakCore.orp').open('x', encoding='utf8').write(s.replace('not(e0 == e1)', '0 < k', 1))"
python -B -m orproof lemmas --program .tools/WeakCore.orp --output .tools/weak-check
```

**读回执。** 打开输出中的实例 JSON。单点检查始终保留 `optimality=open`。只有运行时提取的命题与已核验的定理声明完全相同，且全模型可行值为 4，才记录 `matching_bounds_under_runtime_translation`。两份报告中的 `statement` 和 `lower_bound_module` 应相同。可在 `proof` 子目录检查证明产物。原始 MPS 解析、投影到定理的语义对应仍依赖程序，故 `original_model_kernel_proof=open`。排班题另查整数下界，`markshare2` 只报告 `point_only`。

**与 Agent 实验的关系。** [OptinAGI 首篇报告](https://optinagi.blog/posts/agentic-mip-solvers/)已经描述用两个程序为 `markshare2` 排除 0 并构造值 1 的解。[后续报告](https://optinagi.blog/posts/agentic-mip-solvers-one-upgrade-later/)说明未逐一独立复核所有推导。这里重放 MIPLIB 公开材料，没有取得对方逐题运行记录，也没有同预算重跑对方系统。选边和证明均已给出，不能计作自主发现、对方失败或独立未见题验收。

### 17.57 复核排班题的整数下界

在[前一节](#1756-从四色解到下界证明)的环境中，以下命令只重放排班题。已有压缩文件时用 `--data` 指定目录，去掉 `--download`。

```bash
python -B -m tests.p7.assignment_demo nursesched-medium-hint03 --download --out .tools/nurse-bound
```

**问题。** 目标是最小化排班罚分。公开候选修整后可行，罚分 115。这只能说明最优值至多为 115。要排除 33 分及以下的方案，可以对原约束做加权求和。

**证书来源。** 本次实验用 SciPy 1.7.3 的 `linprog(method="highs")` 求线性松弛，将大于等于行取反，求解后恢复乘子符号。将乘子乘以 13200 后取最近整数，保留 [290 个非零权重](../../examples/p7/miplib/nurse.json)。浮点结果只用来提出权重。重放无需 SciPy，也不要求其他求解器产生相同的权重。

**核算。** 设原目标为 $c^T x$，约束矩阵和右端项为 $A,b$，权重为 $y$。等式权重不限符号，大于等于行权重非负，小于等于行权重非正。于是任一可行点均满足 $y^T A x ≥ y^T b$。令 $r=13200c-A^T y$，则

$$
13200c^T x ≥ y^T b + r^T x.
$$

[Lean 检查程序](../../library/p7/SparsePoint.lean)逐列计算剩余系数。此题变量下界全为零，非负系数对应项至少为零。两个负系数所在的变量上界均为 1，必须计入负贡献。

表 17-57-1. 排班题的加权下界

| 来源 | 对下界的贡献 |
| --- | ---: |
| 约束右端加权和 | 534184 |
| `ww(N20,1,1)` | −39600 |
| `ww(N21,1,1)` | −52800 |
| 合计 | 441784 |

因为 $13200 × 33 = 435600 < 441784$，且目标系数和变量均为整数，罚分至少为 34。忽略两项负贡献会错误地把这份证书的下界抬高到 41。

**读回执。** 预期实例 JSON 中 `scope=runtime_integer_bounds`、`lower=34`、`upper=115`。上下界差 81，不能据此宣布最优。检查器以精确有理数执行，仍信任 MPS 解释、加权累加和界计算。尚未在 Lean 内核中证明从文件到该界的完整对应。[引入割后的实验](#1759-用稀疏证书复核整数界)另行记录。

### 17.58 从原始字节证明最优性

先按[清单 228](../legacy/README.md#228-二元变量界)准备 Python 3.11 和 Lean 4.19。在干净副本的仓库根目录运行，每次换一个新目录。

```bash
python -B -m tests.p7.sparse_scale 5 --cycle --out .tools/cover5
python -B -m orproof.mps_optimal .tools/cover5/model.mps --point 1 0 1 0 1 --value 3 --out .tools/cover5-proof
cd formal
lake env lean ../.tools/cover5-proof/Replay.lean
cd ..
```

环上每条边至少有一个端点被选中。将五条约束相加，每个变量出现两次，所以必须至少选三个点。按列顺序给出的方案达到三点。将 `--point` 改为 `1 1 1 1 1`，同时把 `--value` 改为 5，使用另一个输出目录。这个方案可行，最优性证明不会通过。再加 `--bound 3` 可以只证明上下界。

[小模型入口](../../orproof/mps_optimal.py)沿用有界纯整数 MPS 子集，最多 64 KiB、64 列和 64 条原始约束，支持最大化、最小化、等式和目标常数。小模型的 `endToEnd` 把原始字节、[可归约解码器](../../library/p7/RawMps.lean)、独立提取的类型化模型、语义对应、可行解和所有可行点上的界放在同一条定理里。界相等时再核验 `optimalFromBytes`。对任意新模型，自动证明可能无法完成。

**信任范围。** 两条内核路径均以解压后的 ASCII 字节字面量为起点。独立复核应先比对输入文件与 `Replay.lean` 中的字节序列，再核对解码器版本、定理陈述与公理审计。文件读取、解压及宿主把文件写成字面量仍在内核之外。解码器定义本项目接受的 MPS 语义，不覆盖任意方言，也没有证明任意第三方读取器与它等价。

### 17.59 用稀疏证书复核整数界

[稀疏入口](../../orproof/sparse_bytes.py)使用最小化、有整数系数和显式有限变量界的纯整数 MPS。证书准备器读取空格分词的文本记录，支持带数值的 `LO`、`UP` 和 `FX`，候选使用整数 SOL。先试五点环，再运行更大的奇环。以下命令沿用上一节的五点环目录。

```bash
python -B -m orproof.sparse_bytes .tools/cover5/model.mps .tools/cover5/point.sol .tools/cover5/dual.json --out .tools/cover5-sparse
python -B -m tests.p7.sparse_scale 97 --cycle --out .tools/cover97
python -B -m orproof.sparse_bytes .tools/cover97/model.mps .tools/cover97/point.sol .tools/cover97/dual.json --out .tools/cover97-proof
```

[生成器](../../tests/p7/sparse_scale.py)去掉 `--cycle` 时生成对角约束，便于区分矩阵规模与耦合结构的影响。[稀疏定理](../../library/p7/SparseBytes.lean)按列整理非零项，等式拆成两个方向，每个变量保留上下界。权重为零的约束也必须检查。第零列固定为 1，承载常数。原模型每个可行点都满足派生割后，才能把割加入[加权消元与整数取整](../../library/p7/SparseDual.lean)。

表 17-59-1. 在 `Replay.lean` 和 `lean.log` 中查看证据

| 声明 | 内核检查的内容 |
| --- | --- |
| `lexEq`、`layoutEq`、`matrixEq`、`sourceEq` | 原字节、分词、列记录和声明的稀疏模型一致 |
| `namesEq`、`rowEq` | 列序和加权前后的完整约束列表一致 |
| `pointOK` | 候选满足原模型全部标准化约束 |
| `cut0` 等、`justified` | 用原约束编号重建每条割的推导，验证全部派生行 |
| `boundOK`、`sparseEnd` | 消元和下界成立，候选在原模型上的费用给出上界 |

只在审计通过时报告 `kernel_bounds` 或 `kernel_optimal`。后者要求同一条定理的上下界相等。超时、资源不足和未完成的证明不能作为反例或通过记录。

**排班题的规模检查。** 先按[基线实验](#1757-复核排班题的整数下界)生成整数候选。以下 Bash 命令复用下载缓存。

```bash
m=.tools/public-assignment/nursesched-medium-hint03.mps.gz
x=.tools/nurse-bound/nursesched-medium-hint03.candidate.sol
c=examples/p7/miplib/packing.json
python -B -m orproof.sparse_bytes "$m" "$x" "$c" --plan
python -B -m orproof.packing "$m" "$x" "$c" --save .tools/packing-replay.json
```

第一条命令只准备证书并统计规模，返回 `unverified_plan`。第二条由 [Lean 运行时](../../library/p7/SparsePoint.lean)在每组三条单位装箱约束中找出至少出现两次的列。将三条约束相加，这些列的和乘二最多为三，整数性使其和至多为一。程序从系数恢复这些列并检查乘子方向。完整排班题仍为 `original_model_kernel_proof=open`。

[固定证书](../../examples/p7/miplib/packing.json)包含 1733 个原行乘子和 516 条割。按十亿倍放大，运行时重算得到 59212877164，故整数下界为 60。候选上界为 115。可选用安装了 SciPy 和 HiGHS 接口的 Python 环境重新提议证书，重放本身无需 SciPy。

```bash
python -B -m orproof.packing_proposal "$m" --out .tools/proposed.json
python -B -m orproof.packing "$m" "$x" .tools/proposed.json
```

提议器只按列交集和系数筛选，限制每行尝试的组合数量。不同求解器版本可能给出不同乘子。JSON 包含解压后模型的 `model_sha256`、正整数 `scale`、按原行名给出的有符号整数 `weights` 和 `triangles`。每条割记录三条原行名和一个负乘子。可用 `--no-cuts` 只提议原行乘子。

### 17.60 重放分块证明与整数分支

在干净检出中按[清单 228](../legacy/README.md#228-二元变量界)配置环境。每次运行给输出指定新目录。下面先证明奇环上的最小覆盖，再单独测试标准化行的规模。第二次运行的 `normalized_only` 不能用于声称已验证 MPS 翻译。

```bash
d=.tools/ring97
python -B -m tests.p7.sparse_scale 97 --cycle --out "$d"
python -B -m orproof.blocks "$d/model.mps" "$d/point.sol" "$d/dual.json" --out .tools/proof97
d=.tools/ring10000
python -B -m tests.p7.sparse_scale 10000 --cycle --out "$d"
python -B -m orproof.blocks "$d/model.mps" "$d/point.sol" "$d/dual.json" --normalized-only --rows 32 --batch 32 --out .tools/rows10000
```

[生成器](../../orproof/blocks.py)以 `--rows` 指定每块的约束数和每个原文片段的行数，以 `--batch` 指定每个编译单元的块数。两种分组独立。[合并定理](../../library/p7/SparseBlocks.lean)要求相邻块的边界多项式一致，根节点两端为空。所有块共享候选和比例因子。完整模式从分块字节复原换行、分词，核对模型、列序、全部标准化行和目标函数，最终审计 `fromBytes`。带派生割的证书可以走[分段证明](#1762-核对原文检查点与派生割)，也可用[稀疏入口](#1759-用稀疏证书复核整数界)做小模型对照。

[分支入口](../../orproof/branch_bytes.py)接受整数最小化模型。原文需符合[解码器](../../library/p7/RawMps.lean)的有界整数子集。[样例](../../tests/test_p7_branch_bytes.py)给出 JSON 构造方式。可行候选按原列序给出 `point`、目标 `value` 和下界 `bound`。仅提交 `model_sha256` 与 `tree` 时必须证明整题无解。

Table 17-60-1. [整数证明树](../../library/p7/SparseBranch.lean)的节点与义务

| 节点 | 必须证明的关系 |
| --- | --- |
| `weights`、`factor`、`numerator` | 非负整数乘子消元，正比例和整数取整足以推出目标下界 |
| `weights`、`contradiction` | 变量系数全消，剩下严格为正的常数 |
| `split`、`at` | 整数线性式至多为阈值或至少为阈值加一，两侧都要提交子树 |
| `cut`、`lower` | 先通过乘子和取整导出新行，再检查 `next` |
| `keep` | 从原约束选行构造松弛，子问题的下界可回传 |
| `sum` | 两个子模型分别选行，目标之和须与父目标恒等，两个界相加 |

行号从零开始。分支与割把新约束放在第零行。列号从一开始，零号表示常数一。内部选行沿用相同列坐标。分支树可以包含不可行子树。有界输入不能用来演示无界射线。

### 17.61 核对程序族与反馈对照

[路径独立集](../../library/p7/SparsePath.lean)把每个后缀分为首点可选和必须跳过两种状态，每个状态都存储总权重和选择序列。定理覆盖任意自然数权重列表，证明折叠实现与递归定义一致，返回可行最优解。计数仅指状态更新次数。权重为 2、3、2 时，单选中点得 3，两端同时选得 4。[测试](../../tests/test_p7_path_family.py)还检查空输入和颠倒比较符后的失败。

以下命令在仓库根目录运行，将公开的两变量实例送入[本地搜索](../../orproof/branch_search.py)，再用新目录重建最后一轮证明。重放无需重新求解。原始输入、请求、候选证书、父修订和检查结果分开保存。

```bash
python -B -c "from pathlib import Path; from tests.test_p7_branch_bytes import MODEL; p=Path('.tools/pilot'); p.mkdir(parents=True); (p/'input.mps').write_bytes(MODEL)"
python -B -m orproof.branch_search .tools/pilot/input.mps --group all --calls 40 --rounds 3 --out .tools/pilot/groups
python -B -m orproof.branch_search .tools/pilot/groups/feedback --replay --out .tools/pilot/cold
python -B -m orproof.branch_bytes .tools/pilot/input.mps .tools/pilot/groups/feedback/1/proposal.json --out .tools/pilot/last
```

五组按[反馈实验](../implementation-plan.md#11310-实验顺序与结论边界)设置。默认提议器使用 Z3，单次求解限时 5 秒，乘子最大为 64，正整数比例最大为 16。先找可行候选和目标下界，必要时退回单位比例的较弱下界。逐轮组根据未闭合的界逐步增加分支深度，组件组可以首轮尝试已有分支模板。两组都必须提交可重建的证明。预算耗尽或求解器未定时查看历史，保留已核验的界。

`run` 的可选 `agent(raw, request)` 回调接收原始字节和本轮请求，返回证书对象或 `None`。请求含模型摘要和带常数坐标的候选，证书的 `point` 去掉常数坐标。回调在本机进程内执行，仅接入可信代码。调用次数只统计内置 Z3 搜索。外部模型预算、信息隔离与独立评估需另行组织。五组使用同一核验入口，未安排独立盲评。

复核三题时，在同一环境中执行下列命令。第三题把第二列的上界从 2 改成 0，保留原目标和其他约束。结果见[开发记录](../development-status.md#147-m417-分块证明)。

```bash
python -B - <<'PY'
from pathlib import Path
from orproof.branch_search import GROUPS, run
from tests.p7.sparse_scale import fixture
from tests.test_p7_branch_bytes import MODEL

empty = MODEL.replace(b"UP u y 2", b"UP u y 0")
cases = [("split", MODEL), ("ring", fixture(5, True)[0]), ("empty", empty)]
for name, raw in cases:
    for group in GROUPS:
        report = run(raw, Path(".tools/pilot220") / name / group, group)
        print(name, group, report["status"], report["calls"], len(report["history"]))
PY
```

### 17.62 核对原文检查点与派生割

按[清单 228](../legacy/README.md#228-二元变量界)准备干净检出。在仓库根目录生成千列环覆盖问题，每个顶点至少由相邻的两个决策变量之一覆盖。目标是使选中次数最少。将全部覆盖不等式相加可以得到目标下界 500，隔一个顶点选一个达到这个界。

```bash
d=.tools/ring1000
python -B -m tests.p7.sparse_scale 1000 --cycle --out "$d"
python -B -m orproof.blocks "$d/model.mps" "$d/point.sol" "$d/dual.json" --rows 32 --batch 32 --out .tools/proof1000
```

[分段定理](../../library/p7/SparseStages.lean)将[原始文件解析](../../library/p7/RawMps.lean)和[稀疏矩阵转换](../../library/p7/SparseBytes.lean)拆成可以单独重放的步骤。分节、行声明、列记录、右端项和变量界每批最多 400 条，构造矩阵时每批最多 200 列。起始状态为空，下一批以已核验的状态为输入。最后证明已覆盖完整列表。检查点由程序提议，Lean 重新计算每一次转移。[名称索引](../../library/p7/SparseIndex.lean)另有写入和查询定理，两个名称即使走过相同路径也要比较全文。

Table 17-62-1. 查看输出目录中的 `Replay.lean` 和 `report.json`

| 声明 | 要核对的内容 |
| --- | --- |
| `byteEq`、`tokenEq`、`scan` | 字节片段、换行顺序和完整分词一致 |
| `secOK`、`rulesOK`、`prefix*`、`colsOK` | 文件分节、约束类型、整数标志和全部列记录 |
| `valuesOK`、`limitsOK`、`layoutOK` | 右端项、变量界与原文布局 |
| `matrix*`、`mapping` | 稀疏列转行及原始字节到模型的等式 |
| `orderChecked`、`completeRows`、`pricesChecked` | 列次序、完整原约束列表和对任意赋值均相同的目标值 |
| `cut*`、`justified` | 有割时从原行编号推导每条割，再证明全部派生行同时成立 |
| `interval`、`fromBytes` | 原约束上的界、原文模型的可行性和界 |

默认顺序合并时，各块只传递尚未抵消的列系数。长距离共享列较多时可以加 `--tree`。此时[树形合并定理](../../library/p7/SparseResidual.lean)逐个核对父节点的余项等于左右子节点之和，允许不同块引用相同列。根节点余项必须为空。两种模式都要核对所有原约束及变量界。加入割之后，证明候选满足全部约束，并用已证的割推导将下界还原到原约束集合。

用[排班题准备方法](#1757-复核排班题的整数下界)取得模型和候选。以下命令分别统计分块和检验单条割。编号从 0 开始。

```bash
m=.tools/public-assignment/nursesched-medium-hint03.mps.gz
x=.tools/nurse-bound/nursesched-medium-hint03.candidate.sol
c=examples/p7/miplib/packing.json
python -B -m orproof.blocks "$m" "$x" "$c" --plan
python -B -m orproof.blocks "$m" "$x" "$c" --local-cut 5 --out .tools/nurse-cut5
```

`unverified_plan` 只统计预计条目。比较 `boundary_terms` 与 `tree_terms` 时还要看单个节点的峰值。`local_implication` 表示给定所选行时的推论已经证明，所选行与原文件的对应关系仍待核对。完整模式不能沿用这份局部回执。它必须重建原模型和全部派生行的证明。参见[千列对照记录](../development-status.md#148-m417-千列原模型与派生割)。

### 17.63 核对位掩码下界与原行对应

按[清单 228](../legacy/README.md#228-二元变量界)准备环境。给定非负整数最小化模型，先单独核对所有可行解都必须满足的下界。候选解的目标值和可行性要另验。以下示例从五个顶点的环开始。每条边至少有一个端点入选，五条约束相加得到入选数的两倍至少为 5。入选数是整数，因此下界为 3。

```bash
d=.tools/cycle5
python -B -m tests.p7.sparse_scale 5 --cycle --out "$d"
python -B -m orproof.packed "$d/model.mps" "$d/point.sol" "$d/dual.json" --batch 2 --from-bytes --out .tools/cycle5-lower
```

[证明生成器](../../orproof/packed.py)按列首次出现的顺序编号。一个自然数的第 $j$ 位代表第 $j+1$ 列是否出现。常数独立保存。正负系数分开记录，目标系数按二进制位拆分。生成器提议分块结果和最终余量。[位运算定理](../../library/p7/SparsePacked.lean)证明逐位求和与进位保持加权和。每条三行割都检查三行中至少出现两次的列集合。对非负整数赋值，这个集合的总和至多为 1。

[原行对应定理](../../library/p7/SparseBridge.lean)按 `source_rows` 回查稀疏模型。编号从 0 开始，等式展开成两行，最后是各列的下界和上界。它还检查每列的非负性、目标常数和目标各列的系数。余量为正的列允许保留，前提是其变量非负。当前入口要求选中的行除常数外只含 0、1 或 −1。正权重及缩放后的单个目标位权须小于 $2^{64}$，加权和与掩码用任意精度整数。

Table 17-63-1. 从输出目录区分结论

| 检查项 | 含义 |
| --- | --- |
| `projectedLower` | 假定给定行成立，内核已核验全部派生割、加权和、余量和整数取整 |
| `modelLower` | 原行、变量界和目标通过 `linked` 时，所证下界对该模型的每个可行解成立 |
| `projected_lower` 与 `linkage=runtime` | Lean 解释器从原文件复算上述对应关系，见 `Link.lean` 与 `link.log` |
| `kernel_lower` 与 `linkage=kernel` | 小模型加 `--from-bytes`，由 `packedFromBytes` 在内核中连同原文件解码和对应关系一起核验 |
| `primal=unchecked` | 这两种下界模式均未证明给定候选可行，也未证明最优 |

要验证分段解析和位掩码下界能使用同一个原模型，可运行[仓储对照](../../tests/test_p7_sparse_packed.py)。三件物品两两冲突，每选一件使费用降低 1。仅凭三个变量的上界，费用下界是 −3。程序从原文证明选一件可行，再对同一个模型应用三行割，把下界提高到 −1。最后由 `jointOptimum` 将可行性、目标值与最优性合并。

```bash
python -B -m unittest -v tests.test_p7_sparse_packed.Packed.test_shared_decoded_model
```

用[排班题准备方法](#1757-复核排班题的整数下界)取得输入。每次核验指定新的输出目录，先用原有入口核对候选及整数界，再用独立的证明程序核对下界。运行时模式仍依赖文本读入、按行分词和 Lean 解释执行。对大文件直接指定 `--from-bytes` 会触及单模块的资源限制。

```bash
m=.tools/public-assignment/nursesched-medium-hint03.mps.gz
x=.tools/nurse-bound/nursesched-medium-hint03.candidate.sol
c=examples/p7/miplib/packing.json
python -B -m orproof.packing "$m" "$x" "$c" --save .tools/nurse-interval.json
python -B -m orproof.packed "$m" "$x" "$c" --batch 96 --jobs 4 --out .tools/nurse-lower
```

核对 `report.json` 的三个输入摘要和 `modules` 中各模块的源码摘要、声明与公理。先检查 `numerator` 和 `scale`，再核对向上取整的 `lower`。解释器检查失败时不生成通过回执。对比[下界记录](../development-status.md#149-m417-位掩码下界与原行对应)时须区分内核已核验的前提和运行时仍需信任的步骤。

### 17.64 在同一模型上核对候选与下界

[联合入口](../../orproof/frame.py)接收非负、有整数上界的最小化模型。所有约束的非常数系数限于 0、1、−1，目标允许有符号整数系数。候选坐标限于 0 和 1，模型中的其他可行解仍可使用更大的整数。权重沿用[位掩码下界](#1763-核对位掩码下界与原行对应)的范围。在[清单 228](../legacy/README.md#228-二元变量界)的干净检出中，每次指定新的输出目录。

先用 102 列环覆盖复验。每列的上界为 2。将 102 条覆盖约束相加得到下界 51，隔一列选一个达到该界。将等价的原文解析分成小步后，原约束和上下界共 306 行，按 256 行和 50 行分别核对。

```bash
d=.tools/r102
python -B -m tests.p7.sparse_scale 102 --cycle --out "$d"
python -B -m orproof.frame "$d/model.mps" "$d/point.sol" "$d/dual.json" --out .tools/cycle224 --linkage staged --jobs 2
```

查看 `report.json` 里的 `status`、`linkage` 和 `original_model_kernel_proof`。两个整数相等时，还要确认它们对应哪一份模型。

Table 17-64-1. 选择从原文到结论的核对方式

| `--linkage` | 如何建立对应 | 结论范围 |
| --- | --- | --- |
| `kernel` | 在最终模块内核验解码、列名及全部行 | 小文件原文字节 |
| `staged` | 分片核验原文字节、解析和矩阵，再分批核对全部行，检查两个列表均已耗尽 | 原文字节，批次间传递已证的结论 |
| `stream` | [分块核验解析状态](#1765-核对流式解析)，再核验完整矩阵与全部行 | 原文字节 |
| `runtime` | 默认方式，Lean 解释器分块读入原文件，对比列顺序、每一行、非负性与目标 | 内核结论覆盖完整标准化模型，原文对应依赖运行时 |
| `normalized` | 只重放标准化模型，跳过原文件对应检查 | 适合定位计算和索引问题 |

按[排班题准备方法](#1757-复核排班题的整数下界)取得原文件、候选和割证书，再执行以下命令。对照[同版记录](../development-status.md#150-m417-完整行索引与联合证明)核验摘要。该记录使用旧版读取程序。新版运行时重放见[流式解析记录](../development-status.md#151-m417-流式解析与分块核验)。

```bash
m=.tools/public-assignment/nursesched-medium-hint03.mps.gz
x=.tools/nurse-bound/nursesched-medium-hint03.candidate.sol
c=examples/p7/miplib/packing.json
python -B -m orproof.frame "$m" "$x" "$c" --rows 384 --batch 96 --jobs 4 --linkage runtime --out .tools/nurse-joint
```

**怎样核对证据。** `--rows` 控制普通约束分组，`--batch` 控制下界证明的加权项分组。[联合定理](../../library/p7/SparseFrame.lean)用两个位掩码保存一行的正负列。对于给定候选，程序列出两个集合中被选中的位置。内核逐个消去对应位并检查结果为零，重复、遗漏或越界都会使核验失败。连续的同类变量界可以用一个区间表达，只有下界为 0 且上界至少为 1 时才直接应用二元候选的通用证明。

- `extent*` 分别证明每个分块的行数，`fullIndex` 证明树中每个编号对应完整行列表中的同一位置，`fullPoint` 核对候选满足所有约束，包括权重为零的行。
- `sound*` 在同一棵树中查找加权行和割的来源。`fullInterval` 核对候选目标值，并证明所有可行解都满足下界。
- `originalInterval` 的前提是原模型与完整行列表、变量界和目标一致。[分段对应定理](../../library/p7/SparseFrameStages.lean)支持由 `completeLink` 在内核中解除该前提。`frameFromBytes` 是原文字节模式的最终声明。
- 候选文件及权重文件由前端读取，回执绑定它们的摘要。Lean 核验的是具体候选、目标值和数学推导。文件摘要本身不能证明解析无误。

只有 `kernel_optimal` 把原始模型字节和最优性放在一个内核证明中。`normalized_bounds` 表示完整标准化模型的上下界仍有差距。若核验异常退出，保留失败日志，使用新目录重试。

### 17.65 核对流式解析

[联合入口](../../orproof/frame.py)的 `--linkage stream` 把原文件按换行切成片段。以下命令在[清单 228](../legacy/README.md#228-二元变量界)对应的干净检出中执行。先用 102 列环覆盖核对全部路径。每次重放使用新目录。

```bash
d=.tools/stream-ring102
python -B -m tests.p7.sparse_scale 102 --cycle --out "$d"
python -B -m orproof.frame "$d/model.mps" "$d/point.sol" "$d/dual.json" --linkage stream --jobs 2 --out .tools/stream-proof102
```

核对 `report.json` 中的 `linkage`、`scope`、`original_model_kernel_proof`、`modules` 和 `driver`。该例应得到 `kernel_optimal` 和最优值 51，`driver` 为空。对照[本轮记录](../development-status.md#153-m417-分批构造变量与约束行)核对原文件和最终模块摘要。

1. `scan*` 证明各片段的字节与分词相符。`byteEq` 和 `scan` 在相邻片段间恢复换行，按原顺序组合分词。
2. [流式解析器](../../library/p7/SparseStream.lean)保留分节位置、目标方向、行列索引、当前整数标记、右端项和变量界。程序按顺序提议状态。每个 `edge*` 在 Lean 内核中只处理当前一批片段，核验前后两个状态的关系。相邻证明必须共享同一状态。
3. `advance` 保持已读前缀与原解析器的一致性。`close` 将最终状态还原到 [`assemble`](../../library/p7/RawMps.lean) 的结果。`mapping` 合并各批稀疏矩阵转换的证明，再由[联合证明](#1764-在同一模型上核对候选与下界)完成行、变量界、目标和上下界的核验。

**大文件的范围。** 在排班题上仍使用上一节的 `runtime` 命令。[读取程序](../../library/p7/SparseStreamIO.lean)每次读取至多 65536 字节，保留跨块行，每 512 条分词记录推进一次。它会检查注释中的非法字节和 `ENDATA` 后的额外记录。这个入口的 `projection_checked` 表示解释器验证通过。文件读取、切行、分词及与标准化模型的对应仍属运行时检查。Python 前端仍读入完整输入。内核模式按[列分批核验](#1766-分批核对矩阵与目标系数)，再核对[布局、行与列名](#1767-核对变量布局与约束行)。尚未验证它能在排班题规模上完成。

### 17.66 分批核对矩阵与目标系数

在[清单 228](../legacy/README.md#228-二元变量界)对应的干净检出中使用 `--linkage stream`。下例有 256 列，环上交替选点可得到目标值 128。将所有覆盖约束相加，每个点被计数两次，可得相同下界。把变量 `n` 改为其他规模时保留新目录。

```bash
n=256
d=".tools/ring-$n"
python -B -m tests.p7.sparse_scale "$n" --cycle --out "$d"
python -B -m orproof.frame "$d/model.mps" "$d/point.sol" "$d/dual.json" --linkage stream --jobs 2 --out ".tools/checked-$n"
```

Table 17-66-1. 在 `report.json` 的模块声明中核对 256 列环覆盖

| 声明 | 应核对的内容 |
| --- | --- |
| `scan0` 至 `scan40` | 按原顺序核验 41 个字节片段，每片最多 32 行 |
| `edge0` 至 `edge5` | 5 批各 8 片，最后一批 1 片。相邻批次的状态必须相同 |
| `layoutOK`、`matrix0`、`matrix1` | 解析正常结束。稀疏矩阵从空状态出发，先处理前 128 列，再处理后 128 列 |
| `domain128`、`domain256` | 各列的下界形式和非负性符合要求。完整上下界还要在行核对时逐项匹配 |
| `prices128`、`prices256` | 对应位置的目标系数相同。稀疏目标中未出现的列也要核对其系数为零 |
| `lines768`、`completeLink`、`frameFromBytes` | 全部行、列名、目标常量及价格匹配，原始字节解码和最优性结论在同一定理中成立 |

[矩阵证明](../../library/p7/SparseStream.lean)用起始位置、长度和前后状态描述一批列。只有相邻位置和中间状态都吻合时才能合并，并要求列记录数与变量数均等于总长度。[分批核对](../../library/p7/SparseWindows.lean)按稀疏目标的降序检查价格。每批消耗对应的目标项，保留未处理的精确后缀。最后一批从完整的目标非常数项开始，第一批处理完后必须为空。

**只验证大文件的一段。** 取得[排班题原文件](#1757-复核排班题的整数下界)后，以下命令检验前 512 个物理行。正常输入与截取段各有一个摘要。截取范围从解压后的第一个字节开始，止于第 512 个 LF 前，不包含这个 LF。

```bash
m=.tools/public-assignment/nursesched-medium-hint03.mps.gz
python -B -m tests.p7.stream_prefix "$m" --lines 512 --jobs 2 --out .tools/schedule-prefix512
```

[前缀工具](../../tests/p7/stream_prefix.py)要求文件仍有后续内容，且解析器尚未到达结束状态。`prefixFromBytes` 只证明这一段字节的分词和解析状态。回执为 `kernel_prefix`，不产生上下界。前缀与完整文件的截取关系由 Python 核对。整份排班题仍使用[联合重放](#1764-在同一模型上核对候选与下界)。512 行的历史结果见[清单 226 记录](../development-status.md#152-m417-分批核验稀疏矩阵与列)，新版复验见[下一节](#1767-核对变量布局与约束行)。

### 17.67 核对变量布局与约束行

使用[清单 228](../legacy/README.md#228-二元变量界)。按[上一节](#1766-分批核对矩阵与目标系数)的命令分别生成 102、256 和 512 列环覆盖，保持 `--linkage stream`，每次使用新目录。在 [Lean 组装定理](../../library/p7/SparseAssembly.lean)中检查以下对应关系。

1. `variables*` 从解析结束时的原始列记录中取出连续一批。逐列检查整数标记、显式或默认下界、上界、上下界关系和列名顺序。相邻证明只能在同一解析状态的连续位置拼接。`layoutOK` 还检查列和变量两侧长度、目标声明、分节和标记是否正常结束。
2. `matrix*` 在同一布局上按列生成稀疏系数及变量界。完成后 `rows*` 按原始约束的声明顺序核验。每批最多 128 条原约束，展开后的不等式数量可以更多。`L` 保留残差，`G` 取相反数，`E` 同时生成这两行。右端项未出现时按零处理。
3. `rowsOK` 核对所有原约束已用完，并把逐批生成的行、变量界、目标和列名与原解码器的模型构造结果相连。`mapping` 核验解码对应，`frameFromBytes` 引用分批核准的 `columnOrder`。
4. 打开 `report.json`，先核对输入、候选和证书的摘要，再检查 `modules` 中各声明、源文件及公理日志。生成器会把候选解析状态、系数状态和行批次分别存为 Lean 定义。每次转移仍需内核证明。只生成这些定义不能认定核验通过。

**真实文件的前缀。** 下面的命令只核验排班题解压后前 2048 行，截取至第 2048 个 LF 之前。与[完整重放](#1764-在同一模型上核对候选与下界)使用同一输入。核对[本轮记录](../development-status.md#153-m417-分批构造变量与约束行)时应分开查看两份回执。

```bash
m=.tools/public-assignment/nursesched-medium-hint03.mps.gz
python -B -m tests.p7.stream_prefix "$m" --lines 2048 --jobs 2 --out .tools/schedule-prefix2048
```

要复核反例，运行 `python -B -m unittest -v tests.test_p7_sparse_frame.Frame.test_stream_rejects_substitution`。该测试混合等式与两种方向的不等式。保留输入字节和分词证明后，交换列名、漏掉等式的一侧或重复上一批行均应被拒绝。

**二元变量界。** 从清单 228 开始，前端接受三字段声明 `BV b a`，其中 `b` 是界集合名称，`a` 是变量名。它同时规定整数性和 0 至 1 的取值范围。重复写入任意一侧的界都会被拒绝。用 `python -B -m unittest -v tests.test_p7_sparse_frame.Frame.test_binary_bounds_and_mixed_rows` 复核纯变量界模型、混合约束和非法界。

### 17.68 核对半整数割和首次换列

**重放给定证书。** 使用[排班基线](#1757-复核排班题的整数下界)的原文件和整数候选。先执行[清单 232](../legacy/README.md#232-互补分支决策重放)的预检。重放需要 Python 和 Lean，无需求解器。

```bash
m=.tools/public-assignment/nursesched-medium-hint03.mps.gz
x=.tools/nurse-bound/nursesched-medium-hint03.candidate.sol
c=examples/p7/miplib/rounding.json
python -B -m orproof.rounding "$m" "$x" "$c" --save .tools/half-replay.json
```

[新证书](../../examples/p7/miplib/rounding.json)中 `model` 绑定解压后的字节，`scale` 是正整数。行号和列号从零开始。原行按声明顺序跳过目标行，列按首次出现排序。`G` 行取反，`E` 行生成割时使用原方向。每条 `cuts` 记录给出来源行号和选用上界的列号。生成一条新行后才可引用它。`weights` 给出行号和非零整数乘子，只有原等式允许负乘子。

将来源相加得 $a^T x\le b$。每个奇系数都加一条相应的变量界。对选用上界的列加 $x_j\le u_j$，其余加 $-x_j\le -l_j$。令调整后的系数和右端为 $a'$ 与 $b'$。所有系数均为偶数，整数解满足 $(a'/2)^T x\le\lfloor b'/2\rfloor$。这一步也适用于负右端。最后按剩余目标系数的符号选用变量界，合并后除以尺度并向上取整。

[Lean 运行时](../../library/p7/SparsePoint.lean)重读原文并检查候选、推导次序、调整和乘子，拒绝混合连续变量、缺失整数上界、非零目标右端和不支持的记录。该入口沿用 `UP`、`LO`、`FX` 与整数标记的最小化子集。回执中的 `original_model_kernel_proof` 仍为 `open`。当前运行时界和原有标准化模型的内核结论分列。

**核验数学推导。** [证明生成器](../../orproof/half_frame.py)将原模型中的有符号单位系数行和整数界交给已有分块证明，按依赖顺序为嵌套割生成[取整证明](../../library/p7/SparseHalf.lean)。每个非零下界调整和每个上界调整都须引用实际约束。零下界可以通过变量非负性补足。用位平面表示取整后大于 1 的系数。核验器检查来源行、系数余量、取整方向、最终价格和候选。早期 `triangles` 格式仍使用第 17.64 节入口。

```bash
python -B -m orproof.half_frame "$m" "$x" "$c" --jobs 3 --out .tools/half-model
python -B -m unittest -v tests.test_p7_half_integral
```

默认 `runtime` 将内核定理绑定到标准化模型，原文件与模型的双向对应由运行时复核。`--linkage stream` 额外要求内核从字节证明解码对应。先用测试中的奇环核对两种行列顺序。生成一份证明计划、通过一个取整引理或完成部分模块都不能代替最终回执。

**重新搜索。** 在另一个目录使用 [HiGHS 提议器](../../orproof/rounding_search.py)，本次用 `highspy` 1.16.1。它对紧约束中的非边界变量做模二消元，寻找相加后可以取整的行组。每步保存完整的父行依赖，最后用同一入口重算选中证书。搜索超时或求解器的局部最优不能提高全局下界。

```bash
python -B -m orproof.rounding_search "$m" "$x" --seed 17 --rounds 5 --seconds 240 --kernel runtime --jobs 3 --out .tools/half-search
for strategy in rows static adaptive direct neighborhood
do
  python -B -m orproof.packing_search "$m" "$x" examples/p7/miplib/packing.json --strategy "$strategy" --out ".tools/compare-$strategy"
done
```

搜索计时与重放计时分开。`--kernel runtime` 自动生成标准化模型证明，`--kernel stream` 还要从字节证明模型对应。省略该选项只做精确运行时重放。核验成功后 `joint.json` 绑定输入、搜索轨迹、运行时回执和证明回执的摘要。模型、点、证书或区间不一致时不生成联合回执。该记录不证明程序与算法逐步对应。

**在新目录重建证明。** 搜索完成时将输出的 `joint_sha256` 单独登记。把原文件、候选、`input.json`、`trace.jsonl`、各轮 `proposal*.json`、`runtime.json`、`proof/report.json` 和 `joint.json` 交给复核者。复核者使用相同清单和工具链，将事先登记的摘要写入环境变量 `JOINT_SHA256`。旧版清单和本次的程序摘要不能混用。

```bash
python -B -m orproof.rounding_search "$m" "$x" --replay .tools/half-search \
  --expect "${JOINT_SHA256:?}" --jobs 2 --out .tools/half-rebuilt
```

复核不调用 HiGHS，也不载入交付目录中的可执行文件。入口先核对程序版本、输入、轨迹顺序和每轮证书，再用当前源码重新生成并编译证明。运行时结论、模块源码摘要、定理名、公理依赖、原文对应方式和区间必须相符。耗时和编译产物封印按本次运行记录。成功时 `replay.json` 绑定原联合回执及两份新回执。重放只核实最终证书的数学结论和材料一致性，不确认每次浮点搜索决策的正确性。

**原文与开销。** [前缀工具](../../tests/p7/stream_prefix.py)的 `--first-column` 从文件头找到首次换列，要求首列由整数标记覆盖。Lean 证明分词、解析状态、目标行名、首列名、全部系数及下一个列名。用 `--split` 可强制在指定行后改变字节块和解析批次。首列测试只覆盖一个前缀，Python 负责截取。以下是开发目标命令，已完成的规模查[开发记录](../development-status.md#155-m417-联合证据与连续前缀)。

```bash
python -B -m tests.p7.stream_prefix "$m" --first-column --split 14072 --jobs 2 --out .tools/column-split
python -B -m tests.p7.stream_prefix "$m" --first-column --jobs 2 --out .tools/column-default
python -B -m tests.p7.stream_prefix "$m" --columns 128 --width 16 --jobs 2 --out .tools/columns-128
python -B -m tests.p7.frame_profile "$m" --cursor-columns 512 --out .tools/cursor-512
python -B -m tests.p7.stream_prefix "$m" --columns 512 --width 16 --jobs 2 --out .tools/columns-512
python -B -m tests.p7.sparse_scale 512 --cycle --out .tools/profile-model
d=.tools/profile-model
python -B -m tests.p7.frame_profile "$d/model.mps" --point "$d/point.sol" --certificate "$d/dual.json" --joint 1024 --out .tools/profile-ring
python -B -m tests.p7.frame_profile "$m" --lines 2048 --out .tools/profile-prefix
```

`--columns` 指定从文件头开始要核验的完整整数列数，`--width` 指定一批核对多少列。工具读到下一列的第一条记录为止。Lean 检查列数与换列位置，逐批核对原始顺序、列名、整数标记和系数。最终的 `columnsFromBytes` 同时引用连续字节解析和每批结论。`kernel_columns` 只证明此前缀，不能推出全模型可行或最优。

[分测工具](../../tests/p7/frame_profile.py)另需 `psutil`。`--cursor-columns` 仅生成解析状态并检查矩阵长度，省略了字节和转移证明，详见[诊断对照](../development-status.md#157-m417-多列证明与解析状态复用)。使用 `--joint` 时三个单项模块只导入原检查的前置模块，保留原组合检查及最终定理。每半秒按模块摘要匹配 Lean 子进程，Windows 报告观测到的进程峰值工作集，缺样记为空。性能记录不用于签发数学回执。

**记录编码对照。** [通用记录定理](../../library/p7/SparseRecords.lean)把缩进、字段、尾随空格还原为字节，并证明按字段取词与原分词器一致。以下命令从同一份解压文件取样。起始行从 1 计数，输出目录须为新路径。

```bash
python -B -m tests.p7.frame_profile "$m" --record-samples 129 15361 --out .tools/record-comparison
python -B -m tests.p7.stream_prefix "$m" --records --lines 256 --jobs 2 --out .tools/record-prefix
python -B -m tests.p7.stream_prefix "$m" --records --columns 512 --width 16 --jobs 2 --out .tools/record-columns
```

第一条命令对每个起点取 128 行，交替采用原方法在先和新方法在先的顺序。两种方法串行编译，各检查四块的字节等式和分词定理。检查 `profile.json` 的 `record_samples`、`modules` 和 `observed_bytes`。两组样本必须全部适用新编码，缺行或混入标题时拒绝比较。性能样本没有证明完整解析。

后两条命令从文件头连续核验。`--records` 仅用于每块不超过 4096 字节、各行为空或以空格起始的可打印 ASCII 块。含标题、行首注释或回车的块在生成前选用原检查器。查看 `report.json` 中 `record_encoding.encoded` 和从 0 计数的 `fallback_indices`。内核拒绝后不重试。核对前缀摘要、列边界、系数和公理依赖，比较两种方法时保持输入、切分、并发和缓存条件一致。结果范围见[记录编码试验](../development-status.md#161-m417-稀疏记录编码对照)。

**按字节区间拼接。** [窗口证明入口](../../tests/p7/span_prefix.py)用[区间定理](../../library/p7/SparseSpan.lean)核对原文字节长度、分词和解析状态转移。每块用从 0 开始的半开区间表示。相邻区间之间保留一个换行字节，最终由 `covered` 和 `exactSize` 核对从 0 开始的完整前缀。输入文件由运行时读取。区间证明约束的是交给 Lean 的字面量。

```bash
python -B -m tests.p7.span_prefix "$m" --lines 1024 --jobs 2 --out .tools/span-separate
python -B -m tests.p7.span_prefix "$m" --lines 1024 --jobs 2 --fuse --out .tools/span-fused
python -B -m tests.p7.span_prefix "$m" --columns 512 --probe-windows 54 55 79 --out .tools/span-local
python -B -m tests.p7.span_prefix "$m" --columns 512 --jobs 2 --fuse --out .tools/span-columns
```

前两条命令对同一前缀作冷重放。默认将字节块与解析步骤分开编译。`--fuse` 将同一窗口的声明放在一起。核对两份 `report.json` 的输入摘要、范围、所有声明名和公理依赖。模块划分不同会改变导入和模块摘要。输出目录须为新路径。

第三条命令只做诊断，另需 `psutil`。窗口编号从 0 开始。程序从文件头生成候选状态，依序核验所选窗口内的字节、转移及列边界。未选窗口的状态仍为提议。`windows.json` 和 `profile.json` 标记为 `profile_only`，不生成 `covered` 或 `columnsFromBytes`。第四条命令才从初始状态逐窗核验至指定列数。列模式下 `ranges` 记录入口和出口状态编号、已闭合列数和活动列名。检查每个 `boundary` 的审计记录以及最后的列结论。可用 `--split` 在指定物理行后强制切分，测试跨窗口续写同一列。

**核对修订后的前缀。** [修订对照入口](../../tests/p7/span_session.py)先核验父版，再在同一临时目录复用直接父版的已核验模块，最后销毁该目录，在新目录从头核验修订版。下面用两个输入文件的前 512 个完整整数列作比较。小模型测试改动跨窗口列的一个系数。

```bash
python -B -m unittest -v tests.test_p7_span_prefix tests.test_p7_span_session
python -B -m tests.p7.span_session "$parent" "$revised" --columns 512 --out .tools/span-revisions
```

检查 `comparison.json` 的 `parent`、`revised` 和 `cold`。模块键绑定工具链、生成器、任务、允许公理、声明、模块源码和直接依赖。根模块另绑定完整文件摘要及前缀信息。临时编译文件和审计结果须通过封印检查。修订版和空缓存版的命题、范围、模块图与公理记录须逐项相同，空缓存版不能有复用记录。时间独立计量。入口不导入历史目录中的编译文件。

### 17.69 复核互补整数分支

[分支提议器](../../orproof/split_search.py)从松弛解中选择接近半整数的分量 $x_j$，令 $t=\lfloor x_j\rfloor$。分别在 $x_j\le t$ 和 $x_j\ge t+1$ 下求解。两侧可以使用不同乘子和尺度，共享的割只能来自原约束、全局变量界及先前的全局割。没有两份可核验证书时，入口不能签发新的全局界。

[分支定理](../../library/p7/SparseSplit.lean)从左支的整数表达式 $h(x)=x_j-t$ 构造右支 $1-h(x)$。每个叶子只能在本支条件下证明同一目标不等式。两个条件覆盖全部整数点，因而可以取两支下界的较小值。最终仍须在同一棵约束树上检查候选、费用和原文对应。

先用[双三角形用例](../../tests/test_p7_packed_split.py)核验并篡改叶子，再按[排班题输入](#1768-核对半整数割和首次换列)重放[固定提议](../../examples/p7/miplib/split.json)。证书中的行号和列号从零开始，`multiplier` 只对应本支的附加条件。其余乘子和全局割沿用上节约定。

```bash
python -B -m unittest -v tests.test_p7_packed_split
python -B -m orproof.packed_split "$m" "$x" examples/p7/miplib/split.json --linkage runtime --jobs 3 --out .tools/split-fixed
python -B -m orproof.split_search "$m" --warm "$c" --point "$x" --kernel runtime --seed 17 --seconds 240 --jobs 3 --out .tools/split-search
```

第一条排班命令无需安装 HiGHS。另一条重新搜索并调用同一[证明生成器](../../orproof/packed_split.py)。不提供 `--point` 和 `--kernel` 时只保存提议。使用 `stream` 时还需从原始字节核验模型对应。两种模式都不把求解器的数值状态当作定理。`leaf_estimates` 用于解释选界依据，内核核验的是每个叶子对最终共同下界的证明。

可在搜索命令后加 `--candidates 16` 比较多个候选变量。每次换列前删除上一条局部约束并恢复根松弛的基。两支共用同一尺度，按原行、全局割、分支乘子及变量界余项重算整数分子。选择两支中较小分子最大的候选，同分保留先出现的候选。保留各次的 `candidate*.json` 与轨迹。只对选中的证书签发联合回执。搜索用时上限由所有候选共享，证明用时另计。

**从观测重放分支选择。** 完成搜索后，在独立位置保存命令输出的 `joint_sha256`。复核端从该记录设置 `SPLIT_PIN`，使用同一模型、可行点与预加载割，另建输出目录。不要从待验目录重新计算期望值。若搜索时没有提供 `--warm`，复核时也应省略该选项。

```bash
python -B -S -m unittest -v tests.test_p7_split_replay
python -B -S -m orproof.split_search "$m" --warm "$c" --point "$x" --replay .tools/split-search --expect "${SPLIT_PIN:?}" --jobs 3 --out .tools/split-replay
```

复核时仅读取保存的数据，使用本地版本的程序和 Lean 重新构造证明。即使选中的答案相同，落选提议、顺序、乘子、版本或证明依赖变化也会导致拒绝。成功后查看 `replay.json`。其中 `search_decisions` 仅说明能从给定观测重建决策，`program_correspondence` 仍为 `open`。模式由原回执决定，`runtime` 仍依赖原文对应检查。旧版轨迹缺少松弛观测，不能用于本项验收。

### 17.6.10 核对整组变量交换

[实验入口](../../tests/p7/block_neighborhood.py)尝试移去一组列集合互不相交、系数一致的等式，再按其余约束计算变量连通分量。要求每条连接等式恰好从同一批分量中各取一列。无关联的分量沿用原解。按当前代价和各组承担任务的差异排列组合。每轮只放开所选的组，将其余列代入约束和目标常数，并要求整数费用至少降低 1。未发现这种结构时拒绝本策略。

**先重放指派对照。** 下列 Bash 命令将[测试数据](../../tests/test_p7_block_neighborhood.py)写入新目录，复核初始费用为 2 的解，搜索后保存回执摘要。在同一台机器演示时直接使用刚保存的摘要。独立复核时由评估者在收取材料前单独保管摘要。成功后 `kernel_exchanges` 应为 1，最优值应为 0。

```bash
python -B - <<'PY'
from pathlib import Path
from orproof.packing import digest
from orproof.packing_search import encoded
from tests.test_p7_block_neighborhood import MODEL, POINT

out = Path(".tools/assignment-exchange")
out.mkdir(parents=True, exist_ok=False)
(out / "model.mps").write_bytes(MODEL)
(out / "point.sol").write_bytes(POINT)
cert = dict(model=digest(MODEL), scale=1, weights=[], cuts=[])
(out / "lower.json").write_bytes(encoded(cert))
PY
p=.tools/assignment-exchange
python -B -m tests.p7.block_neighborhood "$p/model.mps" "$p/point.sol" "$p/lower.json" --width 2 --rounds 3 --seconds 60 --out "$p/search"
pin=$(python -B -c 'from pathlib import Path; from orproof.packing import digest; print(digest(Path(".tools/assignment-exchange/search/runtime.json").read_bytes()))')
python -B -S -m tests.p7.block_replay "$p/model.mps" "$p/point.sol" "$p/lower.json" "$p/search" --expect "$pin" --out "$p/proof" --linkage stream --jobs 2
```

**再核对排班模型。** 沿用[排班输入](#1768-核对半整数割和首次换列)中的 `m`、`x` 和 `c`。前两条命令分别验证小模型与搜索真实模型。最后一条从独立保管的 `runtime.json` 摘要恢复搜索过程，重新生成候选和完整标准化模型的证明，输出到新目录。

```bash
python -B -S -m unittest -v tests.test_p7_block_neighborhood
python -B -m tests.p7.block_neighborhood "$m" "$x" "$c" --width 2 --rounds 40 --seed 17 --seconds 240 --out .tools/exchange
python -B -S -m tests.p7.block_replay "$m" "$x" "$c" .tools/exchange --expect "${EXCHANGE_PIN:?}" --out .tools/exchange-proof --linkage runtime --jobs 2
```

[重放器](../../tests/p7/block_replay.py)逐步核对分解、原列序、固定集合、目标常数及费用变化。局部无解和超时仅作观测。选择 `--linkage stream` 后，还须核验原文字节。若有改进，另为每次交换生成[代入与恢复定理](../../library/p7/SparseNeighborhood.lean)，核验局部点、全局点和归还原列序后的每一项。查看 `replay.json` 的 `kernel_exchanges`。该值为零时不能声称已证明某次交换。局部求解器的运行过程及 Python 程序对应仍待证明。

### 17.6.11 核对分组定价、分支与界传递

**先按保证生成义务。** [实验入口](../../tests/p7/price_obligations.py)的 `statement(raw, goal, program)` 只接收原始 MPS、目标和点与线性式，不接收证书。目标绑定原文摘要和整数值。请求 `upper` 时检查原始点和给定费用相等，请求 `lower` 时检查各线性式在全部可行点上的下界及其向目标的传递，`optimal` 要求两者同时成立。小模型的表达式第 0 列是常数，变量从 1 起算。权重引用解码后的不等式，编号从 0 开始。等式展开为两个方向。

[定价引理](../../library/p7/SparsePricing.lean)要求加权约束与目标的所有系数和常数精确抵消。线性式可带一个整数分支 `split`。给出 $g(x)$ 后，系统分别要求在 $g(x)\le 0$ 与 $1-g(x)\le 0$ 上证明同一下界，自动生成覆盖要求。只有覆盖成立后，父结论才能引用该界。缺失一支时不签发父结论。此处尚未覆盖任意嵌套、循环或程序实现对应。

```bash
python -B -m tests.p7.price_calibration .tools/pricing-controls
python -B -m unittest -v tests.test_p7_price_obligations tests.test_p7_pricing_replay
```

**把代入与分支放在同一原题上。** 请求上界或最优性时可附加 `exchange`。用 `old`、`before`、`free`、`local` 给出旧点、旧费用、从 0 编号的自由列和局部点。系统增加列映射、严格改进和恢复向量三项义务。恢复向量必须等于当前候选，局部限制不能参与全局下界推导。[联合测试](../../tests/test_p7_price_obligations.py)在三角覆盖模型上把第三列从 1 改为 0，再用第一列的互补分支证明最优值 2。替换为另一个同价可行点也会在恢复步骤被拒绝。

[对照程序](../../tests/p7/price_calibration.py)按模型保存每轮输入、父修订摘要、待证命题、诊断和冷重放。查看 `trials.jsonl` 中的 `request` 和 `parent`。用 `replay(path, out, expected_request)` 从独立保存的请求摘要重建源码，忽略交付的 Lean 文件和旧回执。缺证明记为 `open`。只有 Lean 明确判定具体核验条件为假才记为 `invalid_witness`，原始诊断和内核状态一并保留。该状态不说明数学命题本身必假。给定证明和注入错误的记录只用于校准。

**重放大模型。** 沿用[半整数割的输入](#1768-核对半整数割和首次换列)中的 `m`、`x` 和 `c`。下列第一条命令仅需 Python 和 Lean，其他命令另需 HiGHS。输出目录都须为新路径。先重放[固定证书](../../examples/p7/miplib/pricing.json)，再选择是否重新搜索。

```bash
python -B -m tests.p7.pricing_replay "$m" "$x" examples/p7/miplib/pricing.json .tools/pricing-proof --jobs 2
python -B -m tests.p7.pricing_search "$m" "$c" .tools/pricing-search --passes 3 --seed 17
python -B -m tests.p7.pricing_replay "$m" "$x" .tools/pricing-search/proposal.json .tools/pricing-new --jobs 2
```

[搜索](../../tests/p7/pricing_search.py)按连接等式分解，保留未与连接行相交的分量。大模型的列和原约束都从 0 编号，原约束跳过目标行，等式不拆号。与小模型的编号约定分开。令原目标为 $c^T x+c_0$，连接等式为 $Ax=b$，价格为 $w$。每个分组给出线性式 $f_i(x)$，全部分组之和须等于 $(c+A^T w)^T x$。若整数费用 $f_i(x)$ 满足 $k_i f_i(x)\ge n_i$ 且 $k_i>0$，原目标满足

$$
c^T x+c_0 \ge c_0-w^T b+\sum_i \left\lceil n_i/k_i \right\rceil .
$$

[证明生成器](../../tests/p7/pricing_replay.py)从原约束、变量界和已证割建立分组证明。[取整定理](../../library/p7/SparseDivide.lean)对任意受支持的正整数尺度核对系数和常数。最后在同一棵约束树上核验完整目标和原候选。分块策略、局部 LP 的最优性及浮点计算均不作为前提。检查 `report.json` 的 `status`、`groups` 和 `original_model_kernel_proof`。最后一项为 `open` 时，原文对应仍依赖 Lean 运行时。

**比较候选恢复。** [恢复实验](../../tests/p7/pricing_recovery.py)给直接求解和先定价再恢复两种策略相同的搜索时间上限。定价组最多用 80% 的搜索时间求各块候选，再放开与原点取值不同的列，固定其余列，恢复全部连接约束并求解。两组均保留原解作为起点。额外的运行时复核单独计时。此处复核用原有半整数割证书，返回的下界与分组证明分列。

```bash
python -B -m tests.p7.price_calibration .tools/recovery-controls --compare-recovery
for method in priced direct expanded
do
  python -B -m tests.p7.pricing_recovery "$m" "$x" "$c" ".tools/recover-$method" --method "$method" --seconds 180 --seed 17
done
```

在二元题和指派题中，三种恢复策略共用局部观测和起点。`expanded` 额外放开与改变列处于同一连接等式的替代列。`direct` 放开全部列。真实题的三次搜索各自运行，限时导致的局部观测差异须单独记录。

**拆测稀疏核验。** 前两条命令分开测量字节核对、索引、状态转移与边界观察，只产生采样记录。`--row-index` 限于只含约束声明的窗口。最后一条命令使用[字符对应定理](../../library/p7/SparseChars.lean)在映射到字节前证明字符列表相等。只对不超过 2048 字节的合格记录块选择这条路径，其他块沿用原有字节核验。最终仍要求原始字节、长度、完整列和下一列边界的根结论。

```bash
python -B -m tests.p7.span_phases "$m" .tools/span-phases --columns 512 --windows 10 50 60 79
python -B -m tests.p7.span_phases "$m" .tools/span-index --columns 512 --windows 10 50 --row-index
python -B -m tests.p7.span_prefix "$m" --columns 512 --width 16 --jobs 2 --fuse --chars --out .tools/span-chars
```

### 17.6.12 从执行轨迹重放小型 MPS 的最优性

**适用范围。** [实验入口](../../tests/p7/machine_trial.py)接收确定性的单文件 ORProof 程序、二元最小化 MPS 和证明材料。原模型最多 64 列、64 条声明约束，另有变量上下界。此处使用小型稠密输入，排班题继续走[大模型分组证明](#17611-核对分组定价分支与界传递)。只对输入实例核验。未将多个实例上的成功推广为问题族定理。

**程序接口。** 令 $n$ 为列数，$m$ 为展开后的约束数，$\mathrm{size}=mn$。程序读取 `n`、`m`、`size`、目标常数 `bias`、目标系数 `cost`、按行排列的矩阵 `a` 和右端 `b`。变量和输入向量从 0 计数。等式展开为正反两个方向，随后每列附下界和上界。返回长度为 $n$ 的二元向量 `x`。提交对象包含 `source`、`parts` 和 `witnesses`。点和费用从执行中提取，不允许另交答案。分组证书的常数和变量索引沿用第 17.6.11 节。

**证明边界。** 运行时只检查可行性，关闭穷举最优点的反馈。Lean 从 MPS 字节重建约束表，核对栈机输入、执行事件、费用和输出点。[连接定理](../../library/p7/SparseMachine.lean)将相同输入和相同输出绑定到唯一核验轨迹。最终的 `certifiedResult` 要求轨迹、可行点与全局下界引用同一模型。缺少有效下界时独立重放上界。检查 `report.json` 中的 `lower`、`upper`、`optimal` 和 `feasibility`。源码解析和向类型化控制流的编译仍有运行时信任，详见 `frontend_correspondence`。

**从公开样例复核。** Bash 示例在含完整工具链的新检出中运行。先按[清单 232](../legacy/README.md#232-互补分支决策重放)设置环境。每次使用空输出目录。演示中的摘要来自本机，外部复核应使用另行保存的请求摘要。

```bash
set -e
export LEAN_NUM_THREADS=1
python -B -m unittest -v tests.test_p7_machine_trial
python -B - <<'PY'
from pathlib import Path
from tests.p7.machine_controls import public_cases
from orproof.packing_search import encoded

out = Path(".tools/public-machine")
out.mkdir(parents=True)
name, raw, candidate = next(public_cases())
(out/"model.mps").write_bytes(raw)
(out/"candidate.json").write_bytes(encoded(candidate))
PY
d=.tools/public-machine
python -B -m tests.p7.machine_trial "$d/model.mps" "$d/first" --submission "$d/candidate.json"
pin=$(python -B -c 'import json,sys;print(json.load(open(sys.argv[1]))["request"])' "$d/first/report.json")
python -B -m tests.p7.machine_trial "$d/first" "$d/cold" --replay "$pin"
```

**分组与修订。** [分发程序](../../tests/p7/machine_study.py)先固定接口、工具版本、初始输入、种子及预算，再核验每题的完整参考和初始失败。相同的输入只核验一次并冷重放，不为种子重复计数。[选择题校准样例](../implementation-plan.md#1163-怎样判断系统自动识别了该证明什么)仅限开发，所有分组使用其他输入。旧版 `public-machine-study-v1` 留作诊断，禁止分发。第二、三版保留作历史对照，当前使用[第四版](#17616-核对不可行点与分组成绩)的独立清单。组织者须在核对清单后分发。

```bash
python -B -m tests.p7.machine_study prepare .tools/public-study
```

Table 17-6-12-1. 每位参与者只获得一个输入包及独立保管的包摘要。

| 路径末段 | 参与者可见材料 | 修订约束 |
| --- | --- | --- |
| `A` | 原题、接口、预算、完整程序和证书 | 固定参考 |
| `B` | 原题、接口、预算和剥离证明后的算法骨架 | 保持算法，补全证明 |
| `C` | 原题、接口和预算 | 自行构造程序和证明 |
| `fixed` | 给定首版、是否通过及经核验的界 | 固定程序源码 |
| `minimal` | 与固定组相同 | 可修订程序和证书 |
| `detailed` | 另有失败位置、状态及缺失义务 | 可修订程序和证书 |

反馈实验中的 `proof` 和 `algorithm` 分别表示人为注入的证明错误和决策错误。组织者保存每位参与者的完整有序历史，JSON 数组元素为 `candidate` 与 `rationale`。后者记录算法来源、决策依据和修改理由。下列命令由组织者运行。传给参与者的只有最新一轮的 `feedback.json`。

```bash
python -B -m tests.p7.machine_study submit "$packet" "$history" "$out" --expect "$packet_pin"
```

参与者不得访问组织者目录、其他组材料、旧回执或参考源码。使用新的隔离环境，并由外部运行方记录 Agent 版本、输入、时长、令牌、内存、线程、调用及所有提交。分发脚本只能检查包、程序限制、提交次数和本地核验耗时。它不能强制隔离对话，不能证明外部预算一致，也不能证明提交前未删除失败轮次。结构摘要抹去局部变量名和数值，只供初筛，研究结论还须核对真实轨迹和移除结构改动后的结果。

**归档复核。** 生成和提交须使用同一份干净源码、工程基线和工具链。第四版在 `05f6eee` 生成和复查。第三版在 `12c6d13` 生成和复查。第二版在 `dee4026` 生成，在 `8acb534` 使用[复查工具](../../tests/p7/machine_review.py)。组织者在复查版本中运行以下命令。令 `study` 指向前一命令生成的目录，`plan_pin` 取自另行保管的 `plan.json` 摘要。运行耗时参与组内预算分配，重新生成会得到新摘要。

```bash
python -B -m tests.p7.machine_review review "$study" --expect "$plan_pin" > review.json
python -B -m unittest -v tests.test_p7_machine_review
```

复查程序核对披露字段、剩余预算、首版、请求、冷重放产物和实际执行，重新生成对应的 Lean 源码。报告逐项列出实例定理、依赖和分支事件。它不重新调用 Lean，数学结论仍须用上面的 `--replay` 入口重放。原始包的独立摘要、受控分发和预算凭据由组织者另存。

**开发者修订对照。** 以下命令重建已知错误，保存修改理由，在新目录中修订并分别冷重放。读 `chain.json` 中的父请求、执行分支、费用与界。第三组从同一程序移除一层循环，保留初始选择，再恢复原程序。三组均使用已知材料，不计为参与者提交。

```bash
set -e
export LEAN_NUM_THREADS=1
python -B -m tests.p7.machine_review repair cover1 proof .tools/fix-proof
python -B -m tests.p7.machine_review repair assignment1 algorithm .tools/fix-rule
for task in choose2 choose3 choose4
do
  python -B -m tests.p7.machine_review repair "$task" ablation ".tools/loop-$task"
done
```

### 17.6.13 重放多层下界和局部分离实验

**多层依赖。** [小模型入口](#17612-从执行轨迹重放小型-mps-的最优性)的 `parts` 可以通过 `uses` 列出较早线性式的索引，从 0 开始。每个索引只能列一次。权重按列出的顺序排列且必须为正。带 `split` 的线性式把同一份依赖交给两个分支，必须先证明覆盖才能供后续引用。未被其他项引用的线性式按原顺序传给 `globalBound`。不写 `uses` 时，全部线性式直接供最终界使用。旧实验仍在原冻结版本重放。

[覆盖对照](../../tests/test_p7_bound_dependencies.py)先证明 $x+y\ge 1$。若 $z\ge 1$，则三项之和至少为 2。若 $z\le 0$，将第一条界与另外两条覆盖约束的两倍相加，得到 $3(x+y+z)\ge 5$，再用整数性得到相同结论。覆盖两支后，用 $y\ge 0$ 推出目标 $x+2y+z\ge 2$。程序的返回点与这个界在同一个原文模型上核验。

```bash
set -e
export LEAN_NUM_THREADS=1
python -B -m unittest -v tests.test_p7_bound_dependencies
python -B - <<'PY'
from pathlib import Path
from tests.test_p7_bound_dependencies import run_chain
for r in run_chain(Path(".tools/chain")):
    print(r["request"], r.get("first_failure"), r["lower"], r["upper"])
PY
```

**局部割和价格对照。** 从[大模型输入](#17611-核对分组定价分支与界传递)取得 `m`、`x`、`c`。前两项为同一排班实例的 MPS 和费用 115 的可行解，`c` 是 [原有割与乘子](../../examples/p7/miplib/rounding.json)。以下搜索另需 HiGHS。组织者为每次运行指定新目录。

```bash
set -e
export LEAN_NUM_THREADS=1
python -B -m unittest -v tests.test_p7_local_pricing
python -B -m tests.p7.pricing_search "$m" "$c" .tools/local-fixed --passes 3 --seed 17 --local-rounds 12 --refinements 3 --hold-prices
python -B -m tests.p7.pricing_search "$m" "$c" .tools/local-walk --passes 3 --seed 17 --local-rounds 12 --refinements 3
python -B -m tests.p7.pricing_replay "$m" "$x" .tools/local-walk/proposal.json .tools/local-proof --jobs 2
```

[提议程序](../../tests/p7/pricing_search.py)按连接等式分组，初次定价后在各块的紧约束上尝试半整数割。每个分量每轮最多追加 16 条。局部行和变量索引必须转回全局编号，保留所有被引用的上游割。价格探索组在两次分离间尝试邻近价格，逐轮拆分相同初始乘子的行组。固定组在相同的位置重复求解当前价格。两个选项都不改变证明规则。

查阅 `settings.json` 和 `history.jsonl`。比较 `separation_input` 中的局部解和价格，`separation` 中新增的割，`epoch` 中的取整前后数值。两组价格评估次数相同，实际分离次数及耗时须单列。求解器输出只能提出候选。最终以[冷重放](../../tests/p7/pricing_replay.py)的 `report.json` 为准，核对原始输入、点、证书和运行时对应检查。

**重放已经提交的候选。** 若不做价格搜索，可以直接使用第 1.67 节的[固定证书](../../examples/p7/miplib/pricing-refined.json)。下列命令也用于复核同一输入的字节前缀。价格证明与原文前缀的目标不同。全文件 SHA-256 为 `a04867f5d1cb274d811990761c6e74986beaa58c157e32657d80660a831d3a3d`，费用 115 的点为 `dbdd9bc18870a0c8e837d1e16878ac5243c4a5a70e7aab690edb7d5fc0d408a2`。压缩输入以解压后的内容为准。

```bash
set -e
export LEAN_NUM_THREADS=1
python -B -m tests.p7.pricing_replay "$m" "$x" examples/p7/miplib/pricing-refined.json .tools/price-66 --jobs 2
python -B -m tests.p7.span_prefix "$m" --columns 512 --width 16 --jobs 2 --fuse --chars --bundle 4 --out .tools/columns-512
```

**单独计时。** 关闭由组织者启动的其他核验任务后分别运行两个版本。单窗口版本去掉 `--bundle 4`，另选输出目录。合并版将四个连续窗口的原证明放入同一个模块。检查两个报告中相同的输入摘要、前缀区间、系数观察、逐条声明顺序和公理。不要直接比较整个模块的摘要，导入关系变化会改变摘要。

### 17.6.14 记录逐轮提交和资源消耗

[组织者入口](../../tests/p7/machine_session.py)为每个实验包保留一份独立目录。每次只接收本轮的 `submission` 和 `usage`。前者含 `candidate`、`rationale`，后者由外部运行方记录。提供本轮 Agent 用时 `seconds`、增量令牌 `tokens`、外部调用次数 `tool_calls`、峰值线程数 `threads` 和峰值字节数 `peak_bytes`。Agent 用时应排除由入口另计的本地核验时间。总量包括首轮注入失败消耗、每次代理用时及各轮重新核验完整历史和冷重放的实际用时。

整组实验须使用同一份代码。新实验先用包含入口的版本冻结。若复核旧包，保留原分发源码并从外部载入已固定的组织者脚本，单独登记组织者版本和干预。旧包演示只记开发对照。

首轮令 `head` 等于包摘要。以后使用组织者另行保存的上一轮回执摘要。不得把会话目录或回执交给参与者。参与者只接收返回值中的 `feedback`。超出预算时不提供反馈，也不采纳超时后得到的结论。运行失败和超限会保留记录。脚本核对的是已提交的资源数据与回执链，不负责外部进程隔离、计量或运行方身份认证。

```bash
python -B -m tests.p7.machine_session "$packet" "$entry" "$session" --expect "$packet_pin" --head "$head"
python -B -m unittest -v tests.test_p7_machine_session
```

### 17.6.15 复核控制流与换列实验

**版本分工。** 在 `12c6d13` 的独立干净副本中，按[分组与修订](#17612-从执行轨迹重放小型-mps-的最优性)生成第三版，另存清单摘要。使用同一版本接收第三版提交。以下开发者实验在其他副本运行，不能把实验目录交给参与者。示例为 Bash，先在各副本按[清单 232](../legacy/README.md#232-互补分支决策重放)配置环境。令 `out` 指向仓库外新的证据目录，`study` 指向第三版目录，`plan_pin` 为单独保存的清单摘要。每次重新生成后都要使用新摘要。

**控制流。** 在 `12c6d13` 中运行。每次提交有独立的请求和父请求。失败由测试注入，后一轮由开发者指定，四轮用于定位诊断能力，不受参与者三次提交的口径约束。

```bash
set -e
export LEAN_NUM_THREADS=1
python -B -m unittest -v tests.test_p7_trace_goals
python -B - "$out/repairs" <<'PY'
from pathlib import Path
import sys
from tests.test_p7_trace_goals import trace_repairs

for name, report, _ in trace_repairs(Path(sys.argv[1])):
    print(name, report["status"], report.get("control_failure"), report["request"])
PY
```

比较各轮的 `feedback.json`。详细组只收到所交程序的失败条件和位置。通过时，`controls.json` 中的 `sites` 包含未访问分支，`visits` 只记录实际执行。检查 `optimal/Generated.lean` 的 `controlCatalog`、`checkedVisits`、`controlCovered` 和 `certifiedResult`，并核对 `optimal/audit.log`。静态索引无法证明未走分支上的程序性质。

**分别检查三种保证。** 在 `82b3d57` 中运行[分离清单](../../tests/test_p7_machine_matrix.py)。对同一程序分别要求上界、下界与最优性，检查节点、依赖、控制流和缺失证书后的输出。第一条命令只比较生成结果。最后一条命令对单独的下界调用 Lean 并冷重放。原有上界与最优性重放保留在第三版组织者目录中。

```bash
python -B -m tests.test_p7_machine_matrix > "$out/matrix.json"
python -B -m unittest -v tests.test_p7_machine_matrix
python -B - "$out/lower" <<'PY'
from pathlib import Path
import sys
from tests.test_p7_machine_matrix import lower_replays

lower_replays(Path(sys.argv[1]))
PY
```

**换列与修订。** 依次在 `e1278c5`、`c89eb27`、`40a3795` 的干净副本运行下列三步。各步沿用同一组环境变量。第一步按原列编号改名，再另做一次改名并将末列移到最前。只重排线性式、分支式与变量界行引用，重新证明新输入的结论。第二步仅替换程序，额外保留一个有意制造同价冲突的输入。第三步核对第三版清单、分发内容、每个修订的父请求、实际轨迹与前后证书。两份摘要表须和逐题报告一致。

```bash
set -e
export LEAN_NUM_THREADS=1
python -B -m tests.p7.machine_transfer "$out/transfer"
python -B -m tests.p7.machine_rows "$out/rows"
python -B -m tests.p7.machine_transfer_review "$study" "$out/transfer" "$out/rows" \
  --expect "$plan_pin" > "$out/transfer-review.json"
python -B -m unittest -v tests.test_p7_machine_transfer tests.test_p7_machine_review
```

[迁移复查](../../tests/p7/machine_transfer_review.py)重建请求和预期证明源码，第三步自身不运行 Lean。若要重验证书，按[冷重放命令](#17612-从执行轨迹重放小型-mps-的最优性)对指定题目的 `initial` 使用对应的原始版本和外部固定的请求摘要。冲突样例只在执行阶段被拒绝，查看 `rows/collision/initial/execution.json` 中的 `exit`。结果与范围见[开发状态](../development-status.md#168-控制流证明与换列实验)。

### 17.6.16 核对不可行点与分组成绩

**版本和输入。** 在 `05f6eee` 的干净副本中，按[分组与修订](#17612-从执行轨迹重放小型-mps-的最优性)重新生成第四版，保管清单和每个包的独立摘要。用该版本接收本次提交。按[逐轮记账](#17614-记录逐轮提交和资源消耗)保存会话，不能把其他版本的回执并入本轮。第三版仍用 `12c6d13` 重放。以下命令假定 Bash 和[清单 232 的工具环境](../legacy/README.md#232-互补分支决策重放)，各个路径在源码副本外，输出目录须为新路径。

**定位不可行点。** [核验入口](../../tests/p7/machine_trial.py)遇到不可行返回点时，重新从 MPS 字节展开行，连接类型化执行与输出，交由[违反约束的引理](../../library/p7/SparseViolation.lean)核对正残差。读 `initial/violation/Generated.lean`、`audit.log` 和 `witness.json`。行号从零开始。`E+` 是等式左端过大，`E-` 是等式左端过小。`G` 和 `L` 分别是下限和上限行，`lo`、`hi` 是变量界。正残差给出违反量。证明只排除提交程序返回的点，不能据此排除整个模型的可行解。

若执行没有返回点或 Lean 证明未通过，不能使用日志里的候选行。仅在核验通过后，详细组会收到行号、原名、方向和违反量。固定组和简略组不接收行细节。即使反例证明通过，原最优性请求仍为 `execution_open`，上界与下界均为空。

**开发者对照。** 令 `out` 为外部证据根目录。在 `11cbfa4` 运行容量实验。在 `0122c88` 复查并运行测试。最后在 `2c9e5ee` 用同样的两道费用变体测试第三种处理顺序。两种费用的首轮和修订结果都保留。最后一步比较同一输入、同一证书和不同程序的实际轨迹与返回向量。

```bash
set -e
export LEAN_NUM_THREADS=1
python -B -m tests.p7.machine_capacity "$out/capacity"
python -B -m tests.p7.machine_capacity_review "$out/capacity" > "$out/capacity-review.json"
python -B -m unittest -v tests.test_p7_machine_violation
python -B -m tests.p7.machine_regret "$out/regret"
python -B -m tests.p7.machine_regret "$out/regret" --compare "$out/capacity" > "$out/regret-review.json"
```

**检验共享费用。** 在 `379dcef` 中运行[跨题族对照](../../tests/p7/machine_overlap.py)。核对 `summary.json`、各次 `program.orp` 与请求摘要。三个执行记录和两个处理顺序变体使用相同的程序源码。目录 `shared` 和 `reference` 使用同一输入，前者取程序实际输出，后者单独传入开发者给出的点。两者结论不能互相替代。

```bash
python -B -m tests.p7.machine_overlap "$out/overlap"
```

**汇总已提交会话。** 在 `85597a2` 的独立复查副本运行[汇总程序](../../tests/p7/machine_outcomes.py)。`study` 是第四版完整组织者目录。`sessions` 是会话根目录，子目录按 `plan.json` 中的实验包键排列。每个键对应一份完整的逐轮目录。`registry` 指向由组织者保管的 JSON 文件，字段 `plan` 是清单摘要，`heads` 将已提交实验包键映射到各会话的末轮回执摘要。清单和登记表的摘要均从独立记录取得。没有提交时使用空目录与空映射。

```bash
python -B -m tests.p7.machine_outcomes "$study" "$registry" "$sessions" "$out/review" \
  --plan "$plan_pin" --expect "$registry_pin"
python -B -m unittest -v tests.test_p7_machine_outcomes
```

读 `outcomes.json`。程序保留各轮请求和原始资源账，另做冷重放，复查耗时单独计算。逐题、逐种子分别比较是否闭合最优性和最终上界。上界较低者胜。无有效上界时不比较费用。未提交、未结束、执行失败或超限的条件不能凑成平局。程序与轨迹都不变且闭合原费用时，才将该次变化记为补证。同题中程序和轨迹发生变化且上界严格下降时，才记录决策改进。开发者对照、模拟用量和未获外部见证的会话都不足以证明 Agent 自主性、隔离或详细反馈的稳定增益。

### 17.6.17 联合核验两次执行与严格改进

**输入和版本。** 先按[第四版对照](#17616-核对不可行点与分组成绩)保留 `overlap` 与 `capacity` 两个开发者目录，令 `previous` 指向它们的父目录。以下 Bash 命令使用[清单 232 的环境](../legacy/README.md#232-互补分支决策重放)，各步共用仓库外的证据根目录 `out`。在 `12f4ca6` 运行第一步，在 `b05e313` 运行第二步，在 `73a76f4` 运行测试。

```bash
set -e
export LEAN_NUM_THREADS=1
python -B -m tests.p7.machine_marginal "$previous" "$out/pairs"
python -B -m tests.p7.machine_transition_controls "$previous" "$out/negatives"
python -B -m unittest -v tests.test_p7_machine_transition
```

**单项重放。** [联合入口](../../tests/p7/machine_transition.py)从前一份 `request.json` 和 `input.mps` 重新执行旧程序。新提交只包含 `source`、`parts` 和 `witnesses`。初始费用、两个返回向量、交换列和局部向量由执行记录给出。以下命令在 `12f4ca6` 的副本中重放。若只重放已归档的联合请求，第二条命令不需要旧版目录。在独立记录中查取 `parent_pin` 和 `joint_pin`，分别对应旧的最优性请求和新的联合请求。

```bash
python -B -m tests.p7.machine_transition "$previous/overlap/shared/initial" "$out/single" \
  --expect "$parent_pin" --submission "$out/pairs/shared/proposal.json"
python -B -m tests.p7.machine_transition "$out/pairs/shared/initial" "$out/recheck" \
  --expect "$joint_pin" --replay
```

查看 `prior.json` 和 `current.json` 的 `output`，与 `report.json` 的 `exchange` 对照。检查 `Generated.lean` 中的 `priorInput`、`Earlier.controlCovered`、`controlCovered` 和 `certifiedTransition`，核对两次执行都绑定到同一解码模型。平局只说明这次严格改进义务不成立。联合入口没有重新签发单独的可行上界，不应将其空界解读成旧解失效。

**同时间上限的定价对照。** 令 `m` 和 `c` 为[排班原文和初始证书](#17613-重放多层下界和局部分离实验)。在 `2b53105` 中运行，两个搜索串行使用相同的 90 秒上限、种子、初始乘子、局部分离轮数和单线程设置。首轮加载文件在计时前完成。不同版本的生成器摘要应分别保留。

```bash
python -B -m tests.p7.pricing_budget "$m" "$c" "$out/timed" --seconds 90 --seed 17
```

[定价计时入口](../../tests/p7/pricing_budget.py)在每轮分离后写出完整候选，保存后检查时间。事件超时后停止，不采纳未完成的轮次和超时文件。一次工具调用可能越过截止点，实际退出时间另记。核对 `registration.json`、`history.jsonl` 中的 `late` 和 `result.json` 中的 `checkpoints`。浮点排序只用于选择待验候选。数学结论另按[定价重放](#17613-重放多层下界和局部分离实验)检查，计时不含 Lean。

**核验实际选中的证书。** 令 `x` 为费用 115 的原可行点。分别从两份 `result.json` 的 `best` 读取候选文件名，核对候选摘要和搜索登记表。下列命令使用独立目录，不能用同分候选的回执替代。工具另需 HiGHS 和 Lean。预算检查在 `d687aeb` 运行，搜索和证明在 `2b53105` 运行。

```bash
python -B -m unittest -v tests.test_p7_pricing_budget tests.test_p7_local_pricing
for arm in walk fixed
do
  folder="$out/timed/$arm"
  file=$(python -B - "$folder" <<'PY'
import hashlib, json, sys
from pathlib import Path

folder = Path(sys.argv[1])
candidate = json.loads((folder/"result.json").read_bytes())["best"]
file = folder/candidate["file"]
assert hashlib.sha256(file.read_bytes()).hexdigest() == candidate["digest"]
print(file)
PY
  )
  python -B -m tests.p7.pricing_replay "$m" "$x" "$file" "$out/proof-$arm" --jobs 4
done
```

输出的 `report.json` 包含标准化区间、模块摘要、声明和公理清单。`link.log` 的 `projection_checked` 由运行时对应检查给出。范围与测量见[开发状态](../development-status.md#170-两次执行的联合证明与同预算定价)。

### 17.6.18 重放公开隔离试验

**材料。** 组织者存档 `public-pilot.zip` 的 SHA-256 为 `063932387f4c4105ec9be8ff88244020eb5817502a05cca495ea6248a53e4aa1`。存档包含答案和失败记录，不能整包分发给参与者。第四版底稿来自 `05f6eee`。分发入口为 `c8f3c7d`，复核用 `09e4aee` 和[清单 232 的环境](../legacy/README.md#232-互补分支决策重放)。未随源码提交本地证据包。

令 `archive` 指向包文件，`out` 为新建的仓库外目录。以下 Bash 命令从仓库根目录执行。先核对独立摘要，再解包。复核用的快照摘要和分发摘要不能互换。

```bash
set -e
export LEAN_NUM_THREADS=1
echo "063932387f4c4105ec9be8ff88244020eb5817502a05cca495ea6248a53e4aa1  $archive" | sha256sum -c -
mkdir "$out"
base="$out/record"
python -B -m zipfile -e "$archive" "$base"
snap=705b07fa5e4efd3991155233c9f8b5fb501bbd52408579987dbd76a0207eefd1
python -B -m tests.p7.machine_public_review "$base/public" "$base/snapshot.json" \
  --expect "$snap" --study "$base/frozen-v4" --out "$out/review"
python -B -m tests.p7.machine_public_goals "$base/public" "$base/snapshot.json" \
  "$out/graphs.json" --expect "$snap"
python -B -m tests.p7.machine_public_transfer "$base/public/assignment2/17/C/0/response.json" \
  "$out/transfer" --expect 3410667537b47228a2454ebc0d4f5f825eb6f0501198ca26304538567092cf59
python -B -m unittest tests.test_p7_machine_public tests.test_p7_machine_outcomes
```

**核对结果。** [复核入口](../../tests/p7/machine_public_review.py)按文件摘要、分发提示、参与者标识、父回执、回复和历史请求逐项检查。在新目录重新调用 Lean。查看 `review/outcomes.json` 的 `states`、`results` 和 `groups`。仅有逐题配对才能比较，未提交项不得计负。[义务检查](../../tests/p7/machine_public_goals.py)输出与撤证结果见 `graphs.json`。[扫描实验](../../tests/p7/machine_public_transfer.py)的 `ablation.json` 保留三条违反行和两次只获上界的结果。实际计时随机器变化，比较时另核对请求身份、轨迹、状态与界。

**联合重放。** 选择题使用详细反馈组的真实修订。扫描实验使用开发者准备的改价模型、截短程序和证书。按[联合入口](#17617-联合核验两次执行与严格改进)重放同一模型上的两次执行。

```bash
python -B -m tests.p7.machine_transition "$base/joint/selection/initial" "$out/selection" \
  --expect 3df13067d346408876465812f070cff12300486f563d9b4058a0c8fd3a84bdc0 --replay
python -B -m tests.p7.machine_transition "$base/joint/scan/initial" "$out/scan" \
  --expect b37b9948f10e15543190828ed7c3e34854784ebae5a79e172889b32147c6743c --replay
```

**隔离范围。** [分发入口](../../tests/p7/machine_public.py)对应的 `public/delivery.json` 摘要为 `2935f71b4a36302853272ef03a3c6efe2d3cd8c913b40e0a18f74a8d14369c59`。每组只接收自己的 `prompt.txt` 和本组允许的反馈。转录时间和参与者标签由组织者登记，摘要只能固定已记录的内容。没有独立计量的运行不得补写正式资源回执。后续有可审计资源记录时，沿用[会话入口](#17616-核对不可行点与分组成绩)另建登记表。公开试验范围和结果见[开发状态](../development-status.md#171-第四版公开题的隔离试验与扫描反例)。

### 17.6.19 核验修复和跨模型回退

使用提交 `70a0e77` 和[清单 232 环境](../legacy/README.md#232-互补分支决策重放)。令 `archive` 指向组织者存档 `repair-evidence.zip`，`out` 为尚不存在的证据目录。先核对独立摘要。参与者不能接收整包。下列命令用 Bash 在仓库根目录执行。

```bash
set -e
export LEAN_NUM_THREADS=1
echo "b0a3b1db33de42353bf3fe69e4478d216281b73ea75f12cbca39d8b722139ed8  $archive" | sha256sum -c -
mkdir "$out"
base="$out/record"
python -B -m zipfile -e "$archive" "$base"
joint="$base/feedback/joint/initial"
pin=65c0a0959c2c579fcb709fa87b29894df3b99a1a1748d7a2aa81af52f6b286f5
python -B -m tests.p7.machine_repair "$joint" "$out/replayed" --expect "$pin" --replay
python -B -m tests.p7.machine_repair_suite "$joint" "$out/suite" \
  "$base"/suite/{1,2,3,4,5,6}/input.mps --expect "$pin"
python -B -m tests.p7.machine_repair_controls "$base/collision" "$out/calibration"
python -B -m unittest tests.test_p7_machine_repair tests.test_p7_machine_repair_suite
```

**给新修订签发结论。** [联合修复入口](../../tests/p7/machine_repair.py)接收旧版最优性请求所在目录、独立保存的旧请求摘要和新提交。新提交只含 `source`、`parts`、`witnesses`。以下示例使用归档的 Agent 提交。仅核验可行性时显式选 `--guarantee upper`，提供空的 `parts` 和 `witnesses`。若前后点均可行，按[严格改进](#17617-联合核验两次执行与严格改进)另验。

```bash
python -B -m tests.p7.machine_repair "$base/feedback/initial" "$out/new" \
  --expect 327cf32fe6fd2b3d2888bc378f363531735c90f285709c59e6b7b09cca31feb7 \
  --submission "$base/feedback/submission.json" --guarantee optimal
```

检查 `report.json` 中的 `status`、`violation`、`lower` 和 `upper`。仅进程正常退出不足以确认结论。检查 `Generated.lean` 中的 `priorFailure`、`fixedRow` 与 `certifiedRepair`。在[多题检查](../../tests/p7/machine_repair_suite.py)的 `result.json` 中逐一核对 `screening` 和 `certified`。回退通过反向调用修复证明来核验，费用属于原可行点。未观察到可行性变化的记录只有运行时筛查。

**大模型单行检查。** 令 `m` 为原始整数 MPS，`x` 为对应的整值候选，`label` 为 `color512`、`color1024` 或 `nurse`。原始大文件留在本地，模型和候选摘要分别在存档的 `request.json` 中，定位见 `inputs.json`。解文件首行为目标信息，允许前导空白。目标值不参与本检查，未列出的变量取零。

```bash
row=1
if [ "$label" = color1024 ]; then row=2; fi
request="$base/retry/$label/initial/request.json"
expected=$(sha256sum "$request" | cut -d' ' -f1)
python -B -m tests.p7.sparse_repair "$m" "$base/empty.sol" "$x" "$out/$label" \
  --row "$row" --expect "$expected"
```

行号从零开始。等式先正向再反向，变量界追加在结构行后。第零列是常数项。原文到行及变量名的对应由运行时提供，Lean 核验投影行上的残差和必有一项贡献下降。具体显示项来自求值输出。单行核验不能代替整个原始问题的证明。详见[修复证据与回退](../development-status.md#172-从失败点到修复的联合证明与跨题回退)。

### 17.6.20 对齐局部问题并重放向量赋值

**局部最优。** 在仓库根目录使用 Python 3.11、SciPy 和 Lean 4.19。当前检出按[清单 234](../legacy/README.md#234-研发方案与文档入口)检查基线。复核原实验时使用提交 `f7bc07d` 和[清单 233](../legacy/README.md#233-整向量赋值)。下例需要组织者提供的 `cross251.zip` 解压目录 `base` 和未使用的输出目录 `out`。该存档不随仓库分发，SHA-256 为 `763ee2219d5912f0955443ee1ef60f6cfed573b3554710f85ecd801419d9f36c`。没有存档时可运行下方单元测试，或直接用自己的二元 MPS 和整数解文件。解文件首行格式为 `=obj= 数值`，只读取变量赋值，重新计算目标。

```bash
python -B -m tests.p7.binary_slice "$base/trial/original.mps" "$base/empty.sol" "$out/original" --free 0 1 2 3
same=$(python -c 'import json,sys; print(json.load(open(sys.argv[1]))["slice_id"])' "$out/original/cold/report.json")
python -B -m tests.p7.binary_slice "$base/trial/permuted.mps" "$base/empty.sol" "$out/aligned" --free 3 4 5 6 --expect-slice "$same"
```

列号从零开始，按参数顺序映射到局部坐标，最多八列。运行时固定其他列，对线性项相同的约束保留最紧常数。摘要比较维度、排序后的行和目标，忽略原列名与约束顺序。第二条核验若仍取 0 至 3 列，应在调用求解器前拒绝。该检查只判断给定坐标下的投影是否相同，不推断变量映射，也不证明两个原始模型等价。初验由求解器提议候选，冷重放直接取请求中的候选重建证明。检查 `local_minimum` 和 `global_bound` 时须区分局部最优和原题保证。

**程序与反例。** 新协议绑定栈机和解码器源码。整向量同步更新先读旧状态，等长替换按分量计写。同一槽的整体与局部同时写入应被拒绝。检查报告中的 `diagnostic.source`、`statement` 和 `rule`，修订时另存程序。以下命令验证开发者版本和大模型原文前缀。将 `model` 设为排班原始 MPS 路径。

```bash
python -B -m unittest tests.test_p7_stack_copy
python -B -c 'from tests.p7.machine_trial import build; build()'
prior="$base/upgraded/single/original/initial"
pin=$(sha256sum "$prior/request.json" | cut -d' ' -f1)
python -B -m tests.p7.machine_trial "$prior" "$out/copy" --replay "$pin"
LEAN_NUM_THREADS=1 python -B -m tests.p7.span_prefix "$model" --columns 1024 --width 16 --jobs 2 --fuse --chars --bundle 4 --out "$out/prefix"
```

**历史公开对照。** 先独立核对存档和请求摘要。在提交 `a390d84` 的干净副本中执行下列命令，沿用解压目录。旧协议与当前版本不兼容。组织者转录的两条原始提交均无可比较成绩。另见[试验归因](../development-status.md#173-整向量重放与局部问题对齐)。

```bash
python -B -m tests.p7.machine_panel_review "$base" "$out/review" \
  --plan 5b7afa423c8d0741d48f59a4ced9064bb4c16bebd774be41ae0d47dbd980ff30 \
  --single 2396a2811bc4661013685db6e22cb3fad688bcbf00ff4a1d2cd24693d9f3c39f \
  --paired db0acb75247aa1efa097b90f348ddf65a4bb9a10fd22ec96a906f6a13de88cfe
```
