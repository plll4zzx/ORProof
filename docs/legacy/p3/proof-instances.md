# ORProof 定理实例与依赖失效

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P3-04 的定理实例化、撤销、独立证明与增量重验。对应[详细设计第 5 节和第 9.3 节](../../detailed-design.md)。示例使用合成排程数据、仓库容量和有限数学结构。

## 1. 撤销一条引理会影响哪些结论

设一组请求的总需求为 $d$，能服务这些请求的全部常规资源容量之和为 $c$，额外资源使用量为 $e$。在全部请求按规定交付且常规容量约束成立的前提下，有 $e\ge\max(0,d-c)$。该条件下界不保证存在可行分配。

[初始计划](../../../examples/proofs/base.json)为三个目标提供四条证明路径。[第二次修订](../../../examples/proofs/withdraw.json)撤销 `reserve_floor@1`。两次修订使用相同数据。

Table 1-1-1. 同一条引理撤销前后的决定。

| 目标 | 初次核验 | 撤销后的结果 | 原因 |
| --- | --- | --- | --- |
| 生产排程中的 H 订单 | 至少使用 1 件额外产能 | 目标开放 | 唯一登记的证明依赖该引理 |
| 西区仓库 | 至少使用 3 件额外资源 | 结论保留 | 切换到从各条约束直接求和的独立证明 |
| 直线上的三段路径 | 两端距离不超过三段距离之和 | 结论保留 | 只依赖距离表和三角不等式 |

两条容量证明共用同一组变量和约束。第一条将逐项条件归并后调用 `reserveFloor`，第二条由 Lean 的 `omega` 直接检查每条需求等式和容量上界。第二条的模块没有引入已撤销的引理。两条路线均需完整的可服务资源邻域。若缺少邻域证据，两条路线都不能通过。

### 1.1 实际运行

在项目根目录运行以下 PowerShell 命令。Lean 使用[固定工具链](../../../formal/lean-toolchain)。每个 `--input` 后依次给出输入名称和文件。多个 `--plan` 按出现顺序执行。

```powershell
$inputs = @("--input", "orders", "examples/production/task.json", "--input", "depots", "examples/warehouse.json", "--input", "line", "examples/structures/line.json")
$plans = @("--plan", "examples/proofs/base.json", "--plan", "examples/proofs/withdraw.json")
$result = python -B -m frontends.proofs @inputs @plans | ConvertFrom-Json
$result.revisions[0].work
$result.revisions[1].work
$result.revisions[1].goals
$result.revisions[1].impact.before
$result.revisions[1].impact.after
```

第一次核验四条路径。第二次复用两份有效证据，阻断两条依赖撤销引理的路径。由于生产目标仍然开放，最后一版状态为 `incomplete`，命令返回退出码 1。报告中仍有仓储与距离目标的完整证明。只运行初始计划时，状态为 `proved`，退出码为 0。

### 1.2 阅读证据图

[依赖图](../../../core/derivation.py)按构造顺序登记节点。`parents` 只能指向已存在的节点。`impact.before` 和 `impact.after` 以反向邻接表记录变化前后的全部影响路径。可从 `entry/reserve_floor@1` 出发，沿着 `apply/warehouse/reserve_floor@1` 找到原先依赖它的仓储目标。新修订中该目标的有效依据改为 `apply/warehouse/direct_sum`。

Table 1-2-1. 报告中的定位字段。

| 字段 | 含义 |
| --- | --- |
| `nodes` | 逐项给出声明、前提、定理应用和目标结论的身份与直接依赖 |
| `statement.binding` | 对定理实例记录条目版本、变量替换、缺失前提及阻塞原因 |
| `statement.expected_type` | 核验的完整 Lean 根定理类型，包含量词和具体约束 |
| `proof` | 已核验的目标源码、公理依赖与复用键 |
| `goals` | 目标状态、所有备选路径和当前选中的有效路径 |
| `changes` | 新增、删除、保持和发生变化的节点，以及变化的直接依赖 |
| `work` | 实际送检、复用、前提阻塞和预算延后的路径 |

目标数值相同不足以复用证明。输入身份、前提、实例绑定、声明修订、待证命题、源码、翻译器、工具链和公理策略都参与依赖检查。保留相同稳定名称可以定位同一目标的新旧版本。

## 2. 用自己的数学结构实例化定理

[本地规则计划](../../../examples/proofs/local.json)将结构和定理分别绑定到显式输入，使用[数学结构接口](../p1/contracts-and-structures.md)的有限载体、自然数值操作与算术性质。当前支持同一结构、同一结论下的多条路线。所有规则均从结构化数据生成 Lean，输入文件不能指定需要执行的 Python 函数或 Lean 命令。

```powershell
$rules = @("--input", "metric", "examples/structures/distance.json", "--input", "shorten", "examples/structures/shortcut.json", "--plan", "examples/proofs/local.json")
$good = python -B -m frontends.proofs @rules --input line examples/structures/line.json | ConvertFrom-Json
$bad = python -B -m frontends.proofs @rules --input line examples/structures/violating.json | ConvertFrom-Json
$good.revisions[0].goals
$bad.revisions[0].nodes.'fact/example/triangle'
$bad.revisions[0].goals
```

第一份距离表通过三角不等式检查。第二份在顶点 $0,1,2$ 处给出 $3>1+1$。前提被反驳，依赖它的证明路径被阻断，目标仍为 `open`。要检查缺失证据的行为，可在计划中将 `withhold` 设为 `["triangle"]`。容量计划可以移除 `delivery`、`regular_capacity` 或 `complete_neighborhood`。该字段只能移除前提。

## 3. 复用、冷启动与独立重放

[核验会话](../../../formal/instances.py)只保存当前进程最近一版仍然有效的 Lean 证据。未证明、超时、撤销和缺少前提的路径不进入下一版的缓存。`--cold` 关闭跨修订复用。`--checks` 限制每次修订新提交的 Lean 证明模块数，默认 64，预算不足的路径为 `unknown`。已核验的独立证明仍可使用。

```powershell
$archive = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m frontends.proofs @inputs --plan examples/proofs/base.json
    [System.IO.File]::WriteAllLines($archive, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    $again = python -B -m frontends.proofs @inputs --plan examples/proofs/base.json --replay $archive | ConvertFrom-Json
    $again.replay
} finally {
    Remove-Item -LiteralPath $archive
}
```

[命令行入口](../../../frontends/proofs.py)始终从当前输入和计划重新构造目标。旧文件仅用于比较，不能向会话提供成功状态或可执行源码。预期 `replay.status` 为 `matched`。重放比较也包括工作记录，切换冷启动模式可以改变工作记录。比较增量和冷启动的数学结论时应核对 `goals` 与 `nodes`。

目前已接入[容量下界与结构规则](../../../library/instances.py)。Python 负责从数据恢复邻域、生成 Lean 声明和绑定输入，这些转换仍受信任。缓存未扩展到任意算法程序，也不跨进程保存。

```powershell
python -B -m unittest tests.test_instances tests.test_knowledge
```
