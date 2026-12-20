# ORProof 有限整数盒搜索

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P2-03 的完整搜索、主动限额出口、搜索中断，以及 P4-01 的首批区域规则。语言基础见[程序指南](programs.md)。

## 1. 同一程序的两个入口

[Boxes 程序](../../../examples/program/boxes.orp)在源码中指定节点顺序、分裂维度、剪枝条件与停止位置。它对最小化和最大化使用相同的控制流。一个区域是若干个闭整数区间的直积。前沿是所有尚未处理完的区域组成的集合。

### 1.1 完整与限额对照

在项目根目录运行下列命令。`--limit 1` 限制旧的逐点穷举路径，区域证书另有独立核验预算。

```powershell
$src = @("examples/program/boxes.orp", "--dialect", "orproof.program.text.v1")
$pack = @("examples/program/pack_analysis.json")
$items = @("--data", "examples/items.json", "--limit", "1")
python -B -m frontends.program examples/knapsack.json examples/contracts/decision.json @pack @src @items
python -B -m frontends.program examples/knapsack.json examples/contracts/bounded_search.json @pack @src @items
```

Table 1-1-1. 同一程序在不同问题和契约下的结果。

| 任务 | 基本块执行数 | 区域转移数 | 单点核价数 | 待处理区域 | 已核验结论 |
| --- | ---: | ---: | ---: | ---: | --- |
| 五件物品背包，完整 | 360 | 49 | 2 | 0 | 最优值 15 |
| 五件物品背包，100 步 | 95 | 12 | 2 | 3 | 可行值 15，最优值位于 $[15,27]$ |
| 五作业调度，完整 | 299 | 39 | 4 | 0 | 最优值 6 |

限额入口预留返回所需的步数。虽然此时的可行值与完整搜索的结果一致，单独检查限额证书时仍有可改善的区域。只有前沿排空或全局界与已核价的可行值重合时，才可从这份证据得出最优性。

### 1.2 不运行搜索器重放证书

第一条命令只需要模型、输入、契约和[五作业证书](../../../examples/program/five_jobs.exit.json)。第二条命令重新执行程序，仅输出可供出口检查器读取的 JSON。

```powershell
python -B -m frontends.contract examples/two_machines.json examples/contracts/decision.json --data legacy/models/five_jobs.json --exit examples/program/five_jobs.exit.json --limit 1
python -B -m frontends.program examples/two_machines.json examples/contracts/decision.json examples/analysis/offline.json examples/program/boxes.orp --dialect orproof.program.text.v1 --data legacy/models/five_jobs.json --exit-only
python -B -m unittest tests.test_box_search
```

独立出口检查的范围是实例数学事实。它不会从证书推断程序遵守了步数、读取权限或选择策略。检查这些行为需重放完整执行记录。程序族正确性和形式语义对应仍待证明。

## 2. 每一步维护什么

### 2.1 区域操作

Table 2-1-1. 文本操作、结构化表示及必须通过的检查。

| 文本 | JSON 语句 | 检查 |
| --- | --- | --- |
| `frontier q` | `["frontier","q"]` | 主算法第一条语句，读取完整快照并建立根盒 |
| `focus q at q - 1` | `["focus","q",["-","q",1]]` | 按插入次序选中仍存在的区域，保留它直到替换成功 |
| `split q on q_first` | `["split","q","q_first",null]` | 所选维度未固定，子区域覆盖所有取值 |
| `split q on q_last values(1, 0)` | `["split","q","q_last",[1,0]]` | 指定完整分支顺序，取值不得遗漏或重复 |
| `exclude q` | `["exclude","q"]` | 至少一个原约束在全区域必定不成立 |
| `visit q` | `["visit","q"]` | 单点由原模型重算约束和费用，只有可行改善才能更新历史最好解 |
| `prune q` | `["prune","q"]` | 需要本区域有效界和已核价的可行解，不能用排序分数代替 |
| `finish q` | `["finish","q"]` | 前沿为空或界已闭合。若没有可行见证，必须完整排空 |
| `suspend q` | `["suspend","q"]` | 仅限额契约，保留非空前沿、可选的在手解和原方向界 |

`q` 是待处理区域数。`q_rank` 是剩余度量。`q_bounded` 表示限额契约，`q_left` 是当前块扣费后的剩余步数，`q_found` 和 `q_closed` 分别表示已有可行点和允许结束。选中后可读取 `q_empty`、`q_prunable`、未固定维数 `q_free`。若有未固定维度，可读取 `q_first`、`q_last`。这些槽位均只读。

### 2.2 覆盖、界和终止

每个未固定维度的区间含 $w$ 个整数，给它权重 $w+1$。区域权重是这些因子的乘积，单点权重为 1。前沿度量是各区域权重之和。分裂用 $w$ 个子区域替代原区域，相应因子从 $w+1$ 降为 $w$。单点、排空或剪枝都删除正权重。每次合法替换严格降低自然数度量。程序仍需单独检查循环回边和控制流。

[区间求值器](../../../core/search/intervals.py)使用精确整数和有理数重算每个区域的目标包络和约束真假范围。最小化取目标下端，最大化取上端。合成根界时同时纳入所有待处理区域和历史最好值。已排空区域不含可行点，已剪枝区域无法严格改善当时的可行值，后续最好值也不会变差。相等时剪枝仅适用于求任一最优解。

[核验器](../../../core/search/boxes.py)从宿主实例重建根盒并逐行检查每个区域的来源和替换。子区域不能替代父区域的界。跨实例使用、篡改分支、伪造单点、删掉前沿或改写出口均会失败。

## 3. 限制和失败路径

- 当前支持有限整数决策、标量目标和可区间求值的表达式。归约范围须能确定，除数须在整个盒中为正。区间宽导致无法判定时保留待处理区域，无法安全求值时报告诊断。
- 生成与核验各自最多建立 100000 个区域，内部工作预算为 3000000 个计量单位，度量因子的位数总和上限为 8192。宿主执行还受 `--fuel` 限制。
- 宿主中断时，初始化成功的前沿保存在 `interrupted_search`。正在处理的父区域仍在其中。该记录可用于诊断，程序没有因此交付限额结果。
- `Boxes` 的程序出口依赖 Python 区间规则和原模型求值，目标为求任一最优解。独立的[区域证书入口](../p4/region-proofs.md)支持单轴重叠覆盖求界，以及不重叠覆盖下的全部最优解核验。Python 区间实现与 Lean 规则的对应仍待证明。
