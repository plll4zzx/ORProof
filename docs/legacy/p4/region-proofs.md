# ORProof 区域证书与搜索结果核验

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P4-01 的有限整数盒证书、旧搜索树迁移、实例证据组合及并列最优解核验。

## 1. 不运行搜索器也能闭合实例

[五作业输入](../../../legacy/models/five_jobs.json)的总工时为 12。将[旧限额树](../../../legacy/results/schedule-fast.json)转成独立的区域证书，可得下界 3 和费用为 7 的可行指派。两台机器中较大的负载至少为平均负载，所以下界可收紧到 6。再核验[另一份指派](../../../legacy/models/schedule.point.json)，两台机器的负载均为 6，最优性成立。

在项目根目录运行下列命令。前三次核验分别得到 $[3,7]$、$[6,7]$、$[6,6]$。最后用[决策契约](../../../examples/contracts/decision.json)重放闭合证书，`--limit 1` 限制后备穷举，整个过程无需枚举所有指派。

```powershell
$model = "examples/two_machines.json"
$data = "legacy/models/five_jobs.json"
$base = @($model, "--data", $data, "--tree", "legacy/results/schedule-fast.json")
$point = "legacy/models/schedule.point.json"
$first = python -B -m frontends.regions @base | ConvertFrom-Json
$middle = python -B -m frontends.regions @base --average m | ConvertFrom-Json
$last = python -B -m frontends.regions @base --average m --legacy-point $point --close | ConvertFrom-Json
$first.bounds, $middle.bounds, $last.bounds | Format-Table
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m frontends.regions @base --average m --legacy-point $point --emit exit
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    python -B -m frontends.contract $model examples/contracts/decision.json --data $data --exit $file --limit 1
} finally {
    Remove-Item -LiteralPath $file
}
```

契约出口的 `conclusion` 为 `optimal`，`coverage` 为 `region_proof`。该实例的最优解不能证明提交指派的启发式在其他输入上有相同保证。`execution` 和 `program_correctness` 仍为 `open`。

## 2. 作用域与推理规则

### 2.1 证书结构

[核验器](../../../core/search/proofs.py)接受 `orproof.region-proof.v1`。宿主给出问题、数据和求解目标。证书的 `scope` 必须匹配问题、实例、语义、目标方向、归一化方式及求解目标。`steps` 是按依赖排序的规则应用，每一项只能引用先前的索引。`root` 指定全域证据的索引，`close` 为真时要求完成宿主指定的目标。

区域 `box` 由闭整数区间构成，按决策声明的规范顺序展开，向量内部按下标升序排列。区域事实包含该区域内原模型的可行点。数值保留原目标方向，最小化使用下界，最大化使用上界。归一化到最小化时，最大化目标取负。

Table 2-1-1. 规则前提及结论

| 规则 | 输入和核验内容 | 结论 |
| --- | --- | --- |
| `point` | 在原模型核验决策、约束、目标和单点区间 | 可行见证，必要时更新历史最好值 |
| `interval` | 在指定区域重算目标和每个约束的包络 | 区域界，或证明区域为空 |
| `empty` | 至少一个约束在整区不可能成立 | 区域为空 |
| `restrict` | 新区域是来源区域的子集 | 继承祖先界或排空事实 |
| `relax` | 重建节点对应的[线性松弛](lp-relaxation.md)，核验对偶乘子、目标方向和偏移 | 只对该区域有效的原方向界 |
| `average` | 对两个等长求和项按指定决策向量的各坐标分别切片 | 最大值的下界，或最小值的上界 |
| `tighten` | 两个证据必须作用于同一区域 | 保留较强的界或排空事实 |
| `cover` | 子区域仅沿指定轴切分，完整覆盖父区且不越界 | 最小化取非空子区下界的最小值，最大化对偶。全部排空则父区为空 |
| `prune` | 引用区域界和已核价的可行点 | 排除改善可能，枚举目标另需严格不等式 |

`average` 在每个下标 $i$ 上，逐值固定指定向量的第 $i$ 项，其他坐标保留区间。分别包住两项之和再对所有下标相加。对整数目标 $\min \max(A,B)$，若得到 $A+B\ge L$，即可使用 $\lceil L/2\rceil$。对 $\max \min(A,B)$ 反向使用上界并向下取整。有理目标保留精确分数。该推理允许不同求和项依赖同一决策坐标。

### 2.2 一个最优解与全部最优解

以最小化为例，当前最好可行值为 $U$，区域下界为 $L$。

- `--goal one` 允许在 $L\ge U$ 时剪枝。子区求界可以重叠。
- `--goal all` 要求 $L>U$ 才能剪枝，覆盖必须不重叠。单点必须核价或排空，除非已有严格剪枝证据。核验器按决策向量去重。
- 若根界等于可行值，但仍有未处理的并列解候选，`conclusion` 可以为 `optimal`，此时枚举任务的 `complete` 为假，`optima` 为空值。强制 `--close` 会失败。

[并列最优示例](../../../examples/search/ties.json)的目标为 $\min\max(0,x-1)$，其中 $x\in\{0,1,2\}$。[证书](../../../examples/search/ties.proof.json)逐点核验 0 和 1，严格剪掉 2。

```powershell
$r = python -B -m frontends.regions examples/search/ties.json --proof examples/search/ties.proof.json --goal all --close | ConvertFrom-Json
$r.complete
$r.optima
```

## 3. 八份旧证书的对照

[迁移入口](../../../frontends/regions.py)把旧树的每个分支转成当前模型下的子区，按原始下标还原单点，重算所有剪枝和排空依据。原始旧树没有实例身份，首次导入时由调用者指定模型与数据。`--emit proof` 输出绑定作用域的新证书，随后可用 `--proof` 重放。旧证书按求任一最优解解释。

Table 3-1-1. 旧搜索树在当前模型上的重放结果

| 当前模型 | 限额树 | 完整树 | 逐点对照数 |
| --- | --- | --- | --- |
| [双机](../../../examples/two_machines.json) | [$[3,7]$](../../../legacy/results/schedule-fast.json) | [最优值 6](../../../legacy/results/schedule-exact.json) | 32 |
| [背包](../../../examples/knapsack.json) | [$[12,27]$](../../../legacy/results/knapsack-fast.json) | [最优值 15](../../../legacy/results/knapsack-exact.json) | 32 |
| [旅行商](../../../examples/search/tour.json) | [$[7,35]$](../../../legacy/results/tsp-fast.json) | [最优值 34](../../../legacy/results/tsp-exact.json) | 3125 |
| [无整数解](../../../examples/search/impossible.json) | [不可行](../../../legacy/results/impossible-fast.json) | [不可行](../../../legacy/results/impossible-exact.json) | 6 |

旅行商示例固定五座城市，[距离矩阵](../../../examples/search/distances.json)按行展开，目标包含回到起点的边。逐点对照只在[测试](../../../tests/test_regions.py)中调用旧模型，检查原约束、目标值和方向。实例重放不调用旧版求解器或旧版证书核验器。

```powershell
python -B -m unittest tests.test_regions tests.test_box_search
```

## 4. 可信依赖与限制

[Lean 通用规则](../../../formal/ORProof/Regions.lean)证明整数目标下的覆盖、排空、界传递、剪枝、最优性和并列解完整性等命题。实例重放依赖 Python 输入解析、[区间规则](../../../core/search/intervals.py)和原模型求值，标记为 `python_exact`。当前没有把每份 JSON 证书翻译成对应的 Lean 实例定理。

区域证书最多含 100000 个步骤，复用有限整数盒的工作预算。允许沿单轴分割，多轴划分可通过多层覆盖表达。未闭合的证明可以报告界。需要中断恢复或限额程序出口时，使用[有限整数盒搜索](../p2/box-search.md)记录完整前沿。
