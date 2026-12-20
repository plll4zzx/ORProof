# B05 容量选址的可行解与下界

> **阶段归档**　保留公开基准阶段的判断和适用范围。当前优先级见[现行开发计划](../../implementation-plan.md)，原始版本与阅读说明见[归档索引](README.md)。

> 写作日期：2026-12-20
>
> 范围：OR-Library 的 `cap41` 复现、九题分支规则对照、固定费用松弛、二分覆盖和证书重放。

## 1. 本次要验证什么

固定开仓费会使纯运输流的最优解失去原问题的最优性保证。本次检验能否复用[最小费用流](../../../library/flow.py)的证书，获得可核对的原模型下界，并据此选择下一次分支。初次预算内找到费用为 1,040,444.375 的方案。追加实验提高了下界，证实同一费用已最优。

从 OR-Library 数值容量组取首个 `cap41` 作为接入样例 [R1]。选择理由是它同时包含固定费用和必须拆单的需求。首轮仅选取这一例，没有使用参考最优值。九题对照见第 7 节。原数据 [R2] 的再分发许可尚未确认，仓库只保存[来源、预算和原始字节摘要](../../../examples/p7/facility/cap41.json)。该题属于公开开发样例，不能计入独立未见验收。

## 2. 数据和原模型

文件按客户顺序给出需求及各仓库承担该客户**全部需求**的费用 [R1]。对仓库 $i$ 和客户 $j$，记容量为 $C_i$，固定费用为 $f_i$，需求为 $d_j$，整单费用为 $a_{ji}$。每单位费用为 $a_{ji}/d_j$。本例有 16 个仓库、50 个客户，总需求 58,268，单个客户最大需求 12,912，每仓容量 5,000。

[ORProof 模型](../../../examples/p7/facility/model.json)用 $y_i$ 表示是否开仓，用 $x_{ji}$ 表示从仓库到客户的非负整数发货量。允许拆单，按 `j*m+i` 展开，其中 `m` 为仓库数。

$$
\begin{aligned}
\min \quad & \sum_i f_i y_i + \sum_{j,i} (a_{ji}/d_j)x_{ji} \\
\text{满足}\quad & \sum_i x_{ji}=d_j,\qquad \sum_j x_{ji}\le C_i y_i,\\
& y_i\in\{0,1\},\qquad x_{ji}\in\mathbb{N}.
\end{aligned}
$$

解析器只处理正整数容量、正整数需求和非负有理费用。每项需求至多为 $2^{31}-1$。仓库数至多 128，客户数至多 2,048，二者乘积至多 65,536。拒绝需要另行指定容量的文本占位符。结论限于以上可拆分整数模型。

## 3. 怎样由证明缺口决定分支

1. **构造下界。** 已开仓的费用作为常数保留，已关仓的供给弧容量置零。尚未决定的仓库按每单位 $f_i/C_i$ 收费。令 $t_i=\sum_j x_{ji}$。原模型的任意可行方案满足 $f_i t_i/C_i\le f_i y_i$，因此该流问题的最小费用加上常数给出区域下界 $L$。
2. **恢复决策。** 对未固定的仓库仅在 $t_i>0$ 时开仓，已固定的决策保持不变。用原模型重新检查可行性和费用 $U$。若 $F$ 是未固定且发货的仓库集合，则费用差可逐仓复算。

$$
U-L=\sum_{i\in F} f_i(1-t_i/C_i).
$$

3. **缩小缺口。** 先取下界最低的区域，再选上式中贡献最大的仓库。对关闭和开启分别生成子区域。两者穷尽所有可能，必须同时提供证据才能替代父区域。所有可行叶子的最小下界和历次最佳可行费用相等时停止。
4. **证书重放。** [检查器](../../../tests/p7/facility.py)从原始数据重建网络，用有理费用分母的最小公倍数转为整系数。验证每个节点的流量、残量网络势或不可行割，重算区域覆盖、费用、分支选择和最终判定。重放不调用流求解器，建模和恢复逻辑由生成与重放共用。

## 4. 两次实验的结果

Table 4-1-1. 同一输入的预算与原问题界。

| 实验 | 分支上限 | 实际分支 | 已核验节点 | 下界 | 可行费用 | 结论 |
| --- | --- | --- | --- | --- | --- | --- |
| 主试验 | 15 | 15 | 31 | 1,035,302.45 | 1,040,444.375 | 达到两倍门槛 |
| 追加实验 | 255 | 30 | 61 | 1,040,444.375 | 1,040,444.375 | 此实例最优 |

两次均打开 13 个仓库。主试验仍有 5,141.925 的差距。看到该结果后只调高分支上限，追加实验的结论单列。两份报告均经 Python 精确算术重放。第 5 节核验局部开仓费用，第 9 节给出 Lean 对原整数模型的实例证明。输入翻译和整个算法族的保证仍开放。

## 5. Lean 核验了哪些命题

[费用引理](../../../library/p7/Opening.lean)对任意有限仓库列表成立。把每个节点的金额乘以同一个正整数，令未决仓库的缩放费率乘以容量恰好等于缩放固定费。已开仓即使没有发货也收取全额，已关仓必须没有发货。

- `Opening.lower` 证明在给定负载下，任一满足分支与容量条件的开仓决策的费用都不低于松弛费用。
- `Opening.transfer` 允许把松弛下界转移到同运输费用的原决策。对任意可行流的下界前提须另行提供。
- `Opening.exact_recovery` 证明恢复的开仓向量满足分支约束，并给出第 3 节的精确费用差。
- `Opening.certify` 将上述引理与一个具体节点的决策、运输费、下界及可行费用绑定。

[节点核验器](../../../tests/p7/opening.py)先重放流报告，再从逐笔发货量重算各仓负载和运输费用，生成 Lean 目标。Lean 4.19.0 在主试验核验 31 个节点，在追加实验核验 61 个节点。两者有重叠。两个报告都没有不可行割。重放回执时重新生成目标并检查公理依赖，归档文件不提供可执行证明代码。

证据分为两层。原流报告的 `lean` 字段保留 `not_checked`。开仓回执的 `opening_projection` 为 `accepted`，`global_bound` 保留 `python_replay`。该回执依赖 Python 的网络翻译、流最优性和不可行割核验。第 9 节另行生成了直接针对整数模型的证明。分支覆盖另有第 8 节的条件定理。不可行节点只列入割清单，没有对应的开仓定理。

## 6. 复现和负例

在仓库根目录使用 PowerShell。若已有输入，命令会复用本地文件。解析前核对清单中的 SHA-256，字节不符即拒绝。

```powershell
New-Item -ItemType Directory -Force .tools | Out-Null
if (-not (Test-Path -LiteralPath .tools/cap41.txt)) {
    Invoke-WebRequest -Uri "https://people.brunel.ac.uk/~mastjjb/jeb/orlib/files/cap41.txt" -OutFile .tools/cap41.txt
}
python -B -m tests.p7.facility .tools/cap41.txt | Set-Content -Encoding ascii .tools/cap41-primary.json
python -B -m tests.p7.facility .tools/cap41.txt --replay .tools/cap41-primary.json | ConvertFrom-Json | Select-Object status,lower,upper
python -B -m tests.p7.facility .tools/cap41.txt --extended | Set-Content -Encoding ascii .tools/cap41-followup.json
python -B -m tests.p7.facility .tools/cap41.txt --extended --replay .tools/cap41-followup.json | ConvertFrom-Json | Select-Object status,lower,upper
python -B -m unittest tests.test_p7_facility
```

[离线测试](../../../tests/test_p7_facility.py)在 48 个小实例上枚举所有开仓和发货选择，对照可行性、根节点界和最终目标。删去子区域、改写势、改写开仓决策、调换输入或预算都应被拒绝。公开数据的重放另行运行。

按 [F0 工具链](../../../formal/README.md)准备 Lean 后，对应预算的流报告还可以生成独立的开仓回执。以下命令在已有流报告的目录中运行。

```powershell
python -B -m tests.p7.opening .tools/cap41.txt .tools/cap41-primary.json | Set-Content -Encoding ascii .tools/cap41-primary-lean.json
python -B -m tests.p7.opening .tools/cap41.txt .tools/cap41-primary.json --replay .tools/cap41-primary-lean.json
python -B -m tests.p7.opening .tools/cap41.txt .tools/cap41-followup.json --extended | Set-Content -Encoding ascii .tools/cap41-followup-lean.json
python -B -m tests.p7.opening .tools/cap41.txt .tools/cap41-followup.json --extended --replay .tools/cap41-followup-lean.json
python -B -m unittest tests.test_p7_opening
```

[开仓负例](../../../tests/test_p7_opening.py)直接修改 Lean 目标中的费率、开仓决定、下界和强制开仓的费用，逐项要求内核拒绝。把回执中的全局结论改写成由 Lean 证明也会被拒绝。

## 7. 按费用差分支能否更快证明最优

### 7.1 预先固定的比较方法

**按证明最优的题数，结果为平局。** 按费用差分支在九题上都找到更便宜的可行方案，同时也都得到更低的下界。由此可见，找到更好的可行解和更快证明最优需要分别评价。

[试验协议](../../../examples/p7/facility/comparison.json)先确定 OR-Library 第 V 至 XIII 组每组第一题 [R1]，排除第 IV 组开发题。每题每种规则最多 15 次分支，先比证明最优的题数，再报告各题差距、节点数和观测耗时。两种规则选择下界最低的区域，只考虑有正费用差的未决仓库。编号规则选编号最小者，费用差规则选差额最大者，同分时取编号最小者。按题交替先运行的规则。

[原始摘要](../../../examples/p7/facility/inputs.json)和绑定后的实例身份均已核对。每题有 50 个客户，按下表顺序每三题分别有 16、25、50 个仓库。九题全部纳入，未经独立第三方选题。此轮只比较一种分支选择，未做全套工程性能验收。

### 7.2 逐题结果

Table 7-2-1. 编号规则和费用差规则的原问题下界、可行费用及差距，单位沿用输入文件。

| 题目 | 编号下界 | 编号费用 | 编号差距 | 费用差下界 | 费用差方案费用 | 费用差规则的差距 |
| --- | --- | --- | --- | --- | --- | --- |
| cap51 | 973,459.02 | 1,069,469.04 | 96,010.01 | 970,443.05 | 1,028,534.40 | 58,091.35 |
| cap61 | 889,665.19 | 942,002.70 | 52,337.51 | 884,195.65 | 932,652.65 | 48,457.00 |
| cap71 | 878,697.92 | 944,927.82 | 66,229.90 | 864,331.51 | 932,652.65 | 68,321.14 |
| cap81 | 788,760.10 | 856,908.10 | 68,148.00 | 787,725.06 | 844,091.76 | 56,366.70 |
| cap91 | 701,733.88 | 821,329.88 | 119,596.00 | 697,461.62 | 813,900.82 | 116,439.20 |
| cap101 | 683,338.18 | 822,055.62 | 138,717.45 | 676,695.81 | 813,900.82 | 137,205.02 |
| cap111 | 744,032.96 | 965,609.11 | 221,576.15 | 742,245.11 | 921,441.24 | 179,196.12 |
| cap121 | 662,765.42 | 951,890.94 | 289,125.51 | 660,661.95 | 909,522.58 | 248,860.62 |
| cap131 | 641,569.59 | 951,890.94 | 310,321.35 | 639,244.41 | 909,522.58 | 270,278.17 |

差距为可行费用减去下界。三列分别从精确有理数取两位小数，末位可能有舍入差异。[结果摘要](../../../tests/p7/receipts/facility.json)保存精确值、程序身份、试验摘要和证明目标摘要。

两组各核验 279 个节点，均有 9/9 达到两倍保证，0/9 证明最优。费用差规则缩小了 8 题的差距，在 `cap71` 上的差距从 66,229.90 增至 68,321.14。编号与费用差两组的求解及随程检查合计用时分别约 30.08 秒和 29.90 秒。该观测与其他回归并行取得，不含后续独立重放和 Lean 核验，不能用于判定速度优劣。

### 7.3 再现实验

先按第 6 节准备 `cap41` 及两份原始流报告。以下命令按清单下载另外九个文件，不读取参考答案。可用已有输入离线执行。运行前须按[冻结要求](p7.md#63-重放和有限对照)使用干净的源码副本，数据与报告放在 `.tools` 下。

```powershell
$protocol = Get-Content -Raw examples/p7/facility/comparison.json | ConvertFrom-Json
foreach ($name in $protocol.inputs) {
    $file = Join-Path .tools "$name.txt"
    if (-not (Test-Path -LiteralPath $file)) {
        Invoke-WebRequest -Uri "https://people.brunel.ac.uk/~mastjjb/jeb/orlib/files/$name.txt" -OutFile $file
    }
}
python -B -m tests.p7.facility_pair .tools | Set-Content -Encoding ascii .tools/paired-location-results.json
python -B -m tests.p7.facility_pair .tools --replay .tools/paired-location-results.json | ConvertFrom-Json | Select-Object evidence
python -B -m tests.p7.facility_audit .tools
```

[对照重放](../../../tests/p7/facility_pair.py)逐题检查完整性、预算、分支选择和证书，重算主指标及所有差距。计时只检查格式，不能作为已证明的事实。[归档核验器](../../../tests/p7/facility_audit.py)重新检查三份流报告及相应 Lean 目标，再比对结果摘要。缺少回执时不能用摘要替代证明。

## 8. 如何从叶子证据得到整棵树的下界

[二分覆盖引理](../../../library/p7/BranchCover.lean)把仓库决定抽象为从编号到布尔值的函数。每个分支都同时包含关闭和开启两种选择。叶子必须带有完整路径，以及一个下界或不可行声明。对任意给定的原问题可行解，若其开仓决策匹配某叶子，则其费用应满足该叶下界，或由不可行证据推出矛盾。

`BranchCover.Tree.combine` 证明上述前提成立时，合并两侧的较小下界对父区域有效。一侧不可行时使用另一侧下界，两侧均不可行时排除父区域。`Tree.certify` 另检验根路径为空、每个叶子与其路径一致、报告中的全局下界等于合成结果。

[核验器](../../../tests/p7/branch_cover.py)从实际路径重建树，保留所有不可行叶子，统一叶子金额单位。Lean 已核验 `cap41` 的两棵树和第 7 节的 18 棵树。**该定理以每个叶子的证据为前提。** 这份条件证明的叶子前提仍用 Python 重放。开仓费用的逐节点 Lean 核验目前只覆盖 `cap41` 两次实验。

[负例](../../../tests/test_p7_branch_cover.py)覆盖缺失兄弟节点、遗漏叶子、重复路径、交换分支、虚增下界和伪造全局不可行。另有[对照负例](../../../tests/test_p7_facility_pair.py)检查漏题、交换两种规则、改写胜者与更换预算。

## 9. 怎样在 Lean 中证明原整数模型的最优性

**在 `cap41` 的整数模型上，Lean 证明了初次预算下的两倍保证和追加实验的最优性。** 两个定理使用同一个模型和金额单位。证明以具体可行方案和任意其他可行决策之间的比较为结论，不需要参考最优值。

### 9.1 网络最优性及不可行割

对弧 $e=(u,v)$，令 $c_e$ 为单位费用，$p_u,p_v$ 为端点的势，$x_e$ 为已知流量，$l_e,h_e$ 为上下容量。定义约化费用 $r_e=c_e+p_u-p_v$。

[流证明](../../../library/p7/Flow.lean)先检查每条弧的容量及每个顶点的净流出。若 $x_e<h_e$ 则要求 $r_e\ge0$，若 $x_e>l_e$ 则要求 $r_e\le0$。对满足容量的任意流量 $z_e$，得到 $x_e r_e\le z_e r_e$。汇总所有弧，由相同供需下势项相消得到原费用的最优性。

割证书用顶点集合的指示函数作势，检查集合的净供给是否严格大于离开集合的容量上界减去进入集合的流量下界。严格超过才推出不可行。[网络核验器](../../../tests/p7/flow_proof.py)在两份报告的 92 个节点中按网络、费用单位、偏移、下界与证书共同去重。61 个不同网络分为 16 批，全部通过。公开样例没有不可行割，割证明另用[合成用例](../../../tests/test_p7_flow_proof.py)检查。

### 9.2 从原决策证明区域下界

[模型证明](../../../library/p7/Ship.lean)独立定义第 2 节的原问题，允许任意有限个仓库与客户。每条客户需求等式和每仓容量约束都在 `Model.allowed` 中。`Model.projection` 从任意合法整数发货矩阵构造源弧和运输弧流量。单项发货不超过该客户需求，由非负性和需求等式推出。`Model.relaxation` 逐仓核对固定费用、摊分费用与强制开仓偏移，证明投影后的费用不超过原费用。

叶子的 `Model.from_flow` 将这两个结论与网络证书组合。`Model.from_cut` 可排除不可行区域。`Model.binary` 对任意合法方案按某仓开或关分情况，证明两侧共有的下界对原区域有效。两次实验分别有 16 和 31 个叶子，复用相同目标后共有 40 个叶子。最终还要直接检查原方案的可行性和全部费用。

### 9.3 具体结论和信任范围

[实例生成器](../../../tests/p7/shipping.py)将原费用统一乘以 80，以整数做精确核验。初次运行的上下界分别为 82,824,196 和 83,235,550。追加实验二者均为 83,235,550。`twice0` 证明初次方案不超过任意可行方案费用的两倍。`optimal1` 证明追加实验的方案不比任意可行方案昂贵。

[归档回执](../../../tests/p7/receipts/ship-cap41.json)记录原模型与实例身份、输入报告摘要、叶子映射、Lean 目标摘要和 53 项声明的公理依赖。可执行证明只从本地受审查的库和数值模板重新生成。Lean 证明覆盖所生成的整数模型。原始文本解析、ORProof 声明到 Lean 表示的翻译、构建环境和回执生成仍需信任。证明未给出搜索程序的任意规模终止性、运行时间上界或任意实例的近似系数。

使用第 6 节的输入与两份报告。组合证明独立于第 5、8 节的旧回执。归档回执包含工具链平台标识，跨平台重建时可先省略 `--replay`，另行核对目标摘要和声明。

```powershell
python -B -m tests.p7.flow_proof .tools | Set-Content -Encoding ascii .tools/flow-networks.json
python -B -m tests.p7.shipping .tools --replay tests/p7/receipts/ship-cap41.json
python -B -m unittest tests.test_p7_flow_proof tests.test_p7_shipping
```

[负例](../../../tests/test_p7_shipping.py)包括错误开仓向量、错误发货量、固定费或运输费改写、错误分支和伪造最优值。修改目标后直接交给 Lean，要求拒绝。流量势、容量、缩放与割的错误单独核验。

## 10. 事后合并两份完整报告

[批量合并器](../../../tests/p7/bounds.py)在原最小化问题上分别维护最小可行费用和最大全域下界。所有尝试按预先指定的来源重放，保证已达标后仍要检查其余尝试及其开销。每个决策都在原模型上重新评价。精确有理费用清除分母后交给[质量规则](../../../core/backends/portfolio.py)比较。绝对容差与费用同倍缩放，相对容差保持原值。

[选址适配器](../../../tests/p7/facility_merge.py)复查第 7 节的全部证书。九题均取编号规则的下界和费用差规则的可行解，九题的差距都比各自单独运行更小，仍有 0 题证明最优。每题用了 62 个流节点，包括两次根节点。合计 558 个节点及 558 次对应的证书检查。这个结果说明两种证据可组合，不能当作 31 个节点内的算法改进。

```powershell
python -B -m tests.p7.facility_merge .tools .tools/paired-location-results.json | Set-Content -Encoding ascii .tools/b05-merge.json
python -B -m tests.p7.facility_merge .tools .tools/paired-location-results.json --replay .tools/b05-merge.json
python -B -m unittest tests.test_p7_merge
```

[测试](../../../tests/test_p7_merge.py)覆盖跨实例、用局部界替换全域界、上下界冲突、漏计成本、缺少一侧、改写来源和错误费用单位。[固定总预算的策略对照](facility-selection.md)另行评价。

## 参考文献

[R1] J. E. Beasley. *Location: capacitated*. OR-Library. https://people.brunel.ac.uk/~mastjjb/jeb/orlib/capinfo.html

[R2] J. E. Beasley. *cap41*. OR-Library. https://people.brunel.ac.uk/~mastjjb/jeb/orlib/files/cap41.txt
