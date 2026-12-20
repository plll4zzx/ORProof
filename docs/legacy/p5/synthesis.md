# ORProof 从输入顺序程序到带证明的调度程序

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P5-02 的结构补丁、候选队列、反例重放和双机调度实例。

## 1. 用反例检查一次结构改写

[初始程序](../../../examples/program/greedy.json)按输入顺序把作业放到负载最小的机器。设 $B$ 为最长工时与半总工时向上取整的较大值。[契约](../../../examples/analysis/b01.json)要求对每个输入和每次合法选择，最大完工时间 $C$ 都满足 $3C\le4B$。

[Agent 补丁](../../../examples/synthesis/scan.patch.json)先计算 $B$，再用循环寻找第一件工时严格大于 $tB$ 的作业。找到后把它排到首位，将原来在它前面的作业各推后一位，其余位置不变。没有找到时首位下标保持为 0。补丁只提供初始比较 $B<p_k$。参数推导器从性能要求反推出 $2B<3p_k$，再提交第二份补丁。

### 1.1 对照三次执行

Table 1-1-1. 输入 `[1,1,2]` 上所有合法选择的执行结果，步数按单条完整轨迹计。

| 程序 | 主过程控制流块数 | 合法路径数 | 完工时间 | 步数 |
| --- | --- | --- | --- | --- |
| 按输入顺序 | 12 | 4 | 3 | 28 |
| 加入扫描，$t=1$ | 23 | 4 | 3 | 47 |
| 改写比较，$t=2/3$ | 23 | 2 | 2 | 49 |

这里 $B=2$。前两个程序的动作 `[0,1,0]` 均违反契约。第三个程序先放工时为 2 的作业，执行 `[0,1]` 后只能选择机器 1。重放器对旧程序核对原动作和完整轨迹。筛选器对新程序保留相同输入，从空动作前缀重新探索。

新程序在这个输入上改善了完工时间，也增加了执行步数。本阶段只报告训练观测，不做正式排名。默认训练集还包含[三个相同作业](../../../examples/analysis/three_equal.json)和[空输入](../../../examples/analysis/empty.json)。可重复使用 `--data` 指定另一组训练输入。

### 1.2 暂停、重放与导出

在项目根目录运行以下命令。先处理初始程序和第一次补丁，保存尚待筛选的第三个版本。`--replay` 只复核前缀。`--resume` 的预算是允许追加处理的候选数。导出时重新运行 Lean 核验。

```powershell
python -B -m frontends.synthesize --inspect
$file = [System.IO.Path]::GetTempFileName()
try {
    $json = python -B -m frontends.synthesize --budget 2 --emit checkpoint
    [System.IO.File]::WriteAllLines($file, [string[]]$json, [System.Text.UTF8Encoding]::new($false))
    python -B -m frontends.synthesize --replay $file --screen-only
    python -B -m frontends.synthesize --resume $file --budget 1 --emit program
}
finally {
    Remove-Item -LiteralPath $file
}
```

完整报告可用 `python -B -m frontends.synthesize` 获取。`checkpoint.records` 依次记录两个 `refuted` 和一个 `screened`。后者只说明训练集检查完成。`proofs` 以版本编号为键，`kernel_derivation_checked` 表示该版本的参数证书与程序族上界均通过核验。`proved` 列出已证版本。存在多个已证版本时，导出需用 `--revision` 指定其中一个。

## 2. 让 Agent 提交新的程序

`--inspect` 列出任务、基版本和允许修改的位置。`--patch` 可以重复提供，按声明顺序引用初始版本或前面提交的版本。传入自定义补丁时会替换默认示例。每份 `orproof.patch.v1` 补丁携带 `task`、`base` 和非空 `edits`。每个位置在同一份补丁中只能填写一次。

[调度接入层](../../../library/schedule_search.py)开放预处理和位置选择。`preprocess` 可填写扫描、比较和局部更新，`position` 负责生成作业下标。示例中下标名为 `j`，改名后以 `--inspect` 给出的 `output` 和 `reads` 为准。两处都可以调用 `helpers` 新增的有类型辅助过程。`preference` 只允许替换合法机器之间的选择评分。机器守卫、原有辅助过程、负载更新、返回值和任务契约保持固定。

[补丁检查器](../../../core/synthesis/patches.py)将所有编辑一起代入，再编译完整程序，按控制流块检查允许的操作、局部写入、输入可见性和输出类型。结构检查允许提交新的辅助过程。现有证明规则若无法识别程序结构，推导记录保持 `open`，仍可查看训练执行。

## 3. 区分反例、证明缺口与预算不足

在小作业分支取 $B=8$、$a=b=4$、$q=8$、$z=11$。初始扫描阈值为 1 时，松弛条件允许该点，违反量为 $1/3$。但在两台负载均为 4 的机器上放置工时为 8 的作业，放置后该机器的负载只能是 12。`--hint` 接收的抽象点只产生分析记录。只有在具体输入上执行并重放失败轨迹，才会标记该程序为 `refuted`。

[队列](../../../core/synthesis/queue.py)在候选之间暂停。`--paths` 限制每个输入探索的路径数，`--fuel` 限制单次执行工作量，`--limit` 限制出口检查与推导中的搜索。没有发现真实失败但覆盖不全时状态为 `open`。队列耗尽只说明已提交的工作处理完毕。

恢复时重建任务、补丁空间、解释器身份、训练输入和预算，重新检查历史轨迹、参数证书及待处理队列。重放会消耗计算时间，已处理的候选不会重复计入 `spent`。检查点本身不能充当 Lean 证明。

[参数推导指南](parameter-derivation.md)说明如何核验条件。报告中 `expansion.certificate.projection.input.scope.transfer` 保存排列、工作量和分类引理的身份，`projection.result` 给出充分条件。当前自动推导只覆盖已有双机离线调度证明规则支持的控制流。结构改写由 Agent 提交，系统尚未自动搜索任意循环或发明新引理。

```powershell
python -B -m unittest tests.test_synthesis
```

## 4. 改写程序后的证明与成本

[控制流分析](../../../core/analysis/flow.py)保留原始程序，另建一个只分析返回值的视图。双机调度和容量递增两个案例共享以下两条规则。

1. 略去结果无人读取且求值一定有定义的标量 `let`。可用表达式限于标量常量、引用、加减乘和简单比较。下标访问、除法、向量分配和可变状态不能按这条规则移除。
2. 展开紧接着用于一次标量初始化的单返回值过程。过程必须无递归、无前置条件，返回表达式只使用形参和上述全定义运算。后置条件可以留空，或逐条写成返回值等于实际返回表达式。分析器拒绝直接采信其他声明。

[调度控制流规则](../../../library/schedule_flow.py)沿分支和回边识别扫描比较、位置计算、机器选择和负载更新，要求所有程序块均有对应角色或简化记录。证明图中的 `scope.flow.roles` 将角色映射到原程序块编号，`scope.flow.reductions` 记录简化位置。参数改写只修改原比较中的两个系数。反例重放、成本统计与证明身份均以原程序或实际修订程序为准。

[调度测试](../../../tests/test_schedule_rewrites.py)同时改名、插入无用语句、将 $k<n$ 改写为 $k+1\le n$ 并抽取下标计算过程，重新核验相对 $B$ 的 $4/3$ 上界和紧性。[容量测试](../../../tests/test_loop_kernel.py)把初值提取为过程并在循环内插入无用语句，重新核验最优性。两个案例都限定在离线、无步骤和资源上限的证明任务。简化规则属于受信任的翻译环节。Lean 核验翻译后的定理，运行时成本和 Python 执行器的普遍一致性仍待证明。

```powershell
python -B -m unittest tests.test_schedule_rewrites tests.test_loop_kernel
```
