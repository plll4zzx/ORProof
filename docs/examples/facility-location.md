# 容量选址的上下界和恢复

> 写作日期：2026-12-20
>
> 范围：从流证书恢复开仓决策，分清可行费用、全域下界和剩余证明目标。

以下命令从仓库根目录运行。环境和工具链见[命令指南](../guides/commands.md)。

## 1. 先检查小例，再取得公开输入

```powershell
python -B -m unittest tests.test_p7_facility tests.test_p7_merge
```

公开实验另需按[数据获取说明](../legacy/p7-public/facility.md#6-复现和负例)准备 `.tools/cap41.txt`。核对摘要后在干净副本中运行。`--extended` 使用单独的追加预算，原试验的达标状态保持不变。

```powershell
python -B -m tests.p7.facility .tools/cap41.txt | ConvertFrom-Json | Select-Object lower,upper
python -B -m tests.p7.facility .tools/cap41.txt --extended | ConvertFrom-Json | Select-Object lower,upper
```

## 2. 找出证明进展的来源

主试验 31 个流节点给出可行费用 1,040,444.375 和下界 1,035,302.45。追加实验使用 61 个节点，费用不变，界提高到同一数值。先核对恢复方案，再检查所有分支覆盖和叶子证据。完成这两件事才能确认最优。

不同尝试可以分别提供更好的解和更强的界。合并时须回到同一原问题、换回原单位并计入所有尝试。不能仅凭九个费用变体的结果决定其他网络的策略。参见[两次启动的固定预算对照](../legacy/p7-public/facility-selection.md)与[跨网络结果](../legacy/README.md#8-公开选址实验的收尾记录)。

## 3. 单独检查 Lean 回执

先按[原模型证明](../legacy/p7-public/facility.md#9-怎样在-lean-中证明原整数模型的最优性)准备两份流报告。

```powershell
python -B -m tests.p7.shipping .tools --replay tests/p7/receipts/ship-cap41.json
```

Lean 结论覆盖生成的整数模型和该实例，输入翻译与算法族终止性仍需单独核对。
