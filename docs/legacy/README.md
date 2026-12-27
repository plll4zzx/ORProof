# ORProof 阶段档案

> 写作日期：2026-12-27
>
> 范围：历史判断、原始实施顺序与旧冻结命令。

## 1. 按阶段查阅

[当前工程基线](#234-研发方案与文档入口)（develop） · [主分支基线](#235-主分支的独立文档输入) · [基准与兼容命令](../guides/maintenance.md) · [历史开发记录](milestones/early.md)。以下章节标题保留原锚点，点击进入对应分卷。

[公开基准阶段归档](p7-public/README.md)保存语言研发调整前的五份设计与台账快照，以及四份实验报告。以下记录保留当时的结论。复核当前实现请回到[文档总览](../README.md)和[开发状态](../development-status.md)。

Table 1-1-1. 按工作包归档的交付材料。现行文档只保留通用规则和常用操作。

| 阶段 | 历史记录 | 现行入口 |
| --- | --- | --- |
| P0 | [原型能力](p0/p0-baseline.md) | [需求](../requirements.md) |
| P1 | [交付](p1/p1-delivery.md)、[评审](p1/p1-review.md)、[契约与结构](p1/contracts-and-structures.md)、[建模与知识](p1/formulations-and-knowledge.md) | [数学项](../language/mathematics.md)、[建模](../language/modeling.md) |
| P2 | [程序](p2/programs.md)、[整数盒](p2/box-search.md)、[计量](p2/cost-and-dp.md)、[在线决策](p2/online.md) | [算法语义](../language/algorithms.md) |
| P3 | [循环](p3/loop-proofs.md)、[双机上界](p3/move-first.md)、[执行细化](p3/refinement.md)、[定理依赖](p3/proof-instances.md)、[紧性](p3/performance.md) | [保证](../language/guarantees.md)、[证明](../language/proofs.md) |
| P4 | [区域界](p4/region-proofs.md)、[背包](p4/knapsack-proof.md)、[松弛](p4/lp-relaxation.md)、[局优](p4/two-opt.md)、[变换](p4/transform.md)、[数值恢复](p4/backend.md)、[分支分析](p4/analysis-bounds.md) | [后端](../guides/backend.md)、[背包](../examples/knapsack.md)、[局部搜索](../examples/local-search.md) |
| P5 | [参数](p5/parameter-derivation.md)、[结构](p5/synthesis.md)、[选择](p5/selection.md)、[联合搜索](p5/joint-search.md)、[重构](p5/reformulation.md)、[协同](p5/portfolio.md)、[研究过程](p5/investigation.md) | [研究方法](../theory/research-methods.md)、[调度](../examples/scheduling.md) |
| 跨阶段案例 | [B01 实例下界](p5/analysis-check.md)、[B14 业务对照](p5/production-case.md) | [算法分析](../theory/algorithm-analysis.md)、[生产排程](../examples/production.md) |
| P6 | [修订和恢复协议](p6/agent.md) | [Agent 指南](../guides/agent.md) |
| P7 | [前两轮冻结](freeze-history.md)、[公开基准与设计快照](p7-public/README.md) | [验收基线迁移](#10-文档路径与验收基线迁移) |

B01 和 B14 的材料横跨多个阶段，按研究和模型重构用途收录于 P5。目录只表示查阅位置，验收归属以[工作包映射](../implementation-plan.md#5-验收追踪与发布)为准。

## [2. 公开调度主试验版本的回归](baselines/02-39.md#2-公开调度主试验版本的回归)

## [3. 合并设计与调度修订后的回归](baselines/02-39.md#3-合并设计与调度修订后的回归)

## [4. 调度报告重放与公开留出评价的回归](baselines/02-39.md#4-调度报告重放与公开留出评价的回归)

## [5. 参数化舍入与首版容量选址的回归](baselines/02-39.md#5-参数化舍入与首版容量选址的回归)

## [6. 开仓引理与分支规则对照的回归](baselines/02-39.md#6-开仓引理与分支规则对照的回归)

## [7. 原整数模型和证据合并的回归](baselines/02-39.md#7-原整数模型和证据合并的回归)

## [8. 公开选址实验的收尾记录](baselines/02-39.md#8-公开选址实验的收尾记录)

## [9. 存放规则](baselines/02-39.md#9-存放规则)

## [10. 文档路径与验收基线迁移](baselines/02-39.md#10-文档路径与验收基线迁移)

## [11. 固定决策开发基线](baselines/02-39.md#11-固定决策开发基线)

## [12. 情景增补与算法证明基线](baselines/02-39.md#12-情景增补与算法证明基线)

## [13. 仿射模型变换开发基线](baselines/02-39.md#13-仿射模型变换开发基线)

## [14. 程序路径义务开发基线](baselines/02-39.md#14-程序路径义务开发基线)

## [15. 保证驱动的比例搜索开发基线](baselines/02-39.md#15-保证驱动的比例搜索开发基线)

## [16. 可恢复研究会话开发基线](baselines/02-39.md#16-可恢复研究会话开发基线)

## [17. 算法与证明对照实验开发基线](baselines/02-39.md#17-算法与证明对照实验开发基线)

## [18. 自动重构对照开发基线](baselines/02-39.md#18-自动重构对照开发基线)

## [19. 合成决策事件开发基线](baselines/02-39.md#19-合成决策事件开发基线)

## [20. 多种子规模实验开发基线](baselines/02-39.md#20-多种子规模实验开发基线)

## [21. 有界整数 MPS 输入基线](baselines/02-39.md#21-有界整数-mps-输入基线)

## [22. 非穷举仿射变换开发基线](baselines/02-39.md#22-非穷举仿射变换开发基线)

## [23. 保证驱动的整数分支基线](baselines/02-39.md#23-保证驱动的整数分支基线)

## [24. 分支增量核验开发基线](baselines/02-39.md#24-分支增量核验开发基线)

## [25. 固定契约下的分支修复基线](baselines/02-39.md#25-固定契约下的分支修复基线)

## [26. 自主分支搜索开发基线](baselines/02-39.md#26-自主分支搜索开发基线)

## [27. 局部取等条件开发基线](baselines/02-39.md#27-局部取等条件开发基线)

## [28. 叶节点与坐标证明的对应基线](baselines/02-39.md#28-叶节点与坐标证明的对应基线)

## [29. 分支方法复用基线](baselines/02-39.md#29-分支方法复用基线)

## [30. 严格整数界基线](baselines/02-39.md#30-严格整数界基线)

## [31. 统一任务入口基线](baselines/02-39.md#31-统一任务入口基线)

## [32. 共同排程与扩展语义基线](baselines/02-39.md#32-共同排程与扩展语义基线)

## [33. 从源输入核验实例命题的基线](baselines/02-39.md#33-从源输入核验实例命题的基线)

## [34. 局部引理与增量重验基线](baselines/02-39.md#34-局部引理与增量重验基线)

## [35. 受限核验入口基线](baselines/02-39.md#35-受限核验入口基线)

## [36. 量纲检查与 M1 核验清单](baselines/02-39.md#36-量纲检查与-m1-核验清单)

## [37. F0 回执与分模块回归](baselines/02-39.md#37-f0-回执与分模块回归)

## [38. 受限核验异常停机](baselines/02-39.md#38-受限核验异常停机)

## [39. 嵌套循环与回溯证明](baselines/02-39.md#39-嵌套循环与回溯证明)

## [40. M1 完整回归对照与历史调度轨迹](baselines/40-79.md#40-m1-完整回归对照与历史调度轨迹)

## [41. 表格循环与逐次写入](baselines/40-79.md#41-表格循环与逐次写入)

## [42. 结构化程序的全输入证明](baselines/40-79.md#42-结构化程序的全输入证明)

## [43. 源文与结构化程序的核对](baselines/40-79.md#43-源文与结构化程序的核对)

## [44. 局部引理的可达状态前提](baselines/40-79.md#44-局部引理的可达状态前提)

## [45. 单次执行的事件与数学结果](baselines/40-79.md#45-单次执行的事件与数学结果)

## [46. 三类算法修改的核验对照](baselines/40-79.md#46-三类算法修改的核验对照)

## [47. 搜索前沿的局部义务与区域核验](baselines/40-79.md#47-搜索前沿的局部义务与区域核验)

## [48. 限额队列与暂停界](baselines/40-79.md#48-限额队列与暂停界)

## [49. 队列保持定理与中间区域核验](baselines/40-79.md#49-队列保持定理与中间区域核验)

## [50. 区间标注与大域核验](baselines/40-79.md#50-区间标注与大域核验)

## [51. 队列策略与最小安全阈值](baselines/40-79.md#51-队列策略与最小安全阈值)

## [52. 统一任务和 Agent 的输入限额](baselines/40-79.md#52-统一任务和-agent-的输入限额)

## [53. 统一公理审查与退出结论绑定](baselines/40-79.md#53-统一公理审查与退出结论绑定)

## [54. 依赖撤销和独立重验失败](baselines/40-79.md#54-依赖撤销和独立重验失败)

## [55. 路径证明与局部引理的审计比对](baselines/40-79.md#55-路径证明与局部引理的审计比对)

## [56. 模块返回值与审计输出的一致性](baselines/40-79.md#56-模块返回值与审计输出的一致性)

## [57. 观测历史与最早决策时点](baselines/40-79.md#57-观测历史与最早决策时点)

## [58. 分阶段策略与读取记录](baselines/40-79.md#58-分阶段策略与读取记录)

## [59. 回归落盘和执行审计](baselines/40-79.md#59-回归落盘和执行审计)

## [60. 从保证发现加权覆盖路线](baselines/40-79.md#60-从保证发现加权覆盖路线)

## [61. 工作区请求拒绝诊断](baselines/40-79.md#61-工作区请求拒绝诊断)

## [62. 换机与复核工具集成](baselines/40-79.md#62-换机与复核工具集成)

## [63. 有限实例的定义域义务](baselines/40-79.md#63-有限实例的定义域义务)

## [64. 二元向量实例的定义域证明](baselines/40-79.md#64-二元向量实例的定义域证明)

## [65. 整数向量的 Mathlib 极值复核](baselines/40-79.md#65-整数向量的-mathlib-极值复核)

## [66. 增量和冷启动的资源观测](baselines/40-79.md#66-增量和冷启动的资源观测)

## [67. 单次读取留出输入](baselines/40-79.md#67-单次读取留出输入)

## [68. 由源模型重算定义域记录](baselines/40-79.md#68-由源模型重算定义域记录)

## [69. 有限集合与部分映射](baselines/40-79.md#69-有限集合与部分映射)

## [70. 逐项核对产能记录](baselines/40-79.md#70-逐项核对产能记录)

## [71. 跨平台重新核验分支证明](baselines/40-79.md#71-跨平台重新核验分支证明)

## [72. 独立复核成本报告](baselines/40-79.md#72-独立复核成本报告)

## [73. 固定单位声明的键序](baselines/40-79.md#73-固定单位声明的键序)

## [74. 重放时检查出口引理撤回](baselines/40-79.md#74-重放时检查出口引理撤回)

## [75. 冻结程序后绑定配对样本](baselines/40-79.md#75-冻结程序后绑定配对样本)

## [76. 按决策值读取部分映射](baselines/40-79.md#76-按决策值读取部分映射)

## [77. 从锁定源码重建极值证明依赖](baselines/40-79.md#77-从锁定源码重建极值证明依赖)

## [78. 复核合成条款的来源与解释](baselines/40-79.md#78-复核合成条款的来源与解释)

## [79. 核验最小采购代价](baselines/40-79.md#79-核验最小采购代价)

## [80. 核对扩展程序的执行范围](baselines/80-119.md#80-核对扩展程序的执行范围)

## [81. 核对归约变量的作用域](baselines/80-119.md#81-核对归约变量的作用域)

## [82. 独立运行极值复核测试](baselines/80-119.md#82-独立运行极值复核测试)

## [83. 复查运行中的数据授权](baselines/80-119.md#83-复查运行中的数据授权)

## [84. 逐项核对模块调用](baselines/80-119.md#84-逐项核对模块调用)

## [85. 归档任务原文与逐版证明](baselines/80-119.md#85-归档任务原文与逐版证明)

## [86. 核对双向目标的界与质量](baselines/80-119.md#86-核对双向目标的界与质量)

## [87. 跨环境核对调度观测](baselines/80-119.md#87-跨环境核对调度观测)

## [88. 核验不可约冲突](baselines/80-119.md#88-核验不可约冲突)

## [89. 核对两个快照间的界和决策](baselines/80-119.md#89-核对两个快照间的界和决策)

## [90. 按事件重验固定决策](baselines/80-119.md#90-按事件重验固定决策)

## [91. 核对业务条款与实际交付决策](baselines/80-119.md#91-核对业务条款与实际交付决策)

## [92. 核对有限映射的实例翻译](baselines/80-119.md#92-核对有限映射的实例翻译)

## [93. 限制配对评价的解释器调用](baselines/80-119.md#93-限制配对评价的解释器调用)

## [94. 保留容量耗尽前的界和决策](baselines/80-119.md#94-保留容量耗尽前的界和决策)

## [95. 逐次复算驻留内存采样峰值](baselines/80-119.md#95-逐次复算驻留内存采样峰值)

## [96. 从宿主输入核对声明类型](baselines/80-119.md#96-从宿主输入核对声明类型)

## [97. 核对共同排程和修复网络](baselines/80-119.md#97-核对共同排程和修复网络)

## [98. 归档原始条款和共同排程](baselines/80-119.md#98-归档原始条款和共同排程)

## [99. 统一交付归档的返回格式](baselines/80-119.md#99-统一交付归档的返回格式)

## [100. 登记配对评价的跨轮接触](baselines/80-119.md#100-登记配对评价的跨轮接触)

## [101. 从原式复算按键读取次数](baselines/80-119.md#101-从原式复算按键读取次数)

## [102. 定位重放的首个差异](baselines/80-119.md#102-定位重放的首个差异)

## [103. 定位固定决策的翻译差异](baselines/80-119.md#103-定位固定决策的翻译差异)

## [104. 核对二元向量的实际出口](baselines/80-119.md#104-核对二元向量的实际出口)

## [105. 登记运行环境并复核配对退化](baselines/80-119.md#105-登记运行环境并复核配对退化)

## [106. 证明映射与向量的可达定义域](baselines/80-119.md#106-证明映射与向量的可达定义域)

## [107. 逐点核对有理数映射](baselines/80-119.md#107-逐点核对有理数映射)

## [108. 从修订归档重建决策证明](baselines/80-119.md#108-从修订归档重建决策证明)

## [109. 记录配对评价的实际停止位置](baselines/80-119.md#109-记录配对评价的实际停止位置)

## [110. 核对向量项类型和解码原文](baselines/80-119.md#110-核对向量项类型和解码原文)

## [111. 重验旧方案的最优性](baselines/80-119.md#111-重验旧方案的最优性)

## [112. 核对有限映射的实例最优解](baselines/80-119.md#112-核对有限映射的实例最优解)

## [113. 保留空归约作为键的来源](baselines/80-119.md#113-保留空归约作为键的来源)

## [114. 核对配对评价前的已见输入](baselines/80-119.md#114-核对配对评价前的已见输入)

## [115. 核对带生效期的产能换算](baselines/80-119.md#115-核对带生效期的产能换算)

## [116. 保留中断前的修订观测](baselines/80-119.md#116-保留中断前的修订观测)

## [117. 复核冻结候选的事件与扩展](baselines/80-119.md#117-复核冻结候选的事件与扩展)

## [118. 复核冻结候选的条款与试验](baselines/80-119.md#118-复核冻结候选的条款与试验)

## [119. 复核冻结候选的模拟采用](baselines/80-119.md#119-复核冻结候选的模拟采用)

## [120. 复核冻结候选的试验登记与报告](baselines/120-159.md#120-复核冻结候选的试验登记与报告)

## [121. 复核冻结候选的受限入口](baselines/120-159.md#121-复核冻结候选的受限入口)

## [122. 复核冻结候选的定义域和顺序](baselines/120-159.md#122-复核冻结候选的定义域和顺序)

## [123. 保留冻结候选的增量成本缺测](baselines/120-159.md#123-保留冻结候选的增量成本缺测)

## [124. 复核冻结候选的宿主和子进程采样](baselines/120-159.md#124-复核冻结候选的宿主和子进程采样)

## [125. 回收受限核验的暂存副本](baselines/120-159.md#125-回收受限核验的暂存副本)

## [126. 复核冻结候选的工作进程](baselines/120-159.md#126-复核冻结候选的工作进程)

## [127. 核对授权到期和备份恢复](baselines/120-159.md#127-核对授权到期和备份恢复)

## [128. 在宿主锁内完成交付前的授权检查](baselines/120-159.md#128-在宿主锁内完成交付前的授权检查)

## [129. 复核独立的暂存修复候选](baselines/120-159.md#129-复核独立的暂存修复候选)

## [130. 核对暂存修复候选的交付与回归](baselines/120-159.md#130-核对暂存修复候选的交付与回归)

## [131. 核对空闲清理和虚拟机外备份恢复](baselines/120-159.md#131-核对空闲清理和虚拟机外备份恢复)

## [132. 核对限额队列的区域工作量](baselines/120-159.md#132-核对限额队列的区域工作量)

## [133. 核对局部改进的终止和早停](baselines/120-159.md#133-核对局部改进的终止和早停)

## [134. 核验实区间多项式](baselines/120-159.md#134-核验实区间多项式)

## [135. 核验有限历史上的策略](baselines/120-159.md#135-核验有限历史上的策略)

## [136. 核验有限阶段的递推](baselines/120-159.md#136-核验有限阶段的递推)

## [137. 核验共享容量分解](baselines/120-159.md#137-核验共享容量分解)

## [138. 核验排程承诺与产能观察](baselines/120-159.md#138-核验排程承诺与产能观察)

## [139. 核验单循环执行路径与步数](baselines/120-159.md#139-核验单循环执行路径与步数)

## [140. 核验调用栈与嵌套循环](baselines/120-159.md#140-核验调用栈与嵌套循环)

### [140.1 合并后的调度观测复核](baselines/120-159.md#1401-合并后的调度观测复核)

## [141. 核验含选择的完整执行树](baselines/120-159.md#141-核验含选择的完整执行树)

## [142. 核验标量程序族的终止与步数](baselines/120-159.md#142-核验标量程序族的终止与步数)

## [143. 核验任意长度向量的单次扫描](baselines/120-159.md#143-核验任意长度向量的单次扫描)

## [144. 核验跨项比较与直接执行](baselines/120-159.md#144-核验跨项比较与直接执行)

## [145. 核对定型栈程序的全输入对应](baselines/120-159.md#145-核对定型栈程序的全输入对应)

## [146. 核对程序族的增量证明](baselines/120-159.md#146-核对程序族的增量证明)

## [147. 核对两种精确算法的全输入保证](baselines/120-159.md#147-核对两种精确算法的全输入保证)

## [148. 核对表格程序的执行成本](baselines/120-159.md#148-核对表格程序的执行成本)

## [149. 核对邻域修订与早停](baselines/120-159.md#149-核对邻域修订与早停)

## [150. 核对同版验收索引](baselines/120-159.md#150-核对同版验收索引)

## [151. 逐版重建程序族证明图](baselines/120-159.md#151-逐版重建程序族证明图)

## [152. 从原始契约重建全输入命题](baselines/120-159.md#152-从原始契约重建全输入命题)

## [153. 从契约生成近似保证](baselines/120-159.md#153-从契约生成近似保证)

## [154. 定型栈上的最大值与向上取整](baselines/120-159.md#154-定型栈上的最大值与向上取整)

## [155. 从含选择的程序生成全路径保证](baselines/120-159.md#155-从含选择的程序生成全路径保证)

## [156. 间接下标与有符号最大值](baselines/120-159.md#156-间接下标与有符号最大值)

## [157. 程序族证明的模块复用](baselines/120-159.md#157-程序族证明的模块复用)

## [158. 按输入规模检查局部动作](baselines/120-159.md#158-按输入规模检查局部动作)

## [159. 检查跨循环的标记读取](baselines/120-159.md#159-检查跨循环的标记读取)

## [160. 核对证明模式与审计调用](baselines/160-173.md#160-核对证明模式与审计调用)

## [161. 核对搜索源文与原决策契约](baselines/160-173.md#161-核对搜索源文与原决策契约)

## [162. 分别恢复答案与核对替换成本](baselines/160-173.md#162-分别恢复答案与核对替换成本)

## [163. 从源文执行队列并核对时钟](baselines/160-173.md#163-从源文执行队列并核对时钟)

## [164. 在有界整数模型上核对局部改进](baselines/160-173.md#164-在有界整数模型上核对局部改进)

## [165. 预览版体验入口](baselines/160-173.md#165-预览版体验入口)

## [166. 通用组件与自动核验](baselines/160-173.md#166-通用组件与自动核验)

## [167. 英文首页与实验复现](baselines/160-173.md#167-英文首页与实验复现)

## [168. 连续循环与跨任务复用](baselines/160-173.md#168-连续循环与跨任务复用)

## [169. 从保证选路与迭代补证](baselines/160-173.md#169-从保证选路与迭代补证)

## [170. 跨问题结构迁移与引理复用](baselines/160-173.md#170-跨问题结构迁移与引理复用)

## [171. 持久研究预算与同版复核](baselines/160-173.md#171-持久研究预算与同版复核)

## [172. 研究引理调用审计](baselines/160-173.md#172-研究引理调用审计)

## [173. 研究与基础设施职责分工](baselines/160-173.md#173-研究与基础设施职责分工)

## 174. 公共语言入口

[上版清单](../../tests/p7/p7-m415.lock.json)的标识为 `9d86518f01252dbe1bb4b469d32fe0267728a0a0b43fa62e40dd6e2bdb7bf9f7`。原有 1113 个文件逐项未变。将扩展语法、执行调度和可选展开移至 [orproof](../../orproof/driver.py)，连同包和命令入口共增加 5 个受保护文件。现有 Python 核验器、Lean 库和冻结规则保持原样。[迁移测试](../../tests/test_p7_relocation.py)核对这五个摘要、恢复上一版清单并拒绝错误版本。历史结果仍归原版。

```sh
export ORPROOF_BASELINE=7942898f09d8ce01c055daad8a43e352d67d7f413b01d310ad8f51848dd46078
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_unified tests.test_p7_relocation tests.test_preflight
```

## 175. 动态整数子问题与解恢复

[上版清单](../../tests/p7/p7-u123.lock.json)保留标识 `7942898f09d8ce01c055daad8a43e352d67d7f413b01d310ad8f51848dd46078`。在原有 1118 项中，只改动 [命令参数](../../orproof/__main__.py)和[执行调度](../../orproof/driver.py)。新增[整数块前端](../../orproof/integer.py)、[求解适配器](../../orproof/solver.py)和[证明生成](../../orproof/transfer.py)，共保护 1121 个文件。Python 核验器、Lean 库和冻结检查规则不变。求解器返回的数值在 Lean 中重新核验。[迁移测试](../../tests/test_p7_relocation.py)逐项比对五个文件，恢复上一版清单并拒绝旧标识。

```sh
export ORPROOF_BASELINE=dc204ef5f1485eb320ceb57d144bd7438fcb5527767f2ee26d40dc6751283c3a
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_integer tests.test_p7_relocation tests.test_preflight
```

## 176. 数学声明与程序族证明入口

[上版清单](../../tests/p7/p7-u456.lock.json)保留标识 `dc204ef5f1485eb320ceb57d144bd7438fcb5527767f2ee26d40dc6751283c3a`。在原有 1121 项中，修改了[数学语法](../../orproof/language.py)和[执行调度](../../orproof/driver.py)，另新增[程序族后端选择](../../orproof/family.py)及[反馈整理](../../orproof/feedback.py)。现有 Python 核验器、Lean 库和冻结规则保持不变。[迁移测试](../../tests/test_p7_relocation.py)逐项检查四个前端文件并恢复旧清单。旧回执仍归原版。

```sh
export ORPROOF_BASELINE=284d240d84c4f38bcff044931919cc0f116404111a370b94655fc012e3ec2338
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_quantified tests.test_p7_relocation tests.test_preflight
```

## 177. 成本记录与二元原模型证明

[上版清单](../../tests/p7/p7-u789.lock.json)保留标识 `284d240d84c4f38bcff044931919cc0f116404111a370b94655fc012e3ec2338`。在 1123 项中调整了执行调度、程序族调度和整数调用的计时，加入[成本记录](../../orproof/cost.py)、[证明生成](../../orproof/binary.py)和[二元行列引理与解码器](../../library/p7/BinaryRows.lean)。现有 Python 核验器与冻结规则保持不变。[迁移测试](../../tests/test_p7_relocation.py)核对六个文件、逐项拒绝改动并恢复旧版清单。新回执须从原输入重建。

```sh
export ORPROOF_BASELINE=c8f2c441bb97bcf17c91f4952ee6195edcf21b7068f3f04af6aa941b362b6757
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_u1012 tests.test_p7_relocation tests.test_preflight
```

## 178. 工程审计和文档分卷

[上版清单](../../tests/p7/p7-u1012.lock.json)标识为 `c8f2c441bb97bcf17c91f4952ee6195edcf21b7068f3f04af6aa941b362b6757`。工程整理 R1 至 R4 调整开发交接、回归清单和需求追踪，新增静态职责清单。保护范围增至 1127 项。按[工程差异](../../tests/p7/engineering.json)验证变更后的文件再反向恢复旧清单。原始证明和旧版结果继续绑定原候选。

```sh
export ORPROOF_BASELINE=ef8778e9e3503782f55a5bd28572cd9a93ad806db4d4c8f0b706c313a0d995e0
python -B -m checks.freeze --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_traceability
```

## 179. 实验迁移与原地归档

[上版清单](../../tests/p7/p7-r4.lock.json)标识为 `ef8778e9e3503782f55a5bd28572cd9a93ad806db4d4c8f0b706c313a0d995e0`。工程整理 R5 至 R8 将基准、实验与兼容代码移出测试模块，新增[历史文件索引](../../archive/registry.json)和[主题索引](../../checks/topics.json)，统一预检并更新开发入口。受保护清单共 1147 项。历史材料保留原路径，复核时核对全部登记摘要与前版身份。使用[迁移记录](../../tests/p7/engineering.json)复原旧清单。操作见[维护指南](../guides/maintenance.md)。

```sh
export ORPROOF_BASELINE=e59a8fc2ebcdf70982412402a90a26f6eb468dab2602a614309b35b09c33a816
python -B -m checks --expect "$ORPROOF_BASELINE"
```

## 180. 动态求解与多级恢复

[上版清单](../../tests/p7/p7-r8.lock.json)标识为 `e59a8fc2ebcdf70982412402a90a26f6eb468dab2602a614309b35b09c33a816`。M4.16 的 G1 至 G3 调整公开语言前端、动态请求调度、预算记录和证明义务生成。受保护清单共 1148 项。沿用原数学核验器和程序语义。按[差异表](../../tests/p7/engineering.json)的 `r8` 项逆向恢复上一版。复现实例见[动态调用与多级恢复](../guides/agent.md#1724-重放动态调用和多级恢复)。

```sh
export ORPROOF_BASELINE=6f8e9351616850895bf22597a44493d5c4cdc881327c076b600774040fb4dfb4
python -B -m checks --expect "$ORPROOF_BASELINE"
```

## 181. 数学模块与组合程序族

[上版清单](../../tests/p7/p7-g123.lock.json)标识为 `6f8e9351616850895bf22597a44493d5c4cdc881327c076b600774040fb4dfb4`。M4.16 的 G4 至 G6 新增数学模块加载、组合义务生成及两份 Lean 源码。受保护清单共 1152 项。[差异表](../../tests/p7/engineering.json)的 `g123` 项保留前后摘要。按[重放说明](../guides/agent.md#1725-复核数学模块和组合程序族)复核本版。

```sh
export ORPROOF_BASELINE=35aed4984ad730218e524e4c5c1667accd2bf2f1e637937ed764a6dd6cf05735
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_g456 tests.test_p7_layout tests.test_p7_relocation
```

## 182. 稀疏模型与增量重验

[前版清单](../../tests/p7/p7-g456.lock.json)标识为 `35aed4984ad730218e524e4c5c1667accd2bf2f1e637937ed764a6dd6cf05735`。本版增加稀疏证书入口与 Lean 引理，更新命令路由、交接规则和历史登记，共保护 1154 项。[差异表](../../tests/p7/engineering.json)的 `g456` 记录五个路径的变化。按[复核步骤](../guides/agent.md#1726-稀疏模型与增量重验)重建证据。

```sh
export ORPROOF_BASELINE=8799114417cf8d1c36d092967611315d1461f85c4557870bd1a003c3bb1e7621
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_g789 tests.test_p7_layout tests.test_p7_relocation
```

## 183. 开放研究与同版复核

[前版清单](../../tests/p7/p7-g789.lock.json)标识为 `8799114417cf8d1c36d092967611315d1461f85c4557870bd1a003c3bb1e7621`。本次新增研究接口和同版复核入口，调整命令分派、无循环程序的后端选择、交接链接和历史登记，共保护 1156 项。[差异表](../../tests/p7/engineering.json)的 `g789` 记录六个路径。Python 数学核验器保持冻结。

```sh
export ORPROOF_BASELINE=42651ffbbfeebca758df147ebdbd464073953079b4a0c9238ff44f3d7913f190
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_research_api tests.test_p7_layout tests.test_p7_relocation
```

同版对照还要核对包含扩展的源码清单、运行环境、测试名和预算，见[复核步骤](../guides/agent.md#1728-同版证据汇总)。

## 184. 证明依赖与开放目标

[前版清单](../../tests/p7/p7-g1012.lock.json)标识为 `42651ffbbfeebca758df147ebdbd464073953079b4a0c9238ff44f3d7913f190`。[差异表](../../tests/p7/engineering.json)的 `g1012` 项记录程序入口中的来源追踪、证明分组、反馈和路由调整，以及同版测试清单、交接链接与历史登记。首次修订的[清单](../../tests/p7/p7-cuts.lock.json)标识为 `5f6d49b8577d222a4249bf66ad7bdf34eee8109c1b2629e9a4a48801fb6b1fa7`。追加多动作分支定位与 Lean 证明生成修复后，差异表的 `cuts` 项保留两份源文件及历史登记的变化。最终共保护 1158 项。`core/`、`formal/`、`frontends/` 及 Lean 数学库未修改。

```sh
export ORPROOF_BASELINE=4375106a5e9215e228730a77f8c35a9a577856e8267049179963a1f96d7c7908
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_cut_feedback tests.test_p7_layout tests.test_p7_relocation
```

按[诊断与修订步骤](../guides/agent.md#1730-定位开放目标并重验)重放。本版扩展了反馈内容与同版测试清单，旧反馈及旧计划的通过记录仅归原候选。

## 185. 跨文件数学依赖重验

[前版清单](../../tests/p7/p7-actions.lock.json)标识为 `4375106a5e9215e228730a77f8c35a9a577856e8267049179963a1f96d7c7908`。[差异表](../../tests/p7/engineering.json)的 `actions` 项保留声明来源、程序引用、证明分组、反馈、同版测试及历史登记的变化。新增[数学分组](../../orproof/math_modules.py)，共保护 1159 项。`core/`、`formal/`、`frontends/` 和 Lean 数学库保持原样。

```sh
export ORPROOF_BASELINE=8291f86ff036aad4001d85fe877368b4f774884d38cda4dbba8e47e6e9832fae
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_math_modules tests.test_p7_layout tests.test_p7_relocation
```

按[跨文件复核步骤](../guides/agent.md#1732-复核跨文件数学依赖)检查声明和程序两层失效。旧版回执仅归原修订。

## 186. 共享批次失败隔离

[前版清单](../../tests/p7/p7-math.lock.json)标识为 `8291f86ff036aad4001d85fe877368b4f774884d38cda4dbba8e47e6e9832fae`。[差异表](../../tests/p7/engineering.json)的 `math` 项登记公开命令、共享证明分组、会话计费、同版测试及交接入口的变化。保护项仍为 1159 项。`core/`、`formal/`、`frontends/` 和 Lean 数学库保持原样。

```sh
export ORPROOF_BASELINE=f19815e9545c1674bbd98fe68f5d7e8e8c45b52839f2dd1bbaedb1f7faf9e60c
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_isolation tests.test_p7_math_modules tests.test_p7_layout tests.test_p7_relocation
```

按[成本对照步骤](../guides/agent.md#1733-复核共享批次失败隔离)重建三组输入。前版回执与汇总摘要仅归原候选。

## 187. 连续修订会话

[前版清单](../../tests/p7/p7-isolation.lock.json)标识为 `f19815e9545c1674bbd98fe68f5d7e8e8c45b52839f2dd1bbaedb1f7faf9e60c`。[差异表](../../tests/p7/engineering.json)的 `isolation` 项记录[连续修订会话](../../orproof/revisions.py)、公开命令、历史重建、共享模块核验调度及清单变化。保护项共 1160 项。`core/`、`formal/`、`frontends/` 和 Lean 数学库保持原样。

```sh
export ORPROOF_BASELINE=c314abae6c6fff95d21205ef6e646f8bc46e6dc1821fb3053739bdc34cd15b0c
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_revisions tests.test_p7_isolation tests.test_p7_layout tests.test_p7_relocation
```

按[连续修订复核](../guides/agent.md#1734-复核连续修订会话)重建证据。旧版回执不为新候选授权。进程间仅重放输入和比对回执，不传递编译缓存。

## 188. 参数化对象与证明构造

[前版清单](../../tests/p7/p7-revisions.lock.json)标识为 `c314abae6c6fff95d21205ef6e646f8bc46e6dc1821fb3053739bdc34cd15b0c`。[差异表](../../tests/p7/engineering.json)的 `revisions` 项记录[证明构造翻译](../../orproof/construction.py)、数学模块、契约引用、研究输入及清单变化。保护项共 1161 项。`core/`、`formal/`、`frontends/` 和 `library/` 保持原样。

```sh
export ORPROOF_BASELINE=0cf74a973a59c8dd4d9d40546c71ed4685468b1670a90aa26f6cf96a2b62a417
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_construction tests.test_p7_layout tests.test_p7_relocation
```

按[程序契约复核](../guides/agent.md#1735-复核自定义定理和程序契约)生成新证据。改变导入定理后不得沿用旧版回执。

## 189. 对象状态与结构归纳

本节仅供旧版重放。当前环境请使用[清单 207](#207-公开材料与连续下界)。

[前版清单](../../tests/p7/p7-construction.lock.json)标识为 `0cf74a973a59c8dd4d9d40546c71ed4685468b1670a90aa26f6cf96a2b62a417`。[差异表](../../tests/p7/engineering.json)的 `construction` 项记录对象状态翻译、证明步骤、执行命令、组合契约、反馈和回归清单变化。保护项共 1161 项。`core/`、`formal/`、`frontends/` 和 `library/` 未改动。

```sh
export ORPROOF_BASELINE=22631794b136693eaaf4df8e566bf8e46669d8126d03ec9a4055c787d7355931
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_object_state tests.test_p7_layout tests.test_p7_relocation
```

按[对象状态复核](../guides/agent.md#1736-复核对象状态与执行对应)重建执行与证明模块。前版回执只用于前版。

## 190. 外部对象与结构化输出

[前版清单](../../tests/p7/p7-objects.lock.json)标识为 `22631794b136693eaaf4df8e566bf8e46669d8126d03ec9a4055c787d7355931`。[迁移差异](../../tests/p7/engineering.json)的 `objects` 项覆盖外部对象编解码、声明、命令、执行核验、档案登记和测试计划。保护项共 1162 项。数学核验器未改动。

```bash
export ORPROOF_BASELINE=99828853adfdb9551fab61359111b7f4aefcbad6d1ea7c69079f393ed58cd449
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_external_objects tests.test_p7_object_state tests.test_p7_layout tests.test_p7_relocation
```

按[外部对象复核](../guides/agent.md#1737-外部对象与结构化输出)核验正例、旧回执与伪造结果。

## 191. 对象条件分支与列表循环

[前版清单](../../tests/p7/p7-object-branches.lock.json)标识为 `99828853adfdb9551fab61359111b7f4aefcbad6d1ea7c69079f393ed58cd449`。[迁移差异](../../tests/p7/engineering.json)中 `object-branches` 仅涉及通用条件表达式与证明分支翻译、档案登记和回归清单。保护项共 1162 项。

```bash
export ORPROOF_BASELINE=61d335e8cb6e5b59b2eeb785929db095cb9136f886030fd06ef53ec77c72341e
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_dispatch tests.test_p7_layout tests.test_p7_relocation
```

按[整单发货复核](../guides/agent.md#1738-对象条件分支与列表循环)检查条件边界和完整状态。

## 192. 对象状态与动态求解

[前版清单](../../tests/p7/p7-solver-fold.lock.json)标识为 `61d335e8cb6e5b59b2eeb785929db095cb9136f886030fd06ef53ec77c72341e`。本版保护 1163 项。[差异表](../../tests/p7/engineering.json)的 `solver-fold` 记录声明翻译、执行与重放、求解折叠、测试计划及档案登记。复用已有整数求解接口和 Lean 证书核验，数学核验器未变。

```bash
export ORPROOF_BASELINE=a3575e204dd2917eb10b0ad74a657db404190e947675b3292eb3b5ae47433ac7
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_solve_fold tests.test_p7_layout tests.test_p7_relocation
```

按[动态拆单](../guides/agent.md#1739-核对动态拆单与状态更新)分别核对请求、证书和每一步状态。

## 193. 函数参数与限容选择

[前版清单](../../tests/p7/p7-selection.lock.json)标识为 `a3575e204dd2917eb10b0ad74a657db404190e947675b3292eb3b5ae47433ac7`。本版保护 1163 项。[差异表](../../tests/p7/engineering.json)的 `selection` 记录函数名引用、交接索引、归档登记和测试计划。新增[限容选择](../guides/agent.md#1740-查找与限容入栈)只用已有对象和列表构造。

```bash
export ORPROOF_BASELINE=462164372ae6215deec30f21490016f22162fbff375cdcfa7a785d1fbb13e807
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_selection tests.test_p7_layout tests.test_p7_relocation
```

## 194. 递归类型与显式栈

[前版清单](../../tests/p7/p7-recursive.lock.json)标识为 `462164372ae6215deec30f21490016f22162fbff375cdcfa7a785d1fbb13e807`。本版保护 1163 项。[差异表](../../tests/p7/engineering.json)的 `recursive` 记录声明、名称解析、复用限制、归档登记和测试计划。含递归类型的模块重建整份声明，避免复用旧构造子。

```bash
export ORPROOF_BASELINE=5da2de6563acea0159dc074ae02b3e252a6418866fc473b7ec130504e46c5666
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_recursive tests.test_p7_layout tests.test_p7_relocation
```

## 195. 结构折叠对应

[前版清单](../../tests/p7/p7-fold-agreement.lock.json)标识为 `5da2de6563acea0159dc074ae02b3e252a6418866fc473b7ec130504e46c5666`。[差异表](../../tests/p7/engineering.json)的 `fold-agreement` 记录折叠定理生成、核验、失败位置、归档登记和测试计划。保护 1163 项。

```bash
export ORPROOF_BASELINE=ab17edc84f8d797ef8241ea69e97398cfa2bd4d73ec1492bd6bdbb1fd3af0e8d
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_fold_agreement tests.test_p7_recursive
```

## 196. 跨平台执行与原始字节

[前版清单](../../tests/p7/p7-portable-execution.lock.json)标识为 `ab17edc84f8d797ef8241ea69e97398cfa2bd4d73ec1492bd6bdbb1fd3af0e8d`。[差异表](../../tests/p7/engineering.json)的 `portable-execution` 记录证明文件写入、Windows 脚本启动和归档登记。保护 1163 项。测试分别检查导入文件字节、求解预算、证书重放和证明提交字节。

```bash
export ORPROOF_BASELINE=69e561bb5bd67f7e7e8e653a85c955227babf13bf1778399a71bbf0dc90f4eb2
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_g456.Composition.test_diamond_and_standalone tests.test_p7_integer.IntegerBlocks.test_external_adapter_and_budget tests.test_p7_isolation.Isolation.test_same_revision_cost_and_branch
```

## 197. 标量调用与对象对照

[前版清单](../../tests/p7/p7-scalar-call.lock.json)标识为 `69e561bb5bd67f7e7e8e653a85c955227babf13bf1778399a71bbf0dc90f4eb2`。[差异表](../../tests/p7/engineering.json)的 `scalar-call` 记录证明后端选择、归档登记和测试计划。保护 1163 项。路径和循环后端都不支持的辅助调用交由组合后端核验。[运行对照](../guides/agent.md#1743-同一容量问题的两条执行路径)分别保留过程契约和对象更新的证据。

```bash
export ORPROOF_BASELINE=459f681a3fe1b3cc1906792363a7f76c6fb33d0c0310a5824e8e8f957a5f9e8b
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_scalar_call tests.test_p7_layout tests.test_p7_relocation
```

## 198. 逐条核对状态更新

[前版清单](../../tests/p7/p7-update-plan.lock.json)标识为 `459f681a3fe1b3cc1906792363a7f76c6fb33d0c0310a5824e8e8f957a5f9e8b`。[差异表](../../tests/p7/engineering.json)的 `update-plan` 记录状态更新列表、证明义务、失败位置、归档登记和测试计划。保护 1163 项。参见[逐条核对](../guides/agent.md#1744-定位被覆盖的写入)。

```bash
export ORPROOF_BASELINE=feb070f8c33aaed96a015a6153c9f17ee198f298ea567398347b70f33e35fbd2
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_update_plan tests.test_p7_object_state
```

## 199. 全称量词与固定费用变换

[前版清单](../../tests/p7/p7-universal-domain.lock.json)标识为 `feb070f8c33aaed96a015a6153c9f17ee198f298ea567398347b70f33e35fbd2`。[差异表](../../tests/p7/engineering.json)的 `universal-domain` 记录量词类型与作用域、归档登记和测试计划。保护 1163 项。参见[固定费用复核](../guides/agent.md#1745-核对固定费用与下界)。

```bash
export ORPROOF_BASELINE=c4b73abf967b655338a90554f7b3a7f560a62718240641a68f0197d3c1468827
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_universal_domain tests.test_p7_layout tests.test_p7_relocation
```

## 200. 合取拆分与路径证书

[前版清单](../../tests/p7/p7-conjunction.lock.json)标识为 `c4b73abf967b655338a90554f7b3a7f560a62718240641a68f0197d3c1468827`。[差异表](../../tests/p7/engineering.json)的 `conjunction` 记录局部合取拆分、归档登记和测试计划。保护 1163 项。参见[路径比较](../guides/agent.md#1746-核对整数取整和路径证书)。

```bash
export ORPROOF_BASELINE=ad00e80519718975082678be469928ec42c2cfbeadd4c1e5e72dc93ecafbd6ee
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_conjunction tests.test_p7_layout tests.test_p7_relocation
```

## 201. 匿名函数与析取分类

[前版清单](../../tests/p7/p7-abstraction.lock.json)标识为 `ad00e80519718975082678be469928ec42c2cfbeadd4c1e5e72dc93ecafbd6ee`。[差异表](../../tests/p7/engineering.json)的 `abstraction` 记录函数构造、局部析取证明、归档登记和测试计划。保护 1163 项。参见[搜索与排程](../guides/agent.md#1747-复核剪枝与动态规划)。

```bash
export ORPROOF_BASELINE=cabd22f316b42a393c942e74d4f4f7285e00005d22de796f84f9190db5bae0e1
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_abstraction tests.test_p7_layout tests.test_p7_relocation
```

## 202. 评估登记与分组重放

[前版清单](../../tests/p7/p7-cohort.lock.json)标识为 `cabd22f316b42a393c942e74d4f4f7285e00005d22de796f84f9190db5bae0e1`。[差异表](../../tests/p7/engineering.json)的 `cohort` 记录登记工具、命令入口、归档登记和测试计划。新增一个受保护模块，合计 1164 项。参见[分组重放](../guides/agent.md#1749-登记候选与核对分组回执)。

```bash
export ORPROOF_BASELINE=c77cebc400e15f82aab2f2e83bd44eee2d7f16e93086c68f534dfe2fc3201135
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_cohort tests.test_p7_layout tests.test_p7_relocation
```

## 203. 公开题重合检查与执行异常

[前版清单](../../tests/p7/p7-screening.lock.json)标识为 `c77cebc400e15f82aab2f2e83bd44eee2d7f16e93086c68f534dfe2fc3201135`。[差异表](../../tests/p7/engineering.json)的 `screening` 只变更[评估工具](../../orproof/cohort.py)和归档登记。保护范围仍为 1164 项。参见[复核说明](../guides/agent.md#1750-复核公开题与执行异常)。

```bash
export ORPROOF_BASELINE=4e1c56a98ab63134d5b329e294de9a7a9c818b6df71e433f1a02c460b46f3544
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_cohort tests.test_p7_layout tests.test_p7_relocation
```

## 204. 更新目标的源码定位

[前版清单](../../tests/p7/p7-update-sites.lock.json)标识为 `4e1c56a98ab63134d5b329e294de9a7a9c818b6df71e433f1a02c460b46f3544`。[差异表](../../tests/p7/engineering.json)的 `update-sites` 只变更[反馈](../../orproof/feedback.py)和归档登记。保护范围仍为 1164 项。参见[复核说明](../guides/agent.md#1751-从最终状态定位到字段)。

```bash
export ORPROOF_BASELINE=0adc0d31195b4b4a5e62af4133f1f73fabe22657bd0a92457234467a98e42084
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_object_state tests.test_p7_update_plan tests.test_p7_layout tests.test_p7_relocation
```

## 205. 写入序列与输入越界

[前版清单](../../tests/p7/p7-action-trace.lock.json)标识为 `0adc0d31195b4b4a5e62af4133f1f73fabe22657bd0a92457234467a98e42084`。[差异表](../../tests/p7/engineering.json)的 `action-trace` 变更[分类](../../orproof/diagnosis.py)、[对象解码](../../orproof/objects.py)和归档登记。保护范围仍为 1164 项。参见[复核说明](../guides/agent.md#1752-核对每次写入和输入域)。

```bash
export ORPROOF_BASELINE=202b3db0c22338a26e955a371c00c8684b5f8151b9df12e5d8c7bca483d0d6b6
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_external_objects tests.test_p7_scalar_call tests.test_p7_layout tests.test_p7_relocation
```

## 206. 测试数据库连接释放

[前版清单](../../tests/p7/p7-sqlite-close.lock.json)标识为 `202b3db0c22338a26e955a371c00c8684b5f8151b9df12e5d8c7bca483d0d6b6`。[差异表](../../tests/p7/engineering.json)的 `sqlite-close` 只变更九个测试文件和归档登记。事务上下文退出后显式关闭连接，保留账本篡改、回滚和重复提交测试。保护范围仍为 1164 项。按[基准说明](../guides/maintenance.md#31-重跑整理阶段的定向回归)准备数据。

```bash
export ORPROOF_BASELINE=8e0da968a3f078019493bffba3afed57a8dd806ba12c995e8150f4c3df481597
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_branch_agent tests.test_p7_miplib tests.test_p7_layout tests.test_p7_relocation
```

## 207. 公开材料与连续下界

[前版清单](../../tests/p7/p7-public-materials.lock.json)标识为 `8e0da968a3f078019493bffba3afed57a8dd806ba12c995e8150f4c3df481597`。[差异表](../../tests/p7/engineering.json)的 `public-materials` 变更[材料登记入口](../../benchmarks/miplib/llm4mip.py)、稀疏读取器和归档登记，保护范围增至 1165 项。按[公开材料说明](../guides/agent.md#1753-同答案反例与八题材料登记)准备样本。

```bash
export ORPROOF_BASELINE=63fe3036a52b6ab6a9d2c54361840d54cbbbd0c58e7c198cc1c2a09142b7304a
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_public_materials tests.test_p7_universal_domain tests.test_p7_layout tests.test_p7_relocation
```

## 208. 公开研究候选版

保留[前版清单](../../tests/p7/p7-release-alpha.lock.json) `63fe3036a52b6ab6a9d2c54361840d54cbbbd0c58e7c198cc1c2a09142b7304a`。[差异表](../../tests/p7/engineering.json)的 `release-alpha` 登记双语入口、贡献与安全说明、许可、引用、版本说明、论文目录、交接规则、工作流及归档登记。保护范围为 1197 项。按[主线交接](../guides/handoff.md)准备环境，在干净副本重验。

```bash
export ORPROOF_BASELINE=182157c397483caedb29a36d0097427b2dd413cb3fe87dd347d863d75b0144ef
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_p7_experiment
```

## 209. 双语首页与图表

[前版清单](../../tests/p7/p7-readme-visuals.lock.json)为 `182157c397483caedb29a36d0097427b2dd413cb3fe87dd347d863d75b0144ef`。[差异表](../../tests/p7/engineering.json)的 `readme-visuals` 登记两份首页、六份 SVG 和归档登记。保护范围为 1203 项。统计值来自[首次运行实验](../../tests/test_p7_experiment.py)，原始网格及判定规则不变。

```bash
export ORPROOF_BASELINE=900f4d138ba068ece4709b771cf3fbf1a0e1c8654d4773ed23169721ee9774ad
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_experiment tests.test_p7_layout tests.test_p7_relocation
```

## 210. 分支归档与历史重放

[前版清单](../../tests/p7/p7-branch-archive.lock.json)为 `900f4d138ba068ece4709b771cf3fbf1a0e1c8654d4773ed23169721ee9774ad`。[差异表](../../tests/p7/engineering.json)的 `branch-archive` 只更新交接规则与归档登记，保护范围仍为 1203 项。

```bash
export ORPROOF_BASELINE=65f3d45c01d996d49b6414557c7fc58e9d67631901e8594a51c6a41b6579a3c1
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_traceability tests.test_preflight
```

### 210.1 历史定位

Table 210-1-1. 归档前的远端分支、提交与保留标签。

| 历史分支 | 提交 | 标签 |
| --- | --- | --- |
| `codex/alpha-first-run` | `567f4eb` | `v0.2.0-alpha` |
| `codex/m2-symbolic-folds` | `43be1c1` | `archive/m2-symbolic-folds` |
| `codex/m4-transfer` | `b836cad` | `archive/m4-transfer` |
| `codex/m416-composition` | `021f6ed` | `archive/m416-composition` |
| `codex/m416-paper` | `970aa73` | `archive/m416-paper` |
| `codex/portable-handoff` | `c142bb1` | `handoff/windows-c142bb1` |
| `fix/m1-agent-privacy` | `69fb53a` | `m1/agent-69fb53a` |
| `fix/m1-branch-client` | `bcee359` | `m1/candidate-bcee359` |
| `fix/m1-task-diagnostics` | `495e294` | `m1/task-495e294` |
| `review/m1-495e294` | `8b0c53f` | `m1/review-8b0c53f` |
| `review/m1-69fb53a` | `7248b0f` | `m1/review-7248b0f` |
| `review/m1-9ab37ba` | `32f5dc2` | `m1/review-32f5dc2` |
| `review/m1-bcee359` | `b143f19` | `m1/review-b143f19` |

论文分支拥有独立历史。主线保留相同的论文目录和研究材料。M4.16 开发分支的远端标签指向交接时的远端提交，后续本地提交至 `ab91fe4` 均在主线历史内。若需重建某条分支，按[交接步骤](../guides/handoff.md#1-接手结论)取回标签，在新分支中从对应标签开始。

## 211. 首页标志与研究流程图

[前版清单](../../tests/p7/p7-brand.lock.json)为 `65f3d45c01d996d49b6414557c7fc58e9d67631901e8594a51c6a41b6579a3c1`。[差异表](../../tests/p7/engineering.json)的 `brand` 登记独立标志、横幅、两种语言的流程图和归档记录。保护范围仍为 1203 项。实验数据与数学核验规则不变。

```bash
export ORPROOF_BASELINE=9066d8a70dbf311630262042f7660ed9c96a3da463a66cf5072e6a33de81e193
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_experiment tests.test_p7_layout tests.test_p7_relocation tests.test_traceability tests.test_preflight
```

## 212. 浅蓝渐变与文字对比度

[前版清单](../../tests/p7/p7-brand-light.lock.json)为 `9066d8a70dbf311630262042f7660ed9c96a3da463a66cf5072e6a33de81e193`。[差异表](../../tests/p7/engineering.json)的 `brand-light` 更新四份 SVG 的背景、文字颜色及归档登记。保护范围仍为 1203 项。

```bash
export ORPROOF_BASELINE=e5c7053a5953d8441c244060a44a35eef5f0b1f6fc2c9a73f5f26ed000cb57a9
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_experiment tests.test_p7_layout tests.test_p7_relocation tests.test_traceability tests.test_preflight
```

## 213. 订单分配流程演示

[前版清单](../../tests/p7/p7-order-animation.lock.json)为 `e5c7053a5953d8441c244060a44a35eef5f0b1f6fc2c9a73f5f26ed000cb57a9`。[差异表](../../tests/p7/engineering.json)的 `order-animation` 登记双语首页、两份 GIF 和归档记录。保护范围为 1205 项。按[首次运行指南](../guides/quickstart.md)准备环境，在干净副本核验。

```bash
export ORPROOF_BASELINE=76e0fd8193ca43c2d304b1eb2bebbcb59ce90bad00579003f76652871123d743
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m frontends.experiment --case 13 5
python -B -m frontends.experiment --case 1 1
python -B -m frontends.compose examples/p7/assembly/match-task.json --program examples/p7/assembly/match.orp --prove "$ORPROOF_BASELINE"
```

## 214. 浅色首页与流程动画

[前版清单](../../tests/p7/p7-workflow-light.lock.json)为 `76e0fd8193ca43c2d304b1eb2bebbcb59ce90bad00579003f76652871123d743`。[差异表](../../tests/p7/engineering.json)的 `workflow-light` 登记双语首页、四份 SVG、两份 GIF 和归档记录。保护范围为 1205 项。流程演示以相同程序开始，先运行样例，再加入核验、反馈与修订。

```bash
export ORPROOF_BASELINE=c3526936624bff6fb1dbf92e13e29e3644f17e492b56c9b6cd08bc76b7152cfd
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m frontends.experiment --case 13 5
python -B -m frontends.experiment --case 1 1
python -B -m frontends.compose examples/p7/assembly/match-task.json --program examples/p7/assembly/match.orp --prove "$ORPROOF_BASELINE"
```

## 215. 公开整数规划证据

[前版清单](../../tests/p7/p7-assignment-evidence.lock.json)为 `c3526936624bff6fb1dbf92e13e29e3644f17e492b56c9b6cd08bc76b7152cfd`。[差异表](../../tests/p7/engineering.json)的 `assignment-evidence` 登记双语首页、冲突图和归档记录，保护范围为 1206 项。扩展区中的[公开演示](../guides/agent.md#1756-从四色解到下界证明)另行固定输入及证明源码。公开实例不计入独立验收。

```bash
export ORPROOF_BASELINE=69027d548079b5cf4d8f7855151bc1df585dcaecbf350e073e05aefeb17f2920
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_assignment_demo
```

## 216. 流程动画节奏

[前版清单](../../tests/p7/p7-smooth-flow.lock.json)为 `69027d548079b5cf4d8f7855151bc1df585dcaecbf350e073e05aefeb17f2920`。[差异表](../../tests/p7/engineering.json)的 `smooth-flow` 登记双语流程动图与归档记录，保护范围为 1206 项。订单程序、样例和证明不变。

```bash
export ORPROOF_BASELINE=59d71a6dc976ed89d7165b72b0d14a21dfcc00f2aa49c1f964d9285af18560b5
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_relocation
```

## 217. 排班整数下界

[前版清单](../../tests/p7/p7-nurse-bound.lock.json)为 `59d71a6dc976ed89d7165b72b0d14a21dfcc00f2aa49c1f964d9285af18560b5`。[差异表](../../tests/p7/engineering.json)的 `nurse-bound` 登记双语首页和归档记录，保护范围为 1206 项。扩展区的[排班案例](../guides/agent.md#1757-复核排班题的整数下界)另行固定权重和原始数据摘要。

```bash
export ORPROOF_BASELINE=00c8675a26aedd5f410ba983a8fa4a1a33805834cfc57a70b35445d1bb310dda
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_assignment_demo
```

## 218. 原文与稀疏证书

[前版清单](../../tests/p7/p7-sparse-bytes.lock.json)为 `00c8675a26aedd5f410ba983a8fa4a1a33805834cfc57a70b35445d1bb310dda`。差异表的 `sparse-bytes` 登记四个通用入口、双语首页与归档记录。此版本的预检拒绝未分类的 `RawMps.lean`，不作为当前通过版本。清单摘要为 `777310f4368b15014e196a825c595a25c5b52852f8efeea65c78368fd34a1fc7`。

## 219. 稀疏证明登记

[前版清单](../../tests/p7/p7-raw-mps-topic.lock.json)保存清单 218。[差异表](../../tests/p7/engineering.json)的 `raw-mps-topic` 补登记原文解码器的主题和归档记录，保护范围为 1210 项。扩展区证明源码仍需独立核对。使用[原文证明](../guides/agent.md#1758-从原始字节证明最优性)和[稀疏证明](../guides/agent.md#1759-用稀疏证书复核整数界)重放。

```bash
export ORPROOF_BASELINE=8873d0b9c34a240ce1c7e44ed51d605fb4d3f475ae81b0036afee306cdf60b67
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_mps_optimal tests.test_p7_sparse_bytes tests.test_p7_packing
```

## 220. 分块证明

[前版清单](../../tests/p7/p7-block-proof.lock.json)保留清单 219，摘要为 `8873d0b9c34a240ce1c7e44ed51d605fb4d3f475ae81b0036afee306cdf60b67`。[差异表](../../tests/p7/engineering.json)的 `block-proof` 登记分块、分支和搜索三个 Python 模块与归档登记表。保护范围为 1213 项。[重放方法](../guides/agent.md#1760-重放分块证明与整数分支)列出扩展区的证明源码和试验。复核扩展时还需核对 Git 版本和生成的 Lean 程序。

```bash
export ORPROOF_BASELINE=141c8eeaa52d52360b904bb7533208de8277013bf47f84b402a6aabd9a5beff9
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_blocks tests.test_p7_branch_bytes tests.test_p7_path_family tests.test_p7_branch_search tests.test_p7_sparse_bytes
```

## 221. 稀疏解析与派生割

[前版清单](../../tests/p7/p7-sparse-stages.lock.json)保存清单 220，摘要为 `141c8eeaa52d52360b904bb7533208de8277013bf47f84b402a6aabd9a5beff9`。[差异表](../../tests/p7/engineering.json)的 `sparse-stages` 登记分块入口及归档表的变化。保护范围仍为 1213 项。扩展区的 Lean 源码、检查点和生成程序结合提交号与[分段重放记录](../guides/agent.md#1762-核对原文检查点与派生割)核对。

```bash
export ORPROOF_BASELINE=32b560b9ab28dc0c73baca01b293e9498817e1e20bec5feae44a853ff1f9d0ce
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_sparse_stages
python -B -m unittest -v tests.test_p7_blocks tests.test_p7_sparse_bytes
python -B -m unittest -v tests.test_p7_mps_optimal tests.test_p7_branch_bytes tests.test_p7_branch_search
```

## 222. 位掩码下界与原行对应

[前版清单](../../tests/p7/p7-packed-projection.lock.json)保存清单 221，摘要为 `32b560b9ab28dc0c73baca01b293e9498817e1e20bec5feae44a853ff1f9d0ce`。[差异表](../../tests/p7/engineering.json)的 `packed-projection` 记录了新增下界入口、分块入口和归档表。受保护文件共 1214 项。扩展区的解析器、位运算和原行对应定理须另按提交号、生成模块的摘要和[重放流程](../guides/agent.md#1763-核对位掩码下界与原行对应)核对。

```bash
export ORPROOF_BASELINE=f917a65905e14c451516130aee9afae40a5d68b5c7f882780c04e2a980a0e492
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_sparse_packed
python -B -m unittest -v tests.test_p7_sparse_stages tests.test_p7_blocks
python -B -m unittest -v tests.test_p7_sparse_bytes tests.test_p7_mps_optimal tests.test_p7_packing tests.test_p7_branch_bytes tests.test_p7_branch_search
```

## 223. 完整行索引与联合证明

[前版清单](../../tests/p7/p7-signed-frame.lock.json)保存清单 222，摘要为 `f917a65905e14c451516130aee9afae40a5d68b5c7f882780c04e2a980a0e492`。[差异表](../../tests/p7/engineering.json)的 `signed-frame` 记录新增的联合入口、分块入口、位掩码入口及归档表。受保护文件共 1215 项。扩展区的 Lean 定理须结合提交号、模块源码和[联合重放步骤](../guides/agent.md#1764-在同一模型上核对候选与下界)核对。

```bash
export ORPROOF_BASELINE=e575fc9a5857be56dab0d1d855ae20b9a80c851d2940f26db35134bfa6292722
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_sparse_frame
python -B -m unittest -v tests.test_p7_sparse_stages tests.test_p7_blocks
python -B -m unittest -v tests.test_p7_sparse_packed tests.test_p7_sparse_bytes
python -B -m unittest -v tests.test_p7_mps_optimal tests.test_p7_packing tests.test_p7_branch_bytes tests.test_p7_branch_search
```

## 224. 分块证明索引长度

[前版清单](../../tests/p7/p7-frame-spans.lock.json)保留清单 223，摘要为 `e575fc9a5857be56dab0d1d855ae20b9a80c851d2940f26db35134bfa6292722`。在真实排班题上，一次性核验所有分割位置触及单模块 120 秒上限。[差异表](../../tests/p7/engineering.json)的 `frame-spans` 只调整联合入口和归档表。各块分别证明所覆盖的行数，合并时核对分割位置与左子树行数相等。受保护文件仍为 1215 项。复验细节见[联合重放](../guides/agent.md#1764-在同一模型上核对候选与下界)。

```bash
export ORPROOF_BASELINE=3939d263af5fb6ea1b9a39a9b321d7843e394535ca499fb102bd45ad7cef4299
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_sparse_frame
python -B -m unittest -v tests.test_p7_sparse_stages tests.test_p7_blocks
python -B -m unittest -v tests.test_p7_sparse_packed tests.test_p7_sparse_bytes
python -B -m unittest -v tests.test_p7_mps_optimal tests.test_p7_packing tests.test_p7_branch_bytes tests.test_p7_branch_search
```

## 225. 流式解析与分块核验

[前版清单](../../tests/p7/p7-stream-scan.lock.json)保留清单 224，摘要为 `3939d263af5fb6ea1b9a39a9b321d7843e394535ca499fb102bd45ad7cef4299`。[差异表](../../tests/p7/engineering.json)的 `stream-scan` 更新联合入口和归档表。受保护文件共 1215 项。[流式重放](../guides/agent.md#1765-核对流式解析)新增按片段证明解析状态转移的模式，默认运行时路径改用二进制分块读取。沿用原始字节解码的定义和完整行对应条件。核对[本轮记录](../development-status.md#151-m417-流式解析与分块核验)时使用以下命令。

```bash
export ORPROOF_BASELINE=6d27f92e988032c17616d5d1afa6f1eea290367d8df8b9520ce8076544a5f7ca
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_sparse_frame
python -B -m unittest -v tests.test_p7_sparse_stages tests.test_p7_blocks
python -B -m unittest -v tests.test_p7_sparse_packed tests.test_p7_sparse_bytes
python -B -m unittest -v tests.test_p7_mps_optimal tests.test_p7_packing tests.test_p7_branch_bytes tests.test_p7_branch_search
```

## 226. 分批核验稀疏矩阵与列

[前版清单](../../tests/p7/p7-stream-windows.lock.json)保留清单 225，摘要为 `6d27f92e988032c17616d5d1afa6f1eea290367d8df8b9520ce8076544a5f7ca`。[差异表](../../tests/p7/engineering.json)的 `stream-windows` 更新联合入口和归档表。受保护文件共 1215 项。保留每个字节片段的独立核验，减少跨批次保留的解析状态。稀疏矩阵、变量域和目标系数按列核对。按[复验步骤](../guides/agent.md#1766-分批核对矩阵与目标系数)和[本轮记录](../development-status.md#152-m417-分批核验稀疏矩阵与列)核对证据。

```bash
export ORPROOF_BASELINE=49e9532452a563cedce4b7b6357850c342972ccd7dab52bd65fe99d7cf757792
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_sparse_frame
python -B -m unittest -v tests.test_p7_sparse_stages tests.test_p7_blocks
python -B -m unittest -v tests.test_p7_sparse_packed tests.test_p7_sparse_bytes
python -B -m unittest -v tests.test_p7_mps_optimal tests.test_p7_packing tests.test_p7_branch_bytes tests.test_p7_branch_search
```

## 227. 分批构造变量与约束行

[前版清单](../../tests/p7/p7-stream-assembly.lock.json)保留清单 226，摘要为 `49e9532452a563cedce4b7b6357850c342972ccd7dab52bd65fe99d7cf757792`。[差异表](../../tests/p7/engineering.json)的 `stream-assembly` 更新联合入口和归档表。受保护文件共 1215 项。[组装定理](../../library/p7/SparseAssembly.lean)核对变量、列名与展开后的约束行，保留原始解码器的定义。按[复验步骤](../guides/agent.md#1767-核对变量布局与约束行)和[本轮记录](../development-status.md#153-m417-分批构造变量与约束行)核对证据。

```bash
export ORPROOF_BASELINE=21b7b7f11e82347f5a113bbe3905aed4891e368e10decbde32818bc8b2605a19
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_sparse_frame
python -B -m unittest -v tests.test_p7_sparse_stages tests.test_p7_blocks
python -B -m unittest -v tests.test_p7_sparse_packed tests.test_p7_sparse_bytes
python -B -m unittest -v tests.test_p7_mps_optimal tests.test_p7_packing tests.test_p7_branch_bytes tests.test_p7_branch_search
```

## 228. 二元变量界

[前版清单](../../tests/p7/p7-binary-bounds.lock.json)保留清单 227，摘要为 `21b7b7f11e82347f5a113bbe3905aed4891e368e10decbde32818bc8b2605a19`。[差异表](../../tests/p7/engineering.json)的 `binary-bounds` 更新 Python 候选生成器和归档表，受保护文件共 1215 项。允许三字段 `BV` 声明，拒绝额外数值、重复或冲突的上下界。未变更 Lean 解码器和证明规则。按[复验步骤](../guides/agent.md#1767-核对变量布局与约束行)和[本轮记录](../development-status.md#153-m417-分批构造变量与约束行)核对两次提交各自的验证范围。

```bash
export ORPROOF_BASELINE=ae2fb5a81b9a96d7f653c84d240aba573fcb2ac40380467d43503980a0d1dc10
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_packing tests.test_p7_sparse_frame.Frame.test_binary_bounds_and_mixed_rows
```

## 229. 半整数割与变量域核验

[前版清单](../../tests/p7/p7-rounding.lock.json)保留清单 228，标识为 `ae2fb5a81b9a96d7f653c84d240aba573fcb2ac40380467d43503980a0d1dc10`。[差异表](../../tests/p7/engineering.json)的 `rounding` 新增半整数割重放入口并更新归档索引，共 1216 项受保护文件。Lean 扩展、实验工具和测试另按实际版本复核。见[半整数割重放](../guides/agent.md#1768-核对半整数割和首次换列)。

```bash
export ORPROOF_BASELINE=0d501f79559dc71812aea534fb34bf2a8e51b0cd5f11540a2c0c7ee8d944a1f9
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_half_integral tests.test_p7_packing
python -B -m unittest -v tests.test_p7_sparse_frame.Frame.test_column_windows tests.test_p7_sparse_frame.Frame.test_stream tests.test_p7_sparse_frame.Frame.test_prefix_scope
```

## 230. 联合证据重放

[前版清单](../../tests/p7/p7-half-search.lock.json)保留清单 229，标识为 `0d501f79559dc71812aea534fb34bf2a8e51b0cd5f11540a2c0c7ee8d944a1f9`。[差异表](../../tests/p7/engineering.json)的 `half-search` 将搜索、证明和联合证据重放纳入正式入口。流式证明使用内核定义相等性检查游标转移。中英文首页和归档索引同步更新，共 1219 项受保护文件。历史实验命令转到新入口，原版回执仍按原版本复核。见[联合重放步骤](../guides/agent.md#1768-核对半整数割和首次换列)。

```bash
export ORPROOF_BASELINE=28832d2f455308a2539e86d8f2cd8de8ccd58947455e0b76e04a5051354e7d10
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_half_replay tests.test_p7_half_integral
python -B -m unittest -v tests.test_p7_sparse_frame.Frame.test_stream tests.test_p7_sparse_frame.Frame.test_stream_rejects_substitution
```

## 231. 历史解释器与回归

[前版清单](../../tests/p7/p7-jsp-runtime.lock.json)保留清单 230，标识为 `28832d2f455308a2539e86d8f2cd8de8ccd58947455e0b76e04a5051354e7d10`。[差异表](../../tests/p7/engineering.json)的 `jsp-runtime` 只更新分模块回归入口和归档索引，共 1219 项受保护文件。复核时保持主解释器的测试发现清单。历史调度模块可指定原版 Python，执行前后检查完整版本和可执行文件摘要。其他模块仍使用主解释器。见[回归步骤](../guides/commands.md#11-在新电脑恢复工作区)。

```bash
export ORPROOF_BASELINE=f42a98a6d7d315abd704df997763da3f50c3a4d89fc6a46b3ca1bcd78d54321f
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_jsp_runner tests.test_traceability
python -B -m unittest -v tests.test_p7_packed_split tests.test_p7_m4_challenge.Protocol tests.test_p7_u1012.Controls.test_interrupted
```

## 232. 互补分支决策重放

[前版清单](../../tests/p7/p7-split-search.lock.json)保留清单 231，标识为 `f42a98a6d7d315abd704df997763da3f50c3a4d89fc6a46b3ca1bcd78d54321f`。[差异表](../../tests/p7/engineering.json)的 `split-search` 新增两个受保护的 Python 模块并更新归档索引，共 1221 项。旧命令委托给正式入口。清单 231 生成的轨迹未保存完整的松弛观测，复核旧证书仍使用原修订。新回执见[互补整数分支](../guides/agent.md#1769-复核互补整数分支)。

```bash
export ORPROOF_BASELINE=9af46554d38d6fb6cbf18680eacc8a1263275e6fb4cedb2be5b25f05a3890c11
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest -v tests.test_p7_layout tests.test_p7_relocation tests.test_p7_packed_split
python -B -S -m unittest -v tests.test_p7_split_replay
```

## 233. 整向量赋值

[前版清单](../../tests/p7/p7-stack-copy.lock.json)保留清单 232，标识为 `9af46554d38d6fb6cbf18680eacc8a1263275e6fb4cedb2be5b25f05a3890c11`。[语义差异表](../../tests/p7/semantic.json)的 `stack-copy` 修改 Lean 栈机、Python 编码器、历史回溯入口和归档索引。受保护项仍为 1221 项。该变更单列，既有工程迁移仍禁止改动证明后端。核验见[向量赋值与局部问题](../guides/agent.md#17620-对齐局部问题并重放向量赋值)。

```bash
export ORPROOF_BASELINE=6ee2f349a0820626426a0bbad463727e9b4cf6517d0026042e0364b4cb7554a3
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_p7_stack_copy
```

## 234. 研发方案与文档入口

[前版清单](../../tests/p7/p7-research-guide.lock.json)保留提交 `f7bc07d` 的清单 233，标识为 `6ee2f349a0820626426a0bbad463727e9b4cf6517d0026042e0364b4cb7554a3`。[工程差异表](../../tests/p7/engineering.json)的 `research-guide` 仅变更受保护的中英文 README 与归档索引，仍为 1221 项。证明后端、研究协议和历史结果均未修改。新入口见[研发方案](../implementation-plan.md#118-五条研发线的实施与验收)和[能力台账](../development-status.md#174-通用能力缺口台账)。

```bash
export ORPROOF_BASELINE=1c9b23359f1586eee5e585a8e2febc0e39e53f1b77140c9117ad9d308bf7529c
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m checks.layout
python -B -m checks.trace --require-current
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_traceability tests.test_preflight tests.test_p7_stack_copy
```

## 235. 主分支的独立文档输入

主分支版本 [a76f3ea](https://github.com/plll4zzx/ORProof/commit/a76f3ea) 保留双语 README、配图、英文快速入门、安全说明、版本说明和论文说明。开发资料仍在本分支。主分支的[前版清单](https://github.com/plll4zzx/ORProof/blob/a76f3ea/tests/p7/p7-public-docs.lock.json)保存清单 234 的 1221 个受保护项。新清单保护 1213 项。后端证明与历史记录继续按原版本核对。

**普通使用。** 运行公开示例无需开发文档。源码预检和追踪从本机 Git 对象库读取固定提交 `21340dcca4dac7d7184763e0f059e84a288dad7a`，不跟随开发分支的最新提交。使用完整克隆，浅克隆和源码压缩包可能缺少该对象。以下命令在主分支的干净检出中运行。

```bash
export ORPROOF_BASELINE=4a9cf64995dc1d294c919dff43c6d388d8d5f144dd1fa0a271f2a90de2521801
python -B -m checks --expect "$ORPROOF_BASELINE"
python -B -m checks.trace --require-current
python -B -m unittest tests.test_p7_experiment
```

**测试输入。** 部分历史测试必须在实际文件上验证表格变异、错误来源和交付证据。只在一次性检出中执行下列命令，已有文件会被拒绝覆盖。六份复核输入仅供测试使用，不提交到主分支。CI 使用同一固定版本。

```bash
python -B -m checks.reference_docs --disposable-checkout
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_traceability tests.test_preflight
```
