# ORProof 相关工作与研究对照

> 写作日期：2026-12-20
>
> 范围：依据公开论文、项目说明和产品文档，比较优化建模、算法发现、证明核验和运行验证。本文没有独立复现这些项目的性能结果。文献中的预印本与项目说明按各自的证据范围使用。

## 1. 哪些能力已有先例

**已经有研究将算法发现和数学证明接在一起。** ORProof 需要进一步验证的是，同一套语义能否跨问题复用分析方法，能否把经核验的保证传回原始决策，并在业务条件变化后识别哪些结论仍可使用。

### 1.1 从数学保证寻找算法

Table 1-1-1. 分析和发现方法。不同项目核验的命题并不相同。

| 工作 | 已公开的方法 | ORProof 应独立检查的部分 |
| --- | --- | --- |
| LegoNE [R1] | 组合专家构件，通过实例化与抽象将最坏情况分析编译成有限优化 | 被遗忘的信息、轨迹覆盖、抽象界回传 |
| PEPit [R2] | 将一阶方法的性能估计问题表示为半正定规划 | 数值估计、精确证书和定理的区别 |
| AutoOPT [R3] | 数值设计算法，寻找解析公式与收敛证明，再经 Lean 检查 | 程序或公式与所证明陈述的对应，人工解释的贡献 |
| Lean-PEP [R4] | 核验证书及其与有限模型的对应，用参数化定理传递到算法轨迹 | 源数据、坐标、精确恢复策略及解析器信任边界 |
| Algorithmist [R5] | 多 Agent 协作提出算法、构造论证、实现并检查一致性 | 自然语言推理、人工评审、形式证明和实现细化分列 |
| Agentic Algorithm Design [R6] | 设计黑箱算法，提出势函数并用 Lean 核验期望运行时间界 | 预处理和内部计算是否计费，理论界对应哪种成本 |

LegoNE 的正式论文还报告了顶点覆盖 LP 舍入的两倍界分析 [R1]。因此 B03 是有明确先例的公开复现题。ORProof 还应比较原始对偶路线、处理零权边、核对完整程序的作用域，再用独立未见任务衡量通用性。

AutoOPT 的两项案例集中在一阶优化。作者说明研究者还要检查 Lean 陈述是否忠实反映论文结论 [R3]。Lean-PEP 将原始数值输入的恢复与 Lean 中的精确对象分开，明确保留解析器等外部依赖 [R4]。这两种做法支持分别记录原始要求、形式目标、定理与运行实现。

黑箱算法研究中出现过只计适应度查询而漏掉大量离线计算的情况 [R6]。R42 因此要求先声明算法能读什么、什么工作计费，再比较候选。在只承诺查询上界的任务中可以报告这一结果，但不能据此声称总运行时间得到改善。

### 1.2 从业务要求发现和核验模型

Table 1-2-1. 模型搜索、证明和执行的不同职责。

| 工作 | 可复用思想 | 在 ORProof 中的对照 |
| --- | --- | --- |
| CvxLean [R7] | 在 Lean 中表达优化问题和关系，规范化时生成证明 | 变换链、定义域、原解恢复 |
| FLARE [R8] | 对固定参数映射下的 MILP 重构构造可核验证书 | 模型与参数映射的忠实性独立核对 |
| FormuEvo [R9] | 在建模程序空间进行进化搜索，用求解反馈生成改写 | 速度用于排序，数学关系决定能回传什么 |
| ORPilot [R10] | 澄清业务意图、取得数据、构造参数和求解器无关表示 | 规则负责人、数据来源及解码后业务复核 |
| Optlib [R11] | 在 Lean 中形式化优化理论与算法性质 | 复用定理时核对前提与定义，单独记录具体实现 |
| SCIP 与 VIPR [R12] | 精确模式下可生成、补全和独立检查实例证书 | 当前模型与实例上的证据，保留预处理与恢复依赖 |
| Nextmv [R13] | 以基准与候选作并行影子测试 | 衡量运行差异，区分观测与实际发布 |
| Rattle [R14] | 将程序正确性与可执行实现的对应纳入验证范围 | 保留源程序、形式语义、执行细化和环境假设 |

FormuEvo 以测试实例的求解目标值等信息筛选模型 [R9]。FLARE 的证明依赖模型和指定参数映射得到忠实形式化。证明搜索失败无法判定重构无效，某个映射失败也不能排除其他映射 [R8]。B14 的同费异策、交期遗漏与资源桶错位分别检查偏好、可行性和映射。

## 2. 怎样做可比较的实验

### 2.1 固定目的与比较范围

Table 2-1-1. 可独立重放的研究问题。以下均为计划，未报告与外部系统的直接性能胜负。

| 任务 | 固定项 | 改变项 | 应交付的证据 |
| --- | --- | --- | --- |
| B01 双机调度 | 原始下界、输入域、离线权限 | 守卫、预处理、抽象精度 | 失败轨迹、上界、类下界及紧性 |
| B03 加权覆盖 | 原问题与两倍保证 | LP 舍入、原始对偶、选边策略 | 适用条件、两条证明路径、未闭合前提 |
| B14 两班排程 | 交期、锁定、字典序和可见快照 | 整数分配、费用流、松弛 | 映射、恢复、同费异策与过期方案 |
| 未见任务 | 冻结的核心、库、总预算 | 外部评估者选题和授权修改处 | 变更清单、复用的方法、新增引理及失败记录 |

### 2.2 研究主张的限制

1. 有同一输入、指标、预算、硬件和证据要求时，才做直接性能比较。没有运行外部项目时只能比较方法与接口。
2. 区分论文报告、作者仓库、独立复现和本项目证明。后续实际复现需要记录仓库提交、环境、许可条件、命令、超时和原始结果。
3. 每项结论关联原始任务版本。引用文献不能让证明目标自动通过。相关工作没有报告某种能力，也不能推出该能力不存在。
4. 复现题用于校准。方法是否可迁移由未见任务验证。学术创新性还应进一步检索同一问题、保证和计算模型下的既有结果。

设计接口见[算法分析](algorithm-analysis.md)、[研究方法](research-methods.md)与[开发计划](../implementation-plan.md)。

## 参考文献

[R1] Hanyu Li, Dongchen Li, Xiaotie Deng. *Discovering expert-level Nash equilibrium algorithms with large language models*. Nature Communications 17, 7168, 2026. [正式论文](https://www.nature.com/articles/s41467-026-74003-1)

[R2] Baptiste Goujaud et al. *PEPit: computer-assisted worst-case analyses of first-order optimization methods in Python*. arXiv:2201.04040, 2022. [论文](https://arxiv.org/abs/2201.04040)

[R3] Heechang Kim, Ernest K. Ryu, Shuvomoy Das Gupta. *A Domain-Specific Harness for End-to-End Automation of Optimization Research*. arXiv:2608.07407, 2026. [论文第 3、5 节](https://arxiv.org/html/2608.07407v1)

[R4] Xinyuan Guo, Andersen Ang. *Lean-PEP: Performance-Estimation Certificates to Formally Verified Algorithmic Bounds*. arXiv:2611.17618, 2026. [论文及附录 C](https://arxiv.org/html/2611.17618v1)

[R5] Janardhan Kulkarni. *Early Discoveries of Algorithmist I: Promise of Provable Algorithm Synthesis at Scale*. arXiv:2603.22363, 2026. [技术报告](https://arxiv.org/abs/2603.22363)

[R6] Per Kristian Lehre. *Agentic Algorithm Design: LLMs that Propose, Formalise, and Prove Runtime Bounds for Evolutionary Algorithms in Lean*. arXiv:2610.35595, 2026. [论文第三版](https://arxiv.org/html/2610.35595v3)

[R7] verified-optimization. *CvxLean*. 项目文档，访问于 2026-12-20. [代码与示例](https://github.com/verified-optimization/CvxLean)

[R8] Henry Robbins, Connor Lawless, Madeleine Udell, Ellen Vitercik. *FLARE: Verifying MILP Reformulations with LLM-Based Theorem Proving*. arXiv:2608.25220, 2026. [论文](https://arxiv.org/html/2608.25220v1)

[R9] Haofeng Yuan et al. *FormuEvo: LLM-Guided Evolution for Discovering Solver-Efficient Mixed-Integer Programming Formulations*. arXiv:2608.23353, 2026. [论文第二版](https://arxiv.org/html/2608.23353v2)

[R10] Guangrui Xie. *ORPilot: A Production-Oriented Agentic LLM-for-OR Tool for Optimization Modeling*. arXiv:2605.02728, 2026. [论文](https://arxiv.org/abs/2605.02728)

[R11] optsuite. *Optlib*. 项目文档，访问于 2026-12-20. [代码与文档](https://github.com/optsuite/optlib)

[R12] SCIP Optimization Suite. *How to use the numerically exact solving mode*. 官方文档，访问于 2026-12-20. [证书说明](https://scipopt.org/scip/doc/html/EXACT.php)

[R13] Nextmv. *Shadow tests*. 官方文档，访问于 2026-12-20. [测试流程](https://docs.nextmv.io/learn/experiments/shadow/)

[R14] Anthropic. *Rattle*. 项目文档，访问于 2026-12-20. [语言与验证范围](https://github.com/anthropics/rattle)
