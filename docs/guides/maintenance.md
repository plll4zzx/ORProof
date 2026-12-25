# 开发入口与归档规则

> 写作日期：2026-12-25
>
> 范围：工程整理 R1 至 R8。沿用[交接原则](../../AGENTS.md)与[正式验收标准](../implementation-plan.md#5-验收追踪与发布)。

## 1. 选择位置

Table 1-1. 不同职责的开发与验收入口

| 要做的事 | 维护位置 | 核对方法 |
| --- | --- | --- |
| 检查、运行、证明和重放算法 | [统一入口](../../orproof/__main__.py)与[语法前端](../../frontends/program_text.py) | [使用同一份程序](agent.md#1720-统一检查执行和证明)，比较修订身份 |
| 定型、解释执行与证明 | [语义](../../core/)、[数学核验](../../formal/)、[知识库](../../library/) | 区分实例、族定理、编译对应和实验观测 |
| 开发控制与验收 | [测试](../../tests/)、[工程检查](../../checks/) | 先运行定向正反例，交付时列出未覆盖范围 |
| 重放旧版本 | [旧原型](../../legacy/)、[阶段索引](../legacy/README.md)、[历史回执](../../tests/p7/receipts/) | 按原提交和摘要独立检出，保留旧命令、失败和证据身份 |

## 2. R1 至 R4 的检查顺序

从仓库根目录运行。将输出保存到忽略目录，避免改变冻结清单。

```sh
mkdir -p .tools
python -B -m checks.layout > .tools/layout.json
python -B -m checks.trace --require-current
python -B -m unittest tests.test_p7_layout tests.test_p7_relocation tests.test_traceability
```

1. R1 的[职责清单](../../checks/layout.py)按冻结扫描范围列文件，报告静态 Python 导入和使用测试代码的生产或验收模块。扫描不执行实验，无法发现动态导入、字符串路径、外部调用和全部数据依赖。移动文件前还应核对这些引用。
2. R2 的[回归清单](../../checks/regression.py)覆盖公开入口和归档目录。[需求追踪](../../checks/trace.py)允许直接引用公开实现。冻结摘要和需求验收分别核对。
3. R3 保留六份核心文档。状态台账保留需求、安全表及当前结论。[旧版记录](../legacy/milestones/early.md)与[专项命令](commands.md)按阶段或功能分卷，旧标题保留导航。
4. R4 以[开发交接](../../AGENTS.md)和[程序入口](agent.md#1720-统一检查执行和证明)为起点。M1 的换机记录只用于对应候选。

用[当前清单](../legacy/README.md#178-工程审计和文档分卷)核对版本。回归时记录报告中的源码摘要，文档另记。离线重放、授权环境、完整回归与独立选题分别签收。
