# ORProof · 面向 Agent 的运筹优化研究语言

> 更新日期：2026-12-20  
> 范围：现行设计、开发阶段与历史原型入口。

ORProof 让研究者和 Agent 从数学保证出发构造优化算法，在改写程序时同步检查证明，并在保证成立的范围内寻找更好的模型、算法与证明。

## 1. 现行设计

新架构并列建设三项基础能力，包括 Lean 4 与 Mathlib 形式化语义、数学模型分析与重构、可供 Agent 检索和核验的运筹优化知识库。下一步是 F0 语义实验，验证 Lean 核验的定理能否准确对应 ORProof 程序和契约。实验尚未完成。

1. [顶层设计](docs/architecture.md)定义数学基础、问题变换与研究搜索。
2. [需求规格说明书](docs/requirements.md)定义用户场景、保证范围和验收标准。
3. [详细设计](docs/detailed-design.md)说明语义、证明规则、反向推导和 Agent 接口。
4. [开发计划与验收基线](docs/implementation-plan.md)列出 F0、P1 至 P7、工业验收 I1 和 15 类基准问题。
5. [生产排程对照案例](docs/production-case.md)用独立枚举和费用流检查交期、产能、采购与计划稳定性。合成案例不代表实际生产效果。

## 2. 历史原型

0.1 至 0.4 的 Python 原型、测试、示例、证书和旧文档已统一归入 [legacy](legacy/ORProof.md)。使用 Python 3.9 或更高版本，从项目根目录执行以下命令可复核一份局部证书并运行原型测试。

```powershell
Set-Location -LiteralPath .\legacy
python -B orproof.py derive tasks/derive.json --verify results/derived-conditions.json
python -B -m unittest
```

如需运行 Z3 测试，可在 `legacy/` 中使用项目根目录的虚拟环境执行 `..\.venv\Scripts\python.exe -B -m unittest`。更多示例见[0.4 使用指南](legacy/docs/quickstart-v04.md)。
