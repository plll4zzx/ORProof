# ORProof

> 写作日期：2026-12-22
>
> 范围：项目入口与换机复现。

ORProof 是面向 Agent 的运筹优化研究语言。研究者从数学保证出发检索方法，构造候选算法，在修改过程中重验受影响的证明。Lean 负责数学核验。当前已验证的范围和限制见[项目介绍](ORProof.md)与[开发状态](docs/development-status.md)。

## 1. 在 Windows 上开始

完整克隆仓库，在仓库根目录用 PowerShell 运行以下命令。需要 Git 和 64 位 Python，推荐 Python 3.11。请在可运行 Conda 的 PowerShell 中操作，脚本会为历史验收单独恢复指定版本的 Python。

```powershell
.\scripts\setup.ps1
.\scripts\doctor.ps1
.\scripts\verify.ps1
```

[换机指南](docs/guides/commands.md#11-在新电脑恢复工作区)包含离线安装方法、结果位置和复核边界。冻结候选的 M1 状态仍为 `PENDING`。

## 2. 继续研究

- 从[统一任务](docs/guides/commands.md#260-编译修订和重放统一任务)了解如何共同描述模型、程序和证明。
- 按[文档索引](docs/README.md)查阅需求、设计与验收标准。
- 在新会话中让 Agent 先读[交接说明](AGENTS.md)。
