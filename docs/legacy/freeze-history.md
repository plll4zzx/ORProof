# 顶点覆盖前两轮冻结记录

> 写作日期：2026-12-20
>
> 范围：两次历史基线的检查命令及重建条件，仅供指定提交的独立检出使用。

在当前工作树请使用[第三轮清单和命令](p7-public/p7.md#63-重放和有限对照)。旧摘要均不适用于当前目录。

## 1. 第一轮

Git 提交 `f2d17c9` 先保存了清单、[独立对照器](../../tests/cover_oracle.py)和[检查入口](../../checks/freeze.py)。第一轮基线包含 370 个文件，覆盖编译器、执行器、核验器、规则目录、依赖配置、已有库和测试。以下命令适用于提交 `90c275d` 的独立检出。

```powershell
$pin = "e989361bf9e0b8742677028e7e21cf055b511342fc535db4c875935931509af7"
python -B -m checks.freeze --expect $pin
python -B -m tests.cover_oracle
python -B -m checks.regression --expect $pin
```

## 2. 第二轮

第二轮清单保护 376 个文件。第一轮的九个扩展文件继续逐个列入 `additions`。重建基线时，可将提交 `daa48db` 的源码导出到独立目录，排除 `examples/p7/`、`library/p7/`、`tests/p7/` 和 `tests/test_p7_unweighted.py` 后，在该目录执行 `python -B -m checks.freeze --snapshot .tools/new.json`，需先创建 `.tools` 目录。第二轮已知顶点覆盖任务，只能作为修订后的迁移实验，不能充当未见问题盲测。

### 2.1 重放程序族证明

以下命令适用于提交 `409615b` 的独立检出。`--vector-goals` 只生成目标。`--reviewed-lemma` 会编译执行宿主明确选定的本地 Lean 代码，使用前须审阅源码。重放时由宿主重新指定库，保存的报告无权指定可执行代码。

```powershell
$pin = "a8414b541931337c08df3a3c7cfd84ad3e7a200a941a927a08adb37c697ac3b2"
python -B -m checks.freeze --expect $pin
$d = "examples/p7/cover"
$task = @("$d/model.json", "$d/twice.json", "$d/offline.json", "$d/matching.orp", "--dialect", "orproof.program.text.v1")
python -B -m frontends.program @task --vector-goals
python -B -m frontends.program @task --prove-loop --reviewed-lemma library/p7/Matching.lean --reviewed-lemma library/p7/Link.lean
python -B -m checks.regression --expect $pin
```
