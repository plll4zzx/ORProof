# 在线决策、外部调用与缓存核验

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20
>
> 范围：P2-05 的同步向量输入、逐项提交、配对检查及本地外部能力。对应[详细设计第 4.4 节](../../detailed-design.md)与 R42。

## 1. 同一个可见前缀下能做出哪些决策

[在线程序](../../../examples/program/online.orp)只读取当前及更早的工时。第一次提交前只公开第一件作业，后续每次提交打开下一件作业。主算法以外的过程不能推进时刻。程序交付的完整向量必须逐项等于已提交决策。

### 1.1 重放两个历史

在项目根目录执行。`--compare-prefix 1` 使用第二个 `--data` 作为对照，默认左侧为第一个输入。

```powershell
$task = @("examples/two_machines.json", "examples/analysis/b01.json", "examples/analysis/stream.json")
$cases = @("--data", "examples/analysis/odd.json", "--data", "examples/analysis/bad_order.json", "--dialect", "orproof.program.text.v1")
python -B -m frontends.program @task examples/program/online.orp @cases --compare-prefix 1
python -B -m frontends.program @task examples/program/online_oracle.orp @cases --inspect
python -B -m frontends.program @task examples/program/online_oracle.orp @cases
python -B -m unittest tests.test_stream
```

Table 1-1-1. 相同观察前缀和不同的全程质量结果。

| 输入 | 公共轮数 | 完整执行条数 | 相对 B01 下界的 $4/3$ 保证 |
| --- | ---: | ---: | --- |
| `[1,1,1]` | 2 | 4 | 该输入全部通过 |
| `[1,1,2]` | 2 | 4 | 有可重放反例 |

`prefixes_checked` 表示两条指定历史在共同可见的每轮均通过检查。对 `all` 比较所有允许分支的动作集、偏好、所选动作和已提交决策历史，消除后续分支带来的重复计数。对 `fixed` 只比较实际选择器。没有公共轮次时报告 `incomparable`，遍历不完整时保留 `unknown`。配对结果与质量检查分别记录，任意历史上的信息约束仍待证明。

### 1.2 宿主控制时刻

[计算模型](../../../examples/analysis/stream.json)使用 `orproof.computation.v2`。`commit_each` 指定唯一的决策向量，所有到达向量与其使用同一维度，符号长度在开始时可见。`commit m[i] = machine` 对应 `["commit","m","i","machine"]`。提交按下标从零开始，检查域、顺序和最终出口的一致性。手工覆盖可见长度、提前读取、跳项、重复提交和事后改写都会失败。

`orproof.computation.v1` 保留[固定快照](../../../examples/analysis/online.json)和 `--arrived`。两种模型的任务身份不同。`--inspect` 的 `access_sites` 列出潜在读取位置，实际执行按短路、分支、过程前后置条件和评分语句逐次检查。

## 2. 外部能力如何核验

[调用示例](../../../examples/program/online_oracle.orp)将当前两台机器的负载交给本地独立 Python 进程求最小值下标。主进程只发送签名和精确有理数分数，使用固定的[工作程序](../../../core/program/oracle_worker.py)。调用方不能指定命令、导入路径或脚本。

Table 2-1-1. 调用语句与约束。

| 语句 | 行为 | 检查 |
| --- | --- | --- |
| `query k = Least(a,b)` | 每次调用 | 声明、参数、读权限、费用、最优下标和稳定平局 |
| `memo k = Least(a,b)` | 当前执行内复用相同请求 | 先重算参数与读取权限，再访问缓存，记录来源 |
| `phase query` | 切换成本归属 | 所有阶段仍受总预算约束 |

仅开放 `argmin.v1` 和 `argmax.v1`，均按原顺序选取第一个最优下标。宿主独立校验结果。能力必须声明每次调用一次 `solver_calls` 以及失败、超时和无效回答出口。超时记为未决，伪造结果阻塞当前路径。示例每次实际调用另计两个基本块单位，详细约定见[成本指南](cost-and-dp.md)。

权限检查保守地计入本路径此前读取过的所有输入字段，因此也覆盖可能影响控制流的读取。这可能拒绝实际无数据依赖的请求。缓存仅在本次执行内有效，键包含计算模型、外部能力名、签名和规范化分数。即使得分相同，后续调用也必须重新通过权限检查。重放会重新执行未命中缓存的请求。

## 3. 仍需独立验收的范围

本版覆盖同步、顺序到达的向量和显式有限选择。它尚未处理异步事件的生效时间与接收时间、跨运行缓存的授权与失效、任意第三方求解服务或随机决策。宿主可见完整数据，用于核验出口和生成诊断。候选程序只能访问本轮允许的输入，不能读取报告、计量结果或核验得到的最优值。
