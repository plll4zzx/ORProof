# B14 生产排程对照案例：产能下降后，哪些结论还能用

> **阶段归档**　本文保留交付时的接口、实验和限制。现行规范与命令见[文档总览](../../README.md)。

> 写作日期：2026-12-20  
> 范围：合成的两班次分配样例及独立 Python 枚举。用于校准[需求规格](../../requirements.md)和[开发计划](../../implementation-plan.md)。没有采用实际企业数据，也没有进行 Lean 形式化证明。

## 1. 要做的决策

第一班开工前，生产线报告可用产能下降。负责人需要知道原计划还能否执行、哪条交付承诺受到影响、购买哪一班的额外产能最便宜，以及能保留多少已发布安排。

**关键反例是仅补第二班。** 第一班只剩 1 件产能时，即使第二班可以做 5 件，两班总产能正好等于需求 6 件，仍无法按时交付第一班必须完成的 2 件。只检查总数的模型会给出费用 10 的方案。该方案不满足交期。

### 1.1 规则、数据和授权

三笔订单 H、B、C 各需 2 件，零件同质，可逐件分配，不考虑换型和加工先后。四个资源桶依次为第一班常规、第二班常规、第一班额外、第二班额外。所有容量均以件计，单价以元每件计。可用容量已包含锁定量。

Table 1-1-1. 从原始要求到可检查条件。

| 规则 | 负责人确认的含义 | 验收方式 |
| --- | --- | --- |
| BR01 完整交货 | 每笔订单分配恰好 2 件，不允许缺交 | 对每一行求和 |
| BR02 不能超产 | 每个资源桶合计不超过快照中核准的容量 | 对每一列求和，缺失值不得当作 0 |
| BR03 交期 | H 必须在第一班完成，B 和 C 可在两班内安排 | H 在第二班的两个分量同时为 0 |
| BR04 锁定 | H 有 1 件必须保留在第一班常规产能上 | H 第一列至少为 1，禁止重复扣减容量 |
| BR05 采购 | 基本任务无额外容量，两个额外桶各最多可申请 2 件 | 增加容量要创建附带审批状态的派生任务 |
| BR06 目标 | 优先最小化费用，同费时尽量少改已发布安排 | 按费用、变动件数的字典序比较 |

基准计划第 1 行对应 H，其余两行依次对应 B、C。每个新快照均与这一已发布版本比较。测试期间不把修复建议当成已发布安排。

```text
        N1  N2  X1  X2
H        2   0   0   0
B        1   1   0   0
C        0   2   0   0
```

初始容量为 $(3,3,0,0)$，各桶单价为 $(1,1,7,3)$。额外单价是完整单价，不能再加一次常规费用。若上游发来小时数，必须同时提供有效生产速率和取整规则，不能直接与件数相加。

### 1.2 三种建模形式

令 $x_{ij}$ 表示订单 $i$ 分配给资源桶 $j$ 的非负整数件数，$b_{ij}$ 是基准计划，$p_j$ 是单价。第一目标为 $C=\sum_{ij}p_jx_{ij}$。第二目标为 $D=\tfrac12\sum_{ij}|x_{ij}-b_{ij}|$。因为每行总数固定，一次转移在原桶和新桶各贡献 1。若零件有独立身份，应另建逐件模型。

- **整数分配。** 直接写 BR01 至 BR04，以核准容量实例化 BR05。绝对值可通过辅助量和上下两条线性约束表达，最小化时核对其确实取到绝对值。
- **整数费用流。** 源点向每个订单供 2 件。订单到允许的资源桶建弧，删除 H 通向第二班的两条弧。H 到 N1 的流量下界为 1。资源桶到汇点的容量来自当前快照，要求总流量为 6。每个分配都能编码为这样的整数流，反向读取订单弧即可解码。若使用连续流松弛，另需核验返回解的整性。
- **忽略交期的松弛。** 保留其他规则，恢复 H 到第二班的弧。所有原计划仍有同费编码，故松弛最优费用可作下界。分配方案必须重新核对 BR03。

流模型还要保存第二目标。对每对订单和资源桶建两条平行弧，第一条容量为基准件数，第二条承接新增量。每件的费用向量分别为 $(p_j,0)$ 和 $(p_j,1)$。H 的锁定下界施加在第一条弧上。对相同总流量，先用基准弧不会增加任何目标。规范化后，新增量之和恰好等于 $D$。若后端只支持整数标量，本例可用 $7C+D$，因为费用以整数元计且 $0\le D\le6$。换单位、需求或计价方式后须重证权重有效性。

## 2. 预期结果及数学依据

Table 2-1-1. 同一基准计划的分支试验。除最后一行外，单价保持不变。

| 场景 | 容量 N1、N2、X1、X2 | 最低费用 | 同费最少变动 | 决策含义 |
| --- | --- | ---: | ---: | --- |
| base | 3、3、0、0 | 6 | 0 | 保持原计划 |
| loss1 | 2、3、0、0 | 不可行 | — | 常规总量少 1 件 |
| repair1 | 2、3、2、2 | 8 | 1 | 申请第二班额外 1 件 |
| loss2 | 1、3、0、0 | 不可行 | — | 常规总量少 2 件，首班还缺 1 件 |
| late | 1、3、0、2 | 不可行 | — | 总量足够，首班仍缺 1 件 |
| repair2 | 1、3、2、2 | 14 | 2 | 两班各申请 1 件 |
| reprice | 1、3、2、2 | 18 | 2 | X2 单价变为 8，第一班申请 2 件 |

在 repair2 中，设两班额外用量为 $e_1,e_2$。容量和交期给出 $e_1+e_2\ge2$ 与 $e_1\ge1$，因此

$$
C = 6 + 6e_1 + 2e_2 = 6 + 4e_1 + 2(e_1+e_2) \ge 14.
$$

将 H 的 1 件从 N1 转到 X1，B 的 1 件从 N1 转到 X2，就达到这个界。N1 容量比基准少 2 件，至少要移动 2 件，故次目标也最优。这个证书由三个可复用步骤组成，包括容量合计、交期覆盖和非负线性组合。

在 reprice 中，旧分配仍可行，但重新核价为 19。第一班额外 2 件只需总费用 18。费率调整保留可行性依据，先前的最优性不能直接沿用。对只改容量且没有改费用的场景，也必须核实新旧可行域的包含方向，才能决定旧界能否复用。

## 3. 独立可运行的参考检查

以下代码使用 Python 标准库。每行有 10 种非负整数分配，三行共 1,000 个候选。按 7 个原场景和 1 个删约束场景分别检查。`None` 只表示这次完整枚举没有可行解。

```python
from itertools import product

# Columns are regular shift 1, regular shift 2, extra shift 1, extra shift 2.
base = ((2, 0, 0, 0), (1, 1, 0, 0), (0, 2, 0, 0))
options = [r for r in product(range(3), repeat=4) if sum(r) == 2]

def totals(plan):
    return tuple(map(sum, zip(*plan)))

def allowed(plan, cap, deadline=True):
    h = plan[0]
    return (h[0] >= 1 and (not deadline or h[1] + h[3] == 0)
            and all(a <= b for a, b in zip(totals(plan), cap)))

def score(plan, prices):
    cost = sum(a * b for a, b in zip(totals(plan), prices))
    change = sum(abs(x-y) for a, b in zip(plan, base) for x, y in zip(a, b)) // 2
    return cost, change

def evaluate(cap, prices, deadline=True):
    outcomes = [score(p, prices) for p in product(options, repeat=3)
                if allowed(p, cap, deadline)]
    return min(outcomes, default=None)

cases = [
    ("base",    (3, 3, 0, 0), 3, (6, 0)),
    ("loss1",   (2, 3, 0, 0), 3, None),
    ("repair1", (2, 3, 2, 2), 3, (8, 1)),
    ("loss2",   (1, 3, 0, 0), 3, None),
    ("late",    (1, 3, 0, 2), 3, None),
    ("repair2", (1, 3, 2, 2), 3, (14, 2)),
    ("reprice", (1, 3, 2, 2), 8, (18, 2)),
]
for name, cap, late_price, expected in cases:
    value = evaluate(cap, (1, 1, 7, late_price))
    assert value == expected, (name, value)
    print(name, value)
assert evaluate((1, 3, 0, 2), (1, 1, 7, 3), deadline=False) == (10, 2)
print('late_relaxed', (10, 2))
```

这段代码校准最优值和不可行样例，未调用实际工业求解器。未来的 ORProof 验收还须独立从流模型恢复解，按原规则重算，并核验界、审批和事件顺序。

### 3.1 用费用流独立求解

以下代码在同一 Python 会话中接着前一段执行，需要安装 NetworkX。先固定一件 H，同时减少其剩余需求和 N1 剩余容量。为避免平行弧相互覆盖，每条弧经过独立中间节点。恢复后重新使用原始规则核对容量、交期、费用和变动。

```python
import networkx as nx

def flow_score(cap, prices, deadline=True):
    if cap[0] < 1:
        return None
    # Fix the locked unit once and solve the remaining five units.
    g = nx.DiGraph()
    g.add_node("sink", demand=5)
    for j in range(4):
        g.add_edge(("slot", j), "sink", capacity=cap[j] - int(j == 0))
    for i in range(3):
        g.add_node(i, demand=-2 + int(i == 0))
        for j in range(4):
            if deadline and i == 0 and j in (1, 3):
                continue
            for extra in (0, 1):
                limit = 2 if extra else base[i][j] - int(i == j == 0)
                arc = (i, j, extra)
                g.add_edge(i, arc, capacity=limit, weight=7*prices[j] + extra)
                g.add_edge(arc, ("slot", j), capacity=limit)
    try:
        cost, flow = nx.network_simplex(g)
    except nx.NetworkXUnfeasible:
        return None
    plan = [[int(i == j == 0) + sum(flow[i].get((i, j, k), 0) for k in (0, 1))
             for j in range(4)] for i in range(3)]
    assert all(sum(row) == 2 for row in plan) and allowed(plan, cap, deadline)
    c, d = score(plan, prices)
    assert cost + 7*prices[0] == 7*c + d
    return c, d

for name, cap, price, expected in cases:
    assert flow_score(cap, (1, 1, 7, price)) == expected
assert flow_score((1, 3, 0, 2), (1, 1, 7, 3), False) == (10, 2)
checked = 0
for cap in product(range(4), range(4), range(3), range(3)):
    for price, deadline in product((3, 8), (True, False)):
        prices = (1, 1, 7, price)
        assert flow_score(cap, prices, deadline) == evaluate(cap, prices, deadline)
        checked += 1
print("cross_checks", checked)
```

2026-12-20 对照结果为 `cross_checks 576`。两种常规容量各取 0 至 3，两种额外容量各取 0 至 2，再切换两种额外单价和是否保留交期。枚举与费用流在全部组合中给出一致的可行性和字典序最优值。两种方法共享原始核价函数，仍需单独检验业务规则的解释。

## 4. 必须失败或阻止发布的测试

Table 4-1-1. 将优化错误、数据错误和执行错误分开。

| 注入变化 | 系统应识别 | 允许的后续行动 |
| --- | --- | --- |
| N1 容量缺失或单位变成小时 | 输入契约未满足 | 补数据或取得换算依据 |
| 删除 BR03 | late 松弛费用 10，原任务不可行 | 保留下界用途，拒绝发布该分配 |
| 锁定 H 的 1 件被额外扣减 | 资源定义与 BR04 冲突 | 回查转换和重复扣减 |
| 额外产能尚未批准 | 修复建议可行，原任务状态不变 | 等待授权或报告无法履约 |
| repair1 求解期间收到 loss2 | 旧候选引用过期快照 | 在新快照重验，禁止直接下发 |
| 仅改变单价 | 旧成本和最优性依赖失效 | 重算成本并更新下界 |
| 求解到期且没有可用旧解 | 超时，缺少当前可行见证 | 请求人工处置，禁止把超时记作不可行 |

本例检验的是小型离散分配。设备顺序、换型、随机到达、真实负载和跨系统提交均需另外验收。

## 5. 同费异策与运行环境验收

### 5.1 删除次目标后，费用测试为什么仍能通过

在 base 快照下，保持 H 不动。将 B 在第一班的 1 件与 C 在第二班的 1 件对换。两份方案都使用第一、第二班各 3 件常规产能，费用均为 6。对换方案改变了 2 件。若模型只返回主目标最优值，两份结果无法区分，BR06 的稳定性要求就可能丢失。

以下独立核对固定数据，不调用前文的核价函数。每行依次对应 H、B、C。

```python
base = ((2, 0, 0, 0), (1, 1, 0, 0), (0, 2, 0, 0))
swap = ((2, 0, 0, 0), (0, 2, 0, 0), (1, 1, 0, 0))

def score(plan):
    assert len(plan) == 3 and all(len(row) == 4 for row in plan)
    assert all(type(x) is int and x >= 0 for row in plan for x in row)
    assert all(sum(row) == 2 for row in plan)
    assert plan[0][0] >= 1 and plan[0][1] == plan[0][3] == 0
    usage = tuple(map(sum, zip(*plan)))
    assert all(u <= cap for u, cap in zip(usage, (3, 3, 0, 0)))
    cost = sum(u * p for u, p in zip(usage, (1, 1, 7, 3)))
    retained = sum(min(x, y) for row, old in zip(plan, base) for x, y in zip(row, old))
    return cost, 6 - retained

assert score(base) == (6, 0)
assert score(swap) == (6, 2)
assert score(base) < score(swap)
```

P1-08 登记建模形式时标出两个目标及优先级。P4-05 检查恢复时，重算原空间的目标对。若只提交费用保留证明，保留其可用范围，完整字典序最优性保持开放。若模型声称任意主目标最优解都满足 BR06，对换方案即可反驳。

### 5.2 观察权限、时限和发布

以下是 I1-05 的合成验收协议。设两个历史截至决策时刻都只能看到 repair1 的容量和单价。之后一条历史保持不变，另一条收到 loss2。事件发生时间与系统得知时间分别记录。首次决策只能使用当时已经收到且生效的记录。

Table 5-2-1. 运行条件的破坏性对照。

| 注入变化 | 必查证据 | 预期结果 |
| --- | --- | --- |
| 离线缓存中提前写入 loss2 | 数据来源、可见时间、读取轨迹 | 相同可见前缀下确定性决策相同。即使输出碰巧相同也要拒绝越权读取 |
| 解码时互换 X1、X2 | 桶映射、交期、单价和原决策 | 重新核对 BR03 及目标。禁止复用错误映射的证书 |
| 只输出费用 6，丢失变动量 | 解码点与完整偏好 | 不能宣称恢复 BR06 的最优性 |
| 求解在时限内，解码与核验结束时已过期 | 各阶段开始结束时间、有效期、当前快照 | 记录数学结论，阻止发布过期决策 |
| 旧计划不可行且回退过程超时 | 当前可行见证、授权和剩余时间 | 停发并交由人工处置，不得推断模型不可行 |

比较候选时，计入实例特有的预计算、求解、传输、恢复和核验。先用合成事件核对可见性和失效路径，再按授权进行历史回放与影子运行。影子结果单独留档，不改变已执行计划，也不能单独证明上线后的实际收益。
