"""Bounded source search over ORProof folds and conditional scoring expressions."""
from tests.p7 import m4_challenge, m4_control as ctl
from tests.p7.m4_symbolic import encode
from tests.p7.research_matrix import check


def training():
    for seed in range(12):
        yield grouped("controller", seed)


def grouped(prefix, seed):
    model = ctl.loads(m4_challenge.draw(f"{prefix}-{seed}", 5).decode())["model"]
    # Vary the number of rows per scenario without using solution information.
    groups = [dict(name=f"group{i}", rows=[]) for i in range(4)]
    for i, scenario in enumerate(model["scenarios"]):
        for j, row in enumerate(scenario["rows"]):
            groups[i % 4]["rows"].append(dict(row, rule=f"r{i}_{j}"))
    return encode(dict(model=dict(model, scenarios=groups), ratio=1))


def programs():
    """Compose an aggregate pass and a guarded local fold in the editable language."""
    base = (ctl.SOURCE/"separate.orp").read_text()
    yield base
    yield base.replace("hits[i]", "gaps[i]")
    aggregate = """  state j = 0
  state total = 0
  state count = 0
  while j < n invariant j <= n decreases n - j
    update total = total + gaps[j], count = count + hits[j], j = j + 1
"""
    prefix, _ = base.split("    if best")
    prefix = prefix.replace("Separate()", "Research()").replace("  state i", aggregate+"  state i")
    terms = ["gaps[i]", "hits[i]", "hits[i] * gaps[i]"]
    for a in terms:
        for b in terms:
            if a == b:
                continue
            yield prefix+f"""    if total * hits[i] < gaps[i] * count
      if best < {a}
        update best = {a}, action = i + 2
    else
      if best < {b}
        update best = {b}, action = i + 2
    update i = i + 1
  return move = action
"""


def search(raws):
    """Compare attempted revisions. A short trace alone cannot win by stopping early."""
    models = [ctl.admit(raw, ctl.sha256(raw).hexdigest(), set())[0] for raw in raws]
    check(models, "empty training")
    rows = []
    for source in programs():
        policy = ctl.compile_policy(source)
        scores = []
        for model in models:
            try:
                history, calls = ctl.propose(model, policy)
                violations, _ = ctl.semantics.source_value(model, history[-1]["point"])
                scores.append(None if violations else len(calls)-1)
            except ValueError:
                scores.append(None)
        rows.append(dict(program=policy[0].id, source=source, edits=scores))
    return rows


def finalists(rows):
    """Retain the baseline and the best in each pass count, including regressions."""
    def best(indices):
        return min((i for i in indices if None not in rows[i]["edits"]),
                   key=lambda i:(sum(rows[i]["edits"]), i))
    return [0, best(range(1, 2)), best(range(2, len(rows)))]
