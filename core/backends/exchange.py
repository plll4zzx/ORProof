"""Serial cooperation on typed finite boxes. Only the host can admit a proof."""
from collections import deque
from dataclasses import replace
from time import monotonic_ns

from core.backends.portfolio import Checked, Portfolio, Window
from core.math import Diagnostic, Vector, canonical, fields, identity, scalar
from core.search.boxes import Ledger, MAX_WORK
from core.search.proofs import bundle, replay, scope
from core.wire import Bounds, REPORT

SCHEMA = "orproof.box-portfolio.v1"
LIMITED = "orproof.box-portfolio.v2"


def bind_input(model, data):
    """Bound parameter-only folds before the search ledger starts charging intervals."""
    if not model.assumptions:
        return model.bind(data)
    params = replace(model, assumptions=()).bind(data)
    env = dict(params.parameters)
    left = MAX_WORK

    def observe(term, _):
        nonlocal left
        left -= 1
        if left < 0:
            raise Diagnostic("E_BUDGET", term.path, "assumption work", MAX_WORK)

    for condition in model.assumptions:
        if not condition.evaluate(env, observe=observe):
            raise Diagnostic("E_ASSUMPTION", condition.path, True, False)
    return replace(params, problem=model)


def _nodes(value):
    if isinstance(value, dict):
        return 1 + sum(map(_nodes, value.values()))
    if isinstance(value, (tuple, list)):
        return 1 + sum(map(_nodes, value))
    return 1


def decision(instance, point):
    """A proposed decision never supplies a score or proves infeasibility."""
    if point is None:
        raise Diagnostic("E_NO_POINT", "/point", "feasible decision", None)
    result = instance.evaluate(point)
    if not result.feasible:
        raise Diagnostic("E_FEASIBILITY", "/point", "original constraints", point)
    key = "lower" if result.direction == "maximize" else "upper"
    return Checked(point=point, direction=result.direction, **{key: result.objective})


def region(instance, proof):
    result = replay(instance, proof)
    direction = instance.problem.direction
    if result["conclusion"] == "infeasible":
        return Checked(direction=direction, infeasible=True)
    # A proof may contain auxiliary feasible points. Only its global side
    # belongs to this source. The decision backend must supply its own witness.
    key = "upper" if direction == "maximize" else "lower"
    value = result["bounds"][key]
    if type(value) is not int:
        value = scalar("Rat", value, "/bounds/" + key)
    return Checked(direction=direction, **{key: value})


def _probe(instance, layout, limit):
    """Enumerate a prefix without materializing the domain or claiming coverage."""
    best = point = None
    better = min if instance.problem.direction == "minimize" else max
    cursor = [lo for lo, _ in layout.root]
    for used in range(1, limit + 1):
        candidate = layout.unpack(cursor)
        value = instance.evaluate(candidate)
        if value.feasible and (best is None or better(best, value.objective) != best):
            best, point = value.objective, candidate
        for i, (lo, hi) in enumerate(layout.root):
            if cursor[i] < hi:
                cursor[i] += 1
                break
            cursor[i] = lo
        else:
            break
    return point, used


def _cover(instance, layout, limit):
    """Bisect widest axes breadth first. Every leaf keeps an interval obligation."""
    boxes = [layout.root]
    pending = deque([0])
    splits = {}
    while pending and len(splits) + 1 < limit:
        i = pending.popleft()
        box = boxes[i]
        axis = max(range(len(box)), key=lambda j: box[j][1] - box[j][0], default=None)
        if axis is None or box[axis][0] == box[axis][1]:
            continue
        lo, hi = box[axis]
        mid = (lo + hi) // 2
        splits[i] = (axis, len(boxes))
        for pair in ((lo, mid), (mid + 1, hi)):
            pending.append(len(boxes))
            boxes.append(box[:axis] + (pair,) + box[axis+1:])
    steps = []
    last = len(boxes) - 1
    for i in range(last, -1, -1):
        box = canonical(boxes[i])
        if i in splits:
            axis, child = splits[i]
            steps.append(dict(rule="cover", box=box, axis=axis, children=[last-child, last-child-1]))
        else:
            steps.append(dict(rule="interval", box=box))
    return bundle(instance, steps, last), len(splits) + 1


def _setup(instance, plan):
    limited = type(plan) is dict and plan.get("schema") == LIMITED
    keys = ("schema", "revision", "quality", "window", "sources")
    fields(plan, "/plan", (*keys, "payload_bytes") if limited else keys)
    if plan["schema"] not in (SCHEMA, LIMITED) or type(plan["revision"]) is not str or not plan["revision"]:
        raise Diagnostic("E_SCOPE", "/plan", "known schema and revision", plan)
    if limited and (type(plan["payload_bytes"]) is not int or not 1 <= plan["payload_bytes"] <= REPORT.size//4):
        raise Diagnostic("E_BUDGET", "/payload_bytes", "1..4194304", "invalid")
    fields(plan["window"], "/window", ("wall_ms", "reserve_ms"))
    budget = Window(**plan["window"])
    sources = plan["sources"]
    if type(sources) is not list or not 1 <= len(sources) <= 64:
        raise Diagnostic("E_BUDGET", "/sources", "1 to 64 attempts", "invalid roster")
    # Validate the full roster before allocating any vector or evaluating its interval.
    params = dict(instance.parameters)
    width = 0
    for decl in instance.problem.decisions:
        size = decl.kind.size if isinstance(decl.kind, Vector) else 1
        width += params[size] if isinstance(size, str) else size
    checkers = {}
    for source in sources:
        fields(source, "/source", ("name", "kind", "limit"))
        name, kind, limit = source["name"], source["kind"], source["limit"]
        if type(name) is not str or not name or name in checkers or kind not in ("probe", "cover"):
            raise Diagnostic("E_SOURCE", "/source", "unique name and probe or cover", source)
        if type(limit) is not int or not 1 <= limit <= 4096 or limit * (width + 1) > 250000:
            raise Diagnostic("E_BUDGET", "/source/limit", "1..4096 within cell limit", limit)
        checker = decision if kind == "probe" else region
        checkers[name] = lambda raw, check=checker: check(instance, raw)
    subject = dict(model=scope(instance, "one"), plan=plan)
    ledger = Portfolio(subject, plan["quality"], budget, checkers, direction=instance.problem.direction)
    return Ledger(instance).layout, ledger


def run(instance, plan, *, saved=None, expect=None, clock=monotonic_ns):
    """Rebuild producers and verifiers in roster order. Recorded time remains a host observation."""
    layout, ledger = _setup(instance, plan)
    schema = plan["schema"]
    remaining = plan.get("payload_bytes")
    nodes = REPORT.nodes//4
    timings = None
    if saved is not None or expect is not None:
        if (type(saved) is not dict or saved.get("scope") != ledger.scope or
                identity(schema, saved) != expect or type(saved.get("timings")) is not list):
            raise Diagnostic("E_SCOPE", "/saved", "pinned archive for this plan and instance", expect)
        timings = iter(saved["timings"])
    start = clock() if timings is None else None
    observations = []

    def elapsed():
        value = clock() - start if timings is None else next(timings, None)
        if type(value) is not int or value < (observations[-1] if observations else 0):
            raise Diagnostic("E_TIME", "/timings", "nondecreasing elapsed nanoseconds", value)
        observations.append(value)
        return value

    attempts = []
    sources = plan["sources"]
    for source in sources:
        began = elapsed()
        if began >= ledger.budget.submit:
            ledger.interrupt("timeout", began)
            break
        produce = _probe if source["kind"] == "probe" else _cover
        payload, used = produce(instance, layout, source["limit"])
        arrived = elapsed()
        if remaining is not None:
            # Reserve before the verifier can update either bound. Over-limit payloads
            # are regenerated on replay but never stored or counted as evidence.
            try:
                raw = Bounds(remaining, REPORT.depth-4, nodes).encode(payload, "/payload")
            except Diagnostic as exc:
                if exc.code != "E_BUDGET":
                    raise
                ledger.interrupt("exhausted", elapsed())
                attempts.append(dict(source=source["name"], kind=source["kind"], used=used,
                                     generation_ns=arrived-began, admission_ns=ledger.elapsed-arrived,
                                     check_ns=0, status="payload_limit"))
                break
            remaining -= len(raw)
            nodes -= _nodes(payload)
        ledger.receive(source["name"], ledger.scope, payload, arrived, elapsed)
        attempts.append(dict(source=source["name"], kind=source["kind"], used=used,
                             generation_ns=arrived-began, check_ns=ledger.elapsed-arrived,
                             status=ledger.events[-1]["status"]))
        if ledger.stop:
            break
    if not ledger.stop:
        ledger.interrupt("exhausted", ledger.elapsed)
    result = dict(ledger.report(), schema=schema, model=scope(instance, "one"), timings=observations,
                  attempts=attempts, pending=[s["name"] for s in sources[len(attempts):]],
                  timing="host_observed_soft_deadline", implementation="open")
    if remaining is not None:
        result["payload"] = dict(bytes_used=plan["payload_bytes"]-remaining, bytes_left=remaining,
                                 nodes_used=REPORT.nodes//4-nodes, nodes_left=nodes)
    if timings is not None and identity(schema, result) != expect:
        raise Diagnostic("E_REPLAY", "/saved", "recomputed attempts, bounds and timeline", "mismatch")
    return result
