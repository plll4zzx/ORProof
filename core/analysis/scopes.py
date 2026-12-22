"""Inspect requested semantics before dispatch. No inspection result is a program proof."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import prod

from core.math import Diagnostic, NUMERIC, canonical, elaborate, fields, identity, require_kind, scalar

SCHEMA = "orproof.scope.v1"
DIRECTIONS = ("minimize", "maximize")


def need(test, path, expected, actual, code="E_SCOPE"):
    if not test:
        raise Diagnostic(code, path, expected, actual)


def labels(names, path):
    need(type(names) is list and names and all(type(s) is str and s.isidentifier() for s in names)
         and len(set(names)) == len(names), path, "nonempty distinct identifiers", names)
    return names


def array(values, path, maximum=256):
    need(type(values) is list and 1 <= len(values) <= maximum, path, f"1..{maximum} elements", "invalid size")
    return values


def direction(value, path):
    need(value in DIRECTIONS, path, DIRECTIONS, value)
    return value


def objective(node, types, path):
    # Only bounded pointwise expressions are admissible in this inspection.
    stack = [node]
    count = 0
    while stack:
        item = stack.pop()
        count += 1
        need(count <= 128, path, "up to 128 expression nodes", count, "E_BUDGET")
        if type(item) is list:
            need(len(item) == 3 and item[0] in ("+", "-", "*", "min", "max"), path,
                 "pointwise arithmetic", "unsupported operation", "E_CAPABILITY")
            stack.extend(item[1:])
    result = elaborate(node, types, path)
    require_kind(result, NUMERIC)
    return result


def _polynomial(spec, candidate):
    fields(spec, "/model", ("kind", "variable", "interval", "coefficients", "direction", "claim", "convexity", "stop"))
    labels([spec["variable"]], "/model/variable")
    sense = direction(spec["direction"], "/model/direction")
    interval = array(spec["interval"], "/model/interval", 2)
    need(len(interval) == 2, "/model/interval", "two closed endpoints or null for infinity", interval)
    lo, hi = (None if v is None else scalar("Rat", v, "/model/interval") for v in interval)
    need(lo is None or hi is None or lo <= hi, "/model/interval", "ordered interval", interval)
    coefficients = [scalar("Rat", c, f"/model/coefficients/{i}")
                    for i, c in enumerate(array(spec["coefficients"], "/model/coefficients", 65))]
    while len(coefficients) > 1 and coefficients[-1] == 0:
        coefficients.pop()
    degree = len(coefficients)-1
    need(spec["claim"] in ("stationary", "local", "global"), "/model/claim", "specific quantifier", spec["claim"])
    need(spec["convexity"] in ("unspecified", "required"), "/model/convexity", "convexity requirement", spec["convexity"])
    gaps = ["real_optimization_backend", "formal_real_certificate"]
    curvature = "not_requested"
    if spec["convexity"] == "required":
        curvature = "open"
        if lo is not None and lo == hi:
            curvature = "singleton"
        elif degree <= 2:
            need(degree < 2 or coefficients[2] >= 0, "/model/coefficients/2",
                 "convex quadratic", "negative curvature", "E_CONVEXITY")
            curvature = "nonnegative_second_derivative"
        else:
            gaps.append("convexity_certificate")
    stop = spec["stop"]
    if stop is not None:
        fields(stop, "/model/stop", ("metric", "tolerance", "iterations"))
        need(stop["metric"] in ("residual", "objective_gap"), "/model/stop/metric",
             "residual or objective_gap", stop["metric"])
        need(scalar("Rat", stop["tolerance"], "/model/stop/tolerance") >= 0 and
             scalar("Nat", stop["iterations"], "/model/stop/iterations") > 0,
             "/model/stop", "nonnegative tolerance and positive budget", stop)
        gaps.append("iteration_and_stopping_evidence")
    result = dict(domain="Real", coefficients=canonical(coefficients), interval=canonical([lo, hi]),
                  degree=degree, convexity=curvature, claim=spec["claim"], direction=sense, stop=stop)
    if candidate is not None:
        fields(candidate, "/candidate", ("point", "comparators"))

        def evaluate(raw):
            x = scalar("Rat", raw, "/candidate/point")
            need((lo is None or lo <= x) and (hi is None or x <= hi),
                 "/candidate/point", "point inside interval", raw)
            value = derivative = Fraction(0)
            for a in reversed(coefficients):
                derivative, value = derivative*x+value, value*x+a
            return value, derivative

        value, derivative = evaluate(candidate["point"])
        points = candidate["comparators"]
        need(type(points) is list and len(points) <= 256, "/candidate/comparators", "finite comparison list", "invalid")
        alternatives = [(v, evaluate(v)[0]) for v in points]
        better = next((x for x, y in alternatives if (y < value if sense == "minimize" else y > value)), None)
        result.update(value=canonical(value), derivative=canonical(derivative), stationary=derivative == 0,
                      better_point=better, global_status="refuted" if better is not None else "open")
    return result, gaps


@dataclass(frozen=True)
class HistoryDomain:
    paths: list
    masses: list
    groups: dict
    axes: list
    dimensions: list
    size: int
    terms: list
    signs: list

    def score(self, policy):
        values = []
        for term, sign in zip(self.terms, self.signs):
            costs = [term.evaluate(dict(path, **d)) for path, d in zip(self.paths, policy)]
            if self.masses:
                values.append(sum(p*v for p, v in zip(self.masses, costs)))
            else:
                values.append(Fraction(max(costs) if sign == 1 else min(costs)))
        return tuple(values)


def history_domain(spec):
    """Validate and partition the information sets without solving the model."""
    fields(spec, "/model", ("kind", "observations", "histories", "decisions", "objectives",
                           "order", "request", "aggregation", "adversary"))
    obs = spec["observations"]
    choices = spec["decisions"]
    need(type(obs) is dict and type(choices) is dict, "/model", "typed fields", "invalid")
    labels([*obs, *choices], "/model/symbols")
    need(obs and choices, "/model", "observations and decisions", "empty")
    for k, stage in obs.items():
        scalar("Nat", stage, "/model/observations/"+k)
    need(spec["aggregation"] in ("expectation", "worst_case"), "/model/aggregation",
         "expectation or worst_case", spec["aggregation"])
    expectation = spec["aggregation"] == "expectation"
    need(spec["adversary"] == ("none" if expectation else "listed_histories"),
         "/model/adversary", "explicit compatible information model", spec["adversary"])
    rows = array(spec["histories"], "/model/histories")
    paths, masses = [], []
    for i, row in enumerate(rows):
        loc = f"/model/histories/{i}"
        fields(row, loc, ("values", "probability") if expectation else ("values",))
        fields(row["values"], loc+"/values", obs)
        paths.append({k: scalar("Int", v, loc+"/values/"+k) for k, v in row["values"].items()})
        if expectation:
            p = scalar("Rat", row["probability"], loc+"/probability")
            need(p >= 0, loc+"/probability", "nonnegative", row["probability"])
            masses.append(p)
    if expectation:
        need(sum(masses) == 1, "/model/histories", "total probability exactly one",
             canonical(sum(masses)), "E_MASS")
    # One variable per information set, not per future history.
    groups, axes, dimensions = {}, [], []
    for k, desc in choices.items():
        loc = "/model/decisions/"+k
        fields(desc, loc, ("stage", "values", "irrevocable"))
        stage = scalar("Nat", desc["stage"], loc+"/stage")
        need(desc["irrevocable"] is True, loc+"/irrevocable", "committed decision", desc["irrevocable"])
        allowed = [scalar("Int", v, loc+"/values") for v in array(desc["values"], loc+"/values")]
        need(len(set(allowed)) == len(allowed), loc+"/values", "distinct values", allowed)
        seen = sorted(s for s, when in obs.items() if when <= stage)
        partition = {}
        for i, path in enumerate(paths):
            prefix = tuple(path[s] for s in seen)
            partition.setdefault(prefix, []).append(i)
        groups[k] = dict(visible=seen, classes=list(partition.values()), stage=stage)
        for indices in partition.values():
            axes.append((k, indices))
            dimensions.append(allowed)
    size = prod(map(len, dimensions))
    need(size*len(paths) <= 65536 and size <= 1024, "/model/decisions",
         "finite policy enumeration budget", size, "E_BUDGET")
    types = {k: "Int" for k in [*obs, *choices]}
    terms, signs = [], []
    for i, item in enumerate(array(spec["objectives"], "/model/objectives", 16)):
        loc = f"/model/objectives/{i}"
        fields(item, loc, ("direction", "term"))
        signs.append(1 if direction(item["direction"], loc+"/direction") == "minimize" else -1)
        terms.append(objective(item["term"], types, loc+"/term"))
    vector = len(terms) > 1
    need(spec["order"] == ("pareto" if vector else "scalar"), "/model/order", "declared comparison", spec["order"])
    requests = ("efficient_point", "complete_front") if vector else ("optimum",)
    need(spec["request"] in requests, "/model/request", requests, spec["request"])

    return HistoryDomain(paths, masses, groups, axes, dimensions, size, terms, signs)


def _histories(spec, candidate):
    domain = history_domain(spec)
    paths, choices, groups = domain.paths, spec["decisions"], domain.groups
    image = {}
    for sample in product(*domain.dimensions):
        policy = [{} for _ in paths]
        for (k, indices), v in zip(domain.axes, sample):
            for i in indices:
                policy[i][k] = v
        image.setdefault(domain.score(policy), policy)

    def dominates(a, b):
        return a != b and all(s*x <= s*y for x, y, s in zip(a, b, domain.signs))

    front = [v for v in image if not any(dominates(w, v) for w in image)]
    if candidate is not None:
        fields(candidate, "/candidate", ("policies",))
        submitted = []
        for k, policy in enumerate(array(candidate["policies"], "/candidate/policies", 1024)):
            loc = f"/candidate/policies/{k}"
            need(type(policy) is list and len(policy) == len(paths), loc, "one decision per path", "mismatch")
            for i, d in enumerate(policy):
                fields(d, loc+f"/{i}", choices)
                for name, value in d.items():
                    need(type(value) is int and value in choices[name]["values"], loc+f"/{i}/"+name,
                         "allowed decision", value)
            for name, info in groups.items():
                for indices in info["classes"]:
                    need(len({policy[i][name] for i in indices}) == 1, loc+"/"+name,
                         "one decision on equal prefixes", indices, "E_FUTURE")
            v = domain.score(policy)
            need(v in front, loc, "undominated objective", canonical(v), "E_DOMINATED")
            submitted.append(v)
        if spec["request"] == "complete_front":
            need(set(submitted) == set(front), "/candidate/policies", "all undominated vectors",
                 canonical([v for v in front if v not in submitted]), "E_COVERAGE")
    return dict(information=groups, policies=domain.size, aggregation=spec["aggregation"], request=spec["request"],
                mass=canonical(sum(domain.masses)) if domain.masses else None, objectives=[t.key() for t in domain.terms],
                front=[dict(value=canonical(v), witness=image[v]) for v in front],
                candidate="checked" if candidate is not None else "absent"), [
                    "general_distribution_or_adversary", "formal_policy_proof"]


@dataclass(frozen=True)
class StageDomain:
    states: list
    initial: str
    minimize: bool
    stages: list
    terminal: dict

    def backward(self):
        choose = min if self.minimize else max
        tables, policies = [self.terminal], []
        for layer in reversed(self.stages):
            current, policy = {}, {}
            for s, edges in layer.items():
                scores = {a: gain + tables[-1][v] for a, (gain, v) in edges.items()}
                action = choose(scores, key=scores.get)
                current[s], policy[s] = scores[action], action
            tables.append(current)
            policies.append(policy)
        return tables[::-1], policies[::-1]

    def walk(self, select):
        state, total, path = self.initial, Fraction(0), []
        for i, stage in enumerate(self.stages):
            action = select(i, state)
            need(type(action) is str and action in stage[state], f"/candidate/actions/{i}",
                 "allowed action at recovered state", action, "E_RECOVERY")
            gain, dest = stage[state][action]
            path.append((state, action, dest, gain))
            state = dest
            total += gain
        return path, total + self.terminal[state]

    def submission(self, candidate, optimum):
        fields(candidate, "/candidate", ("actions", "value"))
        actions = candidate["actions"]
        need(type(actions) is list and len(actions) == len(self.stages), "/candidate/actions",
             "one action per stage", "mismatch", "E_RECOVERY")
        path, reward = self.walk(lambda i, _: actions[i])
        need(reward == scalar("Rat", candidate["value"], "/candidate/value") == optimum,
             "/candidate/value", "recovered value equals optimum", canonical(reward), "E_RECOVERY")
        return path


def stage_domain(spec):
    """Parse the available transitions without computing any cost-to-go."""
    fields(spec, "/model", ("kind", "states", "initial", "stages", "terminal", "direction", "recovery"))
    names = labels(array(spec["states"], "/model/states"), "/model/states")
    stages = array(spec["stages"], "/model/stages", 128)
    initial = spec["initial"]
    need(initial in names, "/model/initial", "declared state", initial)
    need(spec["recovery"] == "actions", "/model/recovery", "actions", spec["recovery"])
    minimize = direction(spec["direction"], "/model/direction") == "minimize"
    fields(spec["terminal"], "/model/terminal", names)
    terminal = {s: scalar("Rat", v, "/model/terminal/"+s) for s, v in spec["terminal"].items()}
    transitions = []
    for i, stage in enumerate(stages):
        loc = f"/model/stages/{i}"
        available = {s: {} for s in names}
        for j, edge in enumerate(array(stage, loc, 4096)):
            here = loc+f"/{j}"
            fields(edge, here, ("state", "action", "next", "reward"))
            a, u, v = edge["action"], edge["state"], edge["next"]
            need(u in names and v in names, here, "declared endpoints", [u, v])
            need(type(a) is str and a.isidentifier() and a not in available[u], here, "unique action", a)
            available[u][a] = (scalar("Rat", edge["reward"], here+"/reward"), v)
        need(all(available.values()), loc, "at least one action per state", "missing", "E_COVERAGE")
        transitions.append(available)
    return StageDomain(names, initial, minimize, transitions, terminal)


def _recurrence(spec, candidate):
    domain = stage_domain(spec)
    tables, policies = domain.backward()
    path, optimum = domain.walk(lambda i, s: policies[i][s])
    if candidate is not None:
        domain.submission(candidate, optimum)
    return dict(value=canonical(optimum), actions=[a for _, a, _, _ in path], states=domain.states,
                tables=[{k: canonical(v) for k, v in layer.items()} for layer in tables],
                candidate="checked" if candidate is not None else "absent"), [
                    "state_sufficiency_for_original_problem", "formal_recurrence"]


def _decomposition(spec, candidate):
    fields(spec, "/model", ("kind", "master", "subproblems", "coupling", "direction", "bound"))
    master, parts = spec["master"], spec["subproblems"]
    need(type(master) is dict and type(parts) is dict, "/model", "named components", "invalid")
    facilities = labels(array(list(master), "/model/master"), "/model/master")
    customers = labels(array(list(parts), "/model/subproblems"), "/model/subproblems")
    need(spec["coupling"] == "shared_capacity", "/model/coupling", "shared_capacity", spec["coupling"])
    need(spec["direction"] == "minimize" and spec["bound"] == "lower", "/model/bound",
         "lower bound for cost minimization", spec["bound"])
    capacity, fixed, demand, costs = {}, {}, {}, {}
    for k, row in master.items():
        loc = "/model/master/"+k
        fields(row, loc, ("capacity", "fixed"))
        capacity[k] = scalar("Nat", row["capacity"], loc+"/capacity")
        fixed[k] = scalar("Rat", row["fixed"], loc+"/fixed")
    for k, row in parts.items():
        loc = "/model/subproblems/"+k
        fields(row, loc, ("demand", "cost"))
        demand[k] = scalar("Nat", row["demand"], loc+"/demand")
        fields(row["cost"], loc+"/cost", facilities)
        costs[k] = {f: scalar("Rat", v, loc+"/cost/"+f) for f, v in row["cost"].items()}
    result = dict(master=facilities, subproblems=customers, coupling=spec["coupling"],
                  lower_bound="open", candidate="absent")
    if candidate is not None:
        fields(candidate, "/candidate", ("open", "parts", "claim", "value"))
        need(candidate["claim"] == "feasible", "/candidate/claim", "primal recovery only",
             candidate["claim"], "E_CAPABILITY")
        fields(candidate["open"], "/candidate/open", facilities)
        fields(candidate["parts"], "/candidate/parts", customers)
        used = dict.fromkeys(facilities, 0)
        total = Fraction(0)
        for f, value in candidate["open"].items():
            need(type(value) is int and value in (0, 1), "/candidate/open/"+f, "binary", value)
            total += value*fixed[f]
        for k, row in candidate["parts"].items():
            loc = "/candidate/parts/"+k
            fields(row, loc, ("status", "flow"))
            need(row["status"] == "feasible", loc+"/status", "completed witness", row["status"], "E_OPEN")
            fields(row["flow"], loc+"/flow", facilities)
            for f, value in row["flow"].items():
                used[f] += scalar("Nat", value, loc+"/flow/"+f)
                total += value*costs[k][f]
            need(sum(row["flow"].values()) == demand[k], loc, "full demand", "mismatch", "E_RECOVERY")
        for f in facilities:
            need(used[f] <= capacity[f]*candidate["open"][f], "/candidate/open/"+f,
                 "joint capacity", used[f], "E_COUPLING")
        need(total == scalar("Rat", candidate["value"], "/candidate/value"), "/candidate/value",
             "fixed and variable cost", canonical(total), "E_RECOVERY")
        result.update(used=used, cost=canonical(total), candidate="feasible")
    return result, ["valid_dual_cuts", "certified_pricing", "parallel_execution"]


def inspect_scope(scope, candidate=None):
    fields(scope, "", ("schema", "model"))
    need(scope["schema"] == SCHEMA, "/schema", SCHEMA, scope["schema"], "E_SCHEMA")
    model = scope["model"]
    kind = model.get("kind") if type(model) is dict else None
    readers = {"polynomial": _polynomial, "histories": _histories,
               "recurrence": _recurrence, "decomposition": _decomposition}
    need(type(kind) is str and kind in readers, "/model/kind", list(readers), kind, "E_CAPABILITY")
    result, gaps = readers[kind](model, candidate)
    return dict(schema="orproof.scope-report.v1", status="inspected", scope=identity(SCHEMA, scope),
                model=model, candidate_ref=None if candidate is None else identity("candidate", candidate),
                result=result, gaps=gaps, evidence="exact_finite_checks", formal="open",
                program="not_compiled", transfer="open", publication="withheld")
