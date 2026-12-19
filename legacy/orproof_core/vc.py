"""Lower a single-loop algorithm to guarded transfers with executable obligations."""
from dataclasses import dataclass

from .contracts import fields
from .ir import ALGORITHM, INT, BOOL, VECTOR, Expr, identifier, literal, parse, variable, value_type
from .model import identity, need
from .scheduling import jobs_of, lower_bound


@dataclass(frozen=True)
class Goal:
    name: str
    source: str
    context: tuple
    predicate: Expr

    def describe(self):
        return {
            "id": self.name,
            "source": self.source,
            "when": [x.text() for x in self.context],
            "prove": self.predicate.text(),
        }


@dataclass(frozen=True)
class Edge:
    action: object
    guard: Expr
    score: Expr
    target: object


@dataclass(frozen=True)
class Block:
    checks: tuple
    kind: str
    payload: object


@dataclass(frozen=True)
class Program:
    digest: str
    name: str
    inputs: dict
    facts: tuple
    entry: Block
    loop: Block
    goals: tuple
    scope: object


def parameters(model):
    inputs = {}
    for name, term in model.env.items():
        if term[0] == "num":
            inputs[name] = term[1]
        if term[0] == "array" and all(a[0] == "num" for a in term[1]):
            inputs[name] = tuple(a[1] for a in term[1])
    return inputs


def compile_program(model, obj, contract=None):
    """Acyclic paths inside a loop, cut at each back edge by the invariant."""
    need(type(obj) is dict, "E_SCHEMA: expected an algorithm object")
    digest = identity([obj, contract])
    obj = {"requires": {}, **obj}
    fields(
        obj,
        "schema name facts requires state while invariant decreases body return ensures",
        "algorithm",
    )
    need(obj["schema"] == ALGORITHM and identifier(obj["name"]), "E_PROGRAM: schema or name")
    need(obj["facts"] in ([], ["workload"]), "E_FACT: unsupported model facts")
    inputs = parameters(model)
    if obj["facts"]:
        need("B" not in model.env, "E_NAME: workload reserves B")
        inputs["B"] = lower_bound(jobs_of(model))
    reserved = {"result", "cost"}
    need(not reserved.intersection(inputs), "E_NAME: reserved result or cost")
    params = {k: variable(k, value_type(v)) for k, v in inputs.items()}

    def mapping(data, path, allow_empty=False):
        need(
            type(data) is dict and (data or allow_empty) and all(identifier(k) for k in data),
            f"E_PROGRAM {path}: expected named entries",
        )
        return data

    def fresh(name, env, path):
        need(
            identifier(name) and name not in env and name not in reserved,
            f"E_NAME {path}: invalid or shadowed name {name}",
        )

    requirements = {
        k: parse(value, params, "requires/" + k, BOOL)
        for k, value in mapping(obj["requires"], "requires", allow_empty=True).items()
    }
    initial = {}
    for k, source in mapping(obj["state"], "state").items():
        fresh(k, params, "state")
        initial[k] = parse(source, params, f"state/{k}")
    state = {k: variable(k, term.sort) for k, term in initial.items()}
    roots = {**params, **state}
    guard = parse(obj["while"], roots, "while", BOOL)
    rank = parse(obj["decreases"], roots, "decreases", INT)
    inv = {
        k: parse(s, roots, "invariant/" + k, BOOL)
        for k, s in mapping(obj["invariant"], "invariant").items()
    }
    # A host contract can only refer to immutable inputs, the result and its actual cost.
    output_vars = {"result": variable("result", VECTOR), "cost": variable("cost", INT)}

    def postconditions(spec, env, path):
        return {
            path + "/" + k: parse(s, {**env, **output_vars}, path + "/" + k, BOOL)
            for k, s in mapping(spec, path, allow_empty=path == "ensures").items()
        }

    post = postconditions(obj["ensures"], roots, "ensures")
    if contract is not None:
        fields(contract, "schema ensures", "host contract")
        need(contract["schema"] == "orproof.goal.v1", "E_SCHEMA: unknown host contract")
        post.update(postconditions(contract["ensures"], params, "contract"))
    goals = []

    def goal(key, src, context, predicate):
        need(len(goals) < 10000, "E_PROGRAM: too many expanded goals")
        item = Goal(key, src, context, predicate)
        goals.append(item)
        return item

    def defined(key, src, context, expr):
        return goal(key, src, context, Expr("defined", BOOL, (expr,)))

    def invariant(key, env, context):
        return tuple(
            goal(key + "." + k, "invariant/" + k, context, e.replace(env)) for k, e in inv.items()
        )

    def finish(key, src, env, context, value):
        plan = parse(value, env, src, VECTOR)
        checks = [goal(key + ".feasible", src, context, Expr("feasible", BOOL, (plan,)))]
        substitutions = {**env, "result": plan, "cost": Expr("cost", INT, (plan,))}
        for name, condition in post.items():
            checks.append(
                goal(
                    key + "." + name.replace("/", "."),
                    name,
                    context,
                    condition.replace(substitutions),
                )
            )
        return Block(tuple(checks), "return", plan)

    def statements(seq, path):
        need(
            type(seq) is list and all(type(stmt) is dict for stmt in seq),
            f"E_PROGRAM {path}: expected statement list",
        )
        return [(f"{path}/{i}", stmt) for i, stmt in enumerate(seq)]

    def lower(todo, env, context, key):
        checks = []
        while todo:
            (src, stmt), *todo = todo
            if "let" in stmt:
                fields(stmt, "let value", src)
                name = stmt["let"]
                fresh(name, env, src)
                value = parse(stmt["value"], env, src + "/value")
                checks.append(defined(key + ".let." + name, src, context, value))
                env = {**env, name: value}
            elif "update" in stmt:
                fields(stmt, "update", src)
                updates = {}
                for k, s in mapping(stmt["update"], src + "/update").items():
                    need(k in state, f"E_STATE {src}: cannot update {k}")
                    loc = src + "/update/" + k
                    updates[k] = parse(s, env, loc, state[k].sort)
                    checks.append(
                        defined(key + "." + loc.replace("/", "."), loc, context, updates[k])
                    )
                env = {**env, **updates}
            elif "if" in stmt:
                fields(stmt, "if then else", src)
                cond = parse(stmt["if"], env, src + "/if", BOOL)
                checks.append(defined(key + ".branch", src + "/if", context, cond))
                edges = []
                for label, test in (("then", cond), ("else", Expr("not", BOOL, (cond,)))):
                    branch = statements(stmt[label], src + "/" + label)
                    target = lower(branch + todo, env, context + (test,), key + "." + label)
                    edges.append(Edge(None, test, literal(0), target))
                return Block(tuple(checks), "branch", tuple(edges))
            elif "choose" in stmt:
                stmt = {"where": True, "prefer": 0, **stmt}
                fields(stmt, "choose in where prefer", src)
                name, actions = stmt["choose"], stmt["in"]
                fresh(name, env, src)
                need(
                    type(actions) is list
                    and actions
                    and all(type(i) is int for i in actions)
                    and len(set(actions)) == len(actions),
                    f"E_DOMAIN {src}: distinct integer choices required",
                )
                guards = []
                for action in actions:
                    local = {**env, name: literal(action)}
                    test = parse(stmt["where"], local, src + "/where", BOOL)
                    guards.append(test)
                    checks.append(
                        defined(f"{key}.{name}.{action}.guard", src + "/where", context, test)
                    )
                checks.append(
                    goal(
                        key + "." + name + ".enabled",
                        src + "/where",
                        context,
                        Expr("or", BOOL, tuple(guards)),
                    )
                )
                edges = []
                for action, test in zip(actions, guards):
                    child = f"{key}.{name}.{action}"
                    local = {**env, name: literal(action)}
                    score = parse(stmt["prefer"], local, src + "/prefer", INT)
                    ok = Expr(
                        "or", BOOL, (Expr("not", BOOL, (test,)), Expr("defined", BOOL, (score,)))
                    )
                    checks.append(goal(child + ".score", src + "/prefer", context, ok))
                    target = lower(todo, local, context + (test,), child)
                    edges.append(Edge(action, test, score, target))
                return Block(tuple(checks), "choose", tuple(edges))
            elif "return" in stmt:
                fields(stmt, "return", src)
                exit_block = finish(key + ".return", src + "/return", env, context, stmt["return"])
                return Block(tuple(checks) + exit_block.checks, "return", exit_block.payload)
            else:
                raise ValueError(f"E_PROGRAM {src}: unknown statement")
        checks.extend(invariant(key + ".preserve", env, context))
        for name, original in state.items():
            if original.sort == VECTOR:
                size = Expr("len", INT, (original,))
                next_size = Expr("len", INT, (env[name],))
                checks.append(
                    goal(
                        key + ".length." + name,
                        "state/" + name,
                        context,
                        Expr("==", BOOL, (size, next_size)),
                    )
                )
        after = rank.replace(env)
        checks.append(
            goal(
                key + ".decrease",
                "decreases",
                context,
                Expr(
                    "and",
                    BOOL,
                    (Expr(">=", BOOL, (after, literal(0))), Expr("<", BOOL, (after, rank))),
                ),
            )
        )
        return Block(tuple(checks), "next", {k: env[k] for k in state})

    requirements = tuple(
        goal("requires." + k, "requires/" + k, (), v) for k, v in requirements.items()
    )
    init = tuple(defined("init.state." + k, "state/" + k, (), v) for k, v in initial.items())
    entry = Block(requirements + init + invariant("init", initial, ()), "next", initial)
    base = tuple(inv.values())
    condition = defined("loop.guard", "while", base, guard)
    positive = goal("loop.rank", "decreases", base + (guard,), Expr(">=", BOOL, (rank, literal(0))))
    body = lower(statements(obj["body"], "body"), roots, base + (guard,), "loop")
    body = Block((positive,) + body.checks, body.kind, body.payload)
    done = Expr("not", BOOL, (guard,))
    exit_block = finish("exit", "return", roots, base + (done,), obj["return"])
    loop = Block(
        (condition,),
        "branch",
        (Edge(None, guard, literal(0), body), Edge(None, done, literal(0), exit_block)),
    )
    need(len({g.name for g in goals}) == len(goals), "E_PROGRAM: ambiguous goal identifiers")
    return Program(
        digest, obj["name"], inputs, tuple(obj["facts"]), entry, loop, tuple(goals), model.scope
    )
