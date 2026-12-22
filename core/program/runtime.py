"""Concrete small-step execution, prefix exploration and independent trace replay."""
from dataclasses import dataclass, field
from time import perf_counter_ns

from core.contracts import check_exit, violation
from core.math import Diagnostic, Vector, canonical, identity, scalar
from .lower import SEARCH_OPS
from .search import Frontier
from .cost import Meter
from .stream import Stream
from .oracles import call as call_oracle
from .implementation import binding


@dataclass
class Frame:
    proc: object
    env: dict
    pc: int
    target: str = ""
    loops: dict = field(default_factory=dict)
    rank: object = None


class _Fork(Exception):
    def __init__(self, actions):
        self.actions = actions


class _Machine:
    def __init__(self, program, task, instance, arrived, actions, explore, fuel):
        self.procs = {p.name: p for p in program.procedures}
        self.task = task
        self.instance, self.frontier = instance, None
        self.inputs = dict(instance.parameters)
        self.observed, self.cache = set(), {}
        self.stream = None
        self.arrived, self.trace, self.actions = {}, [], []
        self.plan, self.explore, self.fuel = actions, explore, fuel
        self.stack = []
        self.meter = Meter()
        self.counts = self.meter.totals
        if type(arrived) is not dict:
            raise Diagnostic("E_TYPE", "/arrived", "visible prefix lengths", arrived)
        fields = {o.field for o in task.computation.observations if o.when == "arrival"}
        for name, n in arrived.items():
            if name not in fields or type(n) is not int or not 0 <= n <= len(self.inputs[name]):
                raise Diagnostic("E_VISIBILITY", "/arrived", "valid visible prefix", [name, n])
        self.arrived = {name: arrived.get(name, 0) for name in sorted(fields)}
        if task.computation.stream is not None:
            self.stream = Stream(task.computation, instance, arrived)
            self.arrived = self.stream.visible
        self.limits = dict(task.computation.limits)
        if task.contract.steps is not None:
            limit = self.limits.get("steps")
            self.limits["steps"] = min(limit, task.contract.steps) if limit is not None else task.contract.steps

    def spend(self, path, amount=1):
        self.fuel -= amount
        if self.fuel < 0:
            raise Diagnostic("E_FUEL", path, "more host work budget", "exhausted")

    def charge(self, unit, path, n=1):
        self.meter.add(unit, path, n)
        limit = self.limits.get(unit)
        if limit is not None and self.counts[unit] > limit:
            raise Diagnostic("E_RESOURCE", path, {unit: limit}, self.counts.copy())

    def observe(self, t, index):
        if t.op == "maximum" and index is not None:
            self.charge("comparisons", t.path, index)
            return
        self.spend(t.path)
        if t.op in ("<", "<=", "==", "min", "max"):
            self.charge("comparisons", t.path)
        if t.op not in ("at", "global"):
            return
        source = t.args[0] if t.op == "at" else t
        name = source.value
        if name in self.inputs:
            self.task.computation.require_read(name, t.path, position=index, arrived=self.arrived.get(name))
            self.observed.add(name)
            self.trace[-1].setdefault("observations", []).append([name, index])
        count = len(self.inputs[name]) if (index is None and isinstance(t.kind, Vector)
                                           and name in self.inputs) else 1
        self.charge("reads", t.path, count)

    def evaluate(self, term, env):
        return term.evaluate(env, observe=self.observe)

    def require(self, terms, env, code):
        for term in terms:
            if not self.evaluate(term, env):
                raise Diagnostic(code, term.path, True, False)

    def push(self, proc, actual, target, recursive=False):
        env = self.inputs.copy()
        for (slot, kind), value in zip(proc.params, actual):
            env[slot] = scalar(kind, value, "/arguments")
        self.require(proc.requires, env, "E_PRE")
        rank = None
        if proc.decreases is not None:
            rank = self.evaluate(proc.decreases, env)
            prev = self.stack[-1].rank if recursive else None
            if rank < 0 or prev is not None and rank >= prev:
                raise Diagnostic("E_RANK", proc.decreases.path, ["natural below", prev], rank)
        self.stack.append(Frame(proc, env, proc.entry, target, rank=rank))
        self.meter.calls[proc.name] += 1

    def update(self, b, env, event):
        # Both the address and the RHS see the old environment. Commit only after validation.
        locations, indexed, writes = set(), [], {}
        for slot, index, expr in b.args:
            pos = self.evaluate(index, env) if index is not None else None
            if pos is not None and not 0 <= pos < len(env[slot]):
                raise Diagnostic("E_INDEX", index.path, len(env[slot]), pos)
            if (slot, pos) in locations:
                raise Diagnostic("E_ALIAS", b.path, "disjoint destinations", [slot, pos])
            locations.add((slot, pos))
            value = self.evaluate(expr, env)
            if pos is None:
                if isinstance(value, (list, tuple)):
                    self.spend(b.path, len(value))
                    value = list(value)
                writes[slot] = value
            else:
                self.charge("vector_updates", b.path)
                indexed.append((slot, pos, value))
            event.setdefault("assignments", []).append([slot, pos, canonical(value)])
            self.charge("writes", b.path, len(value) if isinstance(value, list) else 1)
        # Every local vector owns its storage. Full vector bindings and assignments
        # copy values, so an indexed commit cannot mutate another slot or the inputs.
        for slot, pos, value in indexed:
            env[slot][pos] = value
        env.update(writes)

    def choose(self, b, frame, event):
        slot, size, guard, score, fallback = b.args
        env = frame.env
        allowed, best, best_score = [], None, None
        candidate = env.copy()
        for i in range(self.evaluate(size, env)):
            self.spend(b.path)
            candidate[slot] = i
            if self.evaluate(guard, candidate):
                value = self.evaluate(score, candidate)
                if allowed:
                    self.charge("comparisons", b.path)
                if not allowed or value < best_score:
                    best, best_score = i, value
                allowed.append(i)
        event.update(allowed=allowed, preferred=best)
        if not allowed:
            if not fallback:
                raise Diagnostic("E_NO_ACTION", b.path, "nonempty choices or fallback", [])
            frame.pc = b.alternate
            event["fallback"] = True
            return
        domain = allowed if self.task.contract.actions == "all" else [best]
        if len(self.actions) < len(self.plan):
            selected = self.plan[len(self.actions)]
            if type(selected) is not int or selected not in domain:
                raise Diagnostic("E_ACTION", b.path, domain, selected)
        elif self.explore and len(domain) > 1:
            raise _Fork(domain)
        else:
            selected = best
        self.charge("writes", b.path)
        self.actions.append(selected)
        event["action"] = env[slot] = selected

    def execute(self, main):
        self.task.computation.check_budget(self.counts)
        self.push(main, (), "")
        while self.stack:
            f = self.stack[-1]
            env, pc = f.env, f.pc
            b = f.proc.blocks[pc]
            op, args = b.op, b.args
            self.spend(b.path)
            event = dict(procedure=f.proc.name, block=pc, op=op, depth=len(self.stack))
            self.trace.append(event)
            if op == "phase":
                self.meter.phase = args[0]
            self.charge("steps", b.path)
            if self.frontier is not None and len(self.stack) == 1:
                left = (self.limits.get("steps") or 0) - self.counts["steps"]
                self.frontier.set_fields(env, left=max(0, left))
            f.pc = b.next
            if op == "phase":
                event["phase"] = self.meter.phase
            elif op in ("query", "memo"):
                call_oracle(self, b, env, event)
            elif op == "commit":
                if self.stream is None:
                    raise Diagnostic("E_PROTOCOL", b.path, "stream computation model", "snapshot")
                index, value = (self.evaluate(t, env) for t in args[1:])
                self.charge("writes", b.path)
                self.stream.commit(args[0], index, value, b.path, event)
                self.arrived = self.stream.visible
            elif op == "frontier":
                self.frontier = Frontier(self, b, env)
            elif op in SEARCH_OPS:
                output = self.frontier.step(self, b, env, event)
                if output is not None:
                    return output
            elif op in ("let", "state"):
                slot, expr, size = args
                n = self.evaluate(size, env) if size is not None else None
                value = self.evaluate(expr, env)
                if n is not None:
                    self.spend(b.path, n)
                    value = [value] * n
                elif isinstance(value, (list, tuple)):
                    self.spend(b.path, len(value))
                    value = list(value)
                self.charge("writes", b.path, len(value) if isinstance(value, list) else 1)
                if isinstance(value, list):
                    self.meter.allocate(len(value) - len(env.get(slot, ())))
                env[slot] = value
            elif op == "update":
                self.update(b, env, event)
            elif op == "if":
                event["taken"] = self.evaluate(args[0], env)
                if not event["taken"]:
                    f.pc = b.alternate
            elif op == "while":
                guard, inv, rank = args
                self.require(inv, env, "E_INVARIANT")
                value = self.evaluate(rank, env)
                if value < 0 or pc in f.loops and value >= f.loops[pc]:
                    raise Diagnostic("E_RANK", rank.path, ["natural below", f.loops.get(pc)], value)
                event.update(rank=value, taken=self.evaluate(guard, env))
                if event["taken"]:
                    f.loops[pc] = value
                else:
                    f.loops.pop(pc, None)
                    f.pc = b.alternate
            elif op == "choose":
                self.choose(b, f, event)
            elif op == "assert":
                self.require(args, env, "E_ASSERT")
            elif op == "hole":
                raise Diagnostic("E_HOLE", b.path, "statement", args[0])
            elif op == "call":
                slot, name, params, recursive = args
                self.push(self.procs[name], [self.evaluate(t, env) for t in params], slot, recursive)
            elif op == "return":
                if len(self.stack) == 1:
                    return dict(kind="solution", point={k: canonical(self.evaluate(t, env)) for k, t in args})
                result = scalar(f.proc.result, self.evaluate(args[0], env), b.path)
                self.require(f.proc.ensures, dict(env, result=result), "E_POST")
                self.stack.pop()
                self.meter.allocate(-sum(len(v) for k, v in env.items()
                                         if k.startswith("@") and isinstance(v, list)))
                self.charge("writes", b.path)
                self.stack[-1].env[f.target] = result
                event["value"] = canonical(result)
            else:
                raise Diagnostic("E_STATEMENT", b.path, "known instruction", op)


def _execution(program, task, instance, arrived, actions, fork, fuel, limit, timing=None):
    task.contract.require_instance(instance)
    subject = program.bind(task)
    if type(fuel) is not int or fuel <= 0:
        raise Diagnostic("E_BUDGET", "/fuel", "positive host budget", fuel)
    m = _Machine(program, task, instance, {} if arrived is None else arrived, actions, fork, fuel)
    result = dict(schema="orproof.program-execution.v3", instance=instance.id, subject=subject.id, program=program.id,
                  implementation=binding(program, task),
                  task=task.id, selector=subject.selector, arrived=m.arrived, actions=m.actions,
                  trace=m.trace, counts=m.counts, scope="single_execution", family="open", coverage="open",
                  evidence=dict(execution="interpreter", exit="exact_finite", program_theorem="open",
                                cost="orproof.cost.v1", membership="open"))
    if timing is not None:
        start = perf_counter_ns()
    if m.stream is not None:
        result["commitments"] = m.stream.rounds
    try:
        output = m.execute(program.procedures[0])
        if m.stream is not None:
            m.stream.check_output(output)
        if timing is not None:
            timing["execute"] = perf_counter_ns() - start
            start = perf_counter_ns()
        result["output"] = output
        if "certificate" in output:
            result["evidence"]["exit"] = "box_cover"
        checked = check_exit(task.contract, instance, output, limit=limit)
        if timing is not None:
            timing["check_exit"] = perf_counter_ns() - start
        result["exit"] = checked
        result["status"] = {"exit_checked": "execution_checked", "refuted": "counterexample"}.get(
            checked["status"], checked["status"])
        if "goals" in checked and task.guarantee.kind != "feasible":
            detail = checked["goals"][task.target]
            if detail["status"] != "blocked":
                if task.guarantee.kind == "optimal":
                    benchmark = detail.get("objective", checked["objective"])
                elif task.guarantee.kind == "nonworse":
                    benchmark = detail["benchmark"]
                else:
                    benchmark = detail["value"]
                ref = scalar("Rat", benchmark, "/benchmark")
                cost = scalar("Rat", checked["objective"], "/objective")
                result["violation"] = canonical(violation(task.guarantee, checked["direction"], cost, ref))
    except _Fork as branch:
        return [tuple(m.actions) + (a,) for a in branch.actions]
    except Diagnostic as exc:
        if timing is not None:
            timing["check_exit" if "output" in result else "execute"] = perf_counter_ns() - start
        if exc.code == "E_ACTION":
            raise
        status = {"E_FUEL": "unknown", "E_HOLE": "blocked", "E_UNMETERED": "blocked",
                  "E_ORACLE": "blocked", "E_CHARGES": "blocked", "E_ORACLE_ANSWER": "blocked",
                  "E_ORACLE_FAILURE": "unknown", "E_ORACLE_TIMEOUT": "unknown",
                  "E_BUDGET": "unknown"}.get(exc.code, "execution_error")
        result.update(status=status, diagnostic=exc.record())
        if m.frontier is not None and "output" not in result:
            result["interrupted_search"] = m.frontier.ledger.snapshot()
    if len(actions) > len(m.actions):
        raise Diagnostic("E_ACTION", "/actions", len(m.actions), len(actions))
    result["cost"] = m.meter.report(instance, task.computation, m.trace)
    return result


def run(program, task, instance, *, arrived=None, fuel=100000, limit=100000):
    return _execution(program, task, instance, arrived, (), False, fuel, limit)


def profile(program, task, instance, *, arrived=None, fuel=100000, limit=100000):
    """Elapsed times are measurements only and never trusted as part of a trace."""
    timing = {"execute": None, "check_exit": None}
    record = _execution(program, task, instance, arrived, (), False, fuel, limit, timing)
    return dict(schema="orproof.profile.v1", status=record["status"], wall_ns=timing, execution=record)


def replay(program, task, instance, record, *, arrived=None, fuel=100000, limit=100000):
    if type(record) is not dict or type(record.get("actions")) is not list:
        raise Diagnostic("E_EVIDENCE", "/actions", "execution with action list", "missing")
    rebuilt = _execution(program, task, instance, arrived, record["actions"], False, fuel, limit)
    if record.get("schema") in ("orproof.execution.v1", "orproof.program-execution.v2"):
        rebuilt.pop("implementation")
        rebuilt["schema"] = record["schema"]
    if record.get("schema") == "orproof.execution.v1":
        # Compare an old program receipt only at its original level of detail.
        rebuilt.pop("cost")
        rebuilt["counts"] = {k: rebuilt["counts"][k] for k in ("steps", "reads", "writes", "comparisons")}
        rebuilt["evidence"]["cost"] = "instrumented_blocks.v1"
    for key in sorted(set(record) | set(rebuilt)):
        if key not in record or key not in rebuilt or identity("trace", record[key]) != identity("trace", rebuilt[key]):
            raise Diagnostic("E_EVIDENCE", "/" + key, "reconstructed execution field", "mismatch")
    return rebuilt


def explore(program, task, instance, *, arrived=None, fuel=100000, limit=100000, paths=1000):
    """Replay every reachable choice prefix. No state merging or pruning by score."""
    if type(paths) is not int or paths <= 0:
        raise Diagnostic("E_BUDGET", "/paths", "positive path limit", paths)
    queue, leaves = [()], []
    while queue and len(leaves) < paths:
        result = _execution(program, task, instance, arrived, queue.pop(), True, fuel, limit)
        if type(result) is list:
            queue.extend(reversed(result))
        else:
            leaves.append(result)
    statuses = {x["status"] for x in leaves}
    complete = not queue and not statuses.intersection({"unknown", "blocked", "execution_error"})
    outcome = next((s for s in ("counterexample", "execution_error", "blocked", "unknown", "partial_checked")
                    if s in statuses),
                   "instance_checked" if complete else "unknown")
    return dict(schema="orproof.exploration.v1", status=outcome, instance=instance.id,
                subject=program.bind(task).id, actions=task.contract.actions, coverage="complete" if complete else "open",
                family="open", frontier=[list(p) for p in reversed(queue)], executions=leaves)
