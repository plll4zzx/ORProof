"""Execute explicit finite-region instructions against a checked search ledger."""
from core.math import Diagnostic
from core.search import Ledger


class Frontier:
    def __init__(self, machine, block, env):
        slots, reads = block.args
        for term in reads:
            machine.evaluate(term, env)
        self.slots = dict(slots)
        self.current = None
        self.path = block.path
        def meter(n):
            machine.spend(self.path, n)
            machine.charge("region_work", self.path, n)

        self.ledger = Ledger(machine.instance, meter)
        self.set_fields(env, bounded=machine.task.contract.stop == "bounded")
        self.refresh(env)

    def set_fields(self, env, **values):
        for key, value in values.items():
            env[self.slots[key]] = value

    def refresh(self, env):
        l = self.ledger
        for field in ("free", "first", "last", "empty", "prunable"):
            env.pop(self.slots[field], None)
        env[self.slots[""]] = len(l.pending)
        self.set_fields(env, rank=l.rank, closed=l.closed(), found=l.point is not None)

    def step(self, machine, b, env, event):
        self.path = b.path
        ledger, op = self.ledger, b.op
        if op in ("finish", "suspend"):
            if op == "suspend" and machine.task.contract.stop != "bounded":
                raise Diagnostic("E_EXIT", b.path, "bounded contract for suspension", machine.task.contract.stop)
            return ledger.output(op)
        if op == "focus":
            index = machine.evaluate(b.args[0], env)
            self.current = r = ledger.at(index)
            free = [i for i, (lo, hi) in enumerate(r.box) if lo != hi]
            self.set_fields(env, free=len(free), empty=bool(r.excluded), prunable=not ledger.improves(r.dual))
            if free:
                self.set_fields(env, first=free[0], last=free[-1])
            else:
                for field in ("first", "last"):
                    env.pop(self.slots[field], None)
            event.update(index=index, region=r.id)
            return None
        if self.current is None:
            raise Diagnostic("E_REGION", b.path, "focus on a live region before replacement", op)
        axis, values = None, None
        if op == "split":
            axis = machine.evaluate(b.args[0], env)
            if b.args[1] is not None:
                values = [machine.evaluate(t, env) for t in b.args[1]]
        machine.charge("writes", b.path)
        event.update(region=self.current.id, rule=len(ledger.events))
        ledger.transition(self.current.id, op, axis=axis, values=values)
        self.current = None
        self.refresh(env)
        event.update(pending=len(ledger.pending), rank=ledger.rank)
        return None
