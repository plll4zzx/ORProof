"""Host-driven arrival of aligned vector columns, one irrevocable decision per round."""
from core.math import Diagnostic, canonical, identity


class Stream:
    def __init__(self, model, instance, arrived):
        if arrived:
            raise Diagnostic("E_PROTOCOL", "/arrived", "host advances the stream on commitment", arrived)
        self.inputs = dict(instance.parameters)
        self.decision = instance.problem.decisions[0]
        self.columns = tuple(o.field for o in model.observations if o.when == "arrival")
        self.length = len(self.inputs[self.columns[0]])
        public = [(o.field, canonical(self.inputs[o.field])) for o in model.observations if o.when == "start"]
        self.prefix = identity("stream-start.v1", [model.id, public])
        self.issued = []
        self.rounds = []
        self.visible = {}
        self.advance(0)

    def advance(self, index):
        self.visible = {k: min(self.length, index + 1) for k in self.columns}
        if index < self.length:
            item = [(k, canonical(self.inputs[k][index])) for k in self.columns]
            self.prefix = identity("stream-prefix.v1", [self.prefix, index, item])

    def commit(self, name, index, value, path, event):
        expected = len(self.issued)
        if name != self.decision.name or index != expected or expected >= self.length:
            raise Diagnostic("E_COMMIT", path, [self.decision.name, expected, self.length], [name, index])
        lo, hi = self.decision.domain
        if not lo <= value <= hi:
            raise Diagnostic("E_DOMAIN", path, [lo, hi], value)
        event.update(decision=name, index=index, value=value, visible=self.prefix)
        self.rounds.append(dict(index=index, visible=self.prefix, value=value))
        self.issued.append(value)
        self.advance(len(self.issued))

    def check_output(self, output):
        if len(self.issued) != self.length:
            raise Diagnostic("E_COMMIT", "/exit", self.length, len(self.issued))
        if output["kind"] != "solution" or output["point"][self.decision.name] != self.issued:
            raise Diagnostic("E_COMMIT", "/exit", self.issued, output.get("point", output["kind"]))


def _prefix_tree(executions, count):
    """Collapse duplication from later choices, retaining the observable history at each cut."""
    layers = [set() for _ in range(count)]
    for record in executions:
        history = ""
        for event in record["trace"]:
            if event["op"] == "choose":
                history = identity("choice-edge.v1", [history, event["procedure"], event["block"],
                                   event["allowed"], event["preferred"], event.get("action")])
            if event["op"] == "commit":
                k = event["index"]
                if k >= count:
                    break
                history = identity("commit-edge.v1", [history, event["visible"], event["value"]])
                layers[k].add((history, event["value"]))
    return [sorted(layer) for layer in layers]


def compare_prefixes(program, task, first, second, *, fuel=100000, limit=100000, paths=1000):
    """Compare two finite histories under an identical task, never a universal theorem."""
    from .runtime import explore
    if task.computation.stream is None:
        raise Diagnostic("E_PROTOCOL", "/computation", "per-index commitment protocol", "snapshot")
    base = dict(schema="orproof.prefix-comparison.v1", task=task.id, subject=program.bind(task).id,
                instances=[first.id, second.id], scope="history_pair", family="open")
    for data in (first, second):
        task.contract.require_instance(data)
    left, right = (Stream(task.computation, i, {}) for i in (first, second))
    count = 0
    while count < min(left.length, right.length) and left.prefix == right.prefix:
        count += 1
        for clock in (left, right):
            clock.advance(count)
    if not count:
        return dict(base, status="incomparable", common=0)
    reports = [explore(program, task, i, fuel=fuel, limit=limit, paths=paths) for i in (first, second)]
    base.update(common=count, coverage=[r["coverage"] for r in reports],
                outcomes=[r["status"] for r in reports],
                paths=[len(r["executions"]) for r in reports])
    for index, report in enumerate(reports):
        for record in report["executions"]:
            if record["status"] == "execution_error":
                return dict(base, status="execution_error", side=index, diagnostic=record["diagnostic"])
    if any(r["coverage"] != "complete" for r in reports):
        return dict(base, status="unknown")
    a, b = (_prefix_tree(r["executions"], count) for r in reports)
    for index, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return dict(base, status="prefix_mismatch", index=index, left=x, right=y)
    return dict(base, status="prefixes_checked", decisions=[sorted({v for _, v in layer}) for layer in a],
                history_counts=[len(layer) for layer in a])
