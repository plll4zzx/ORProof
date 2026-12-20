"""Host-owned synthetic event replay. Only a committed transition can take effect."""
from copy import deepcopy

from core.math import Diagnostic, fields, identity
from core.verified_journal import VerifiedJournal, checkpoint


def require(condition, path, expected, actual, code="E_EVENT"):
    if not condition:
        raise Diagnostic(code, path, expected, actual)


def natural(value, path):
    require(type(value) is int and value >= 0, path, "natural number", value)
    return value


def label(value, path):
    require(type(value) is str and 0 < len(value) <= 128 and value.strip() == value,
            path, "nonempty label up to 128 characters", value)
    return value


class Replay:
    """Consume only an arrival prefix. Restarts require the independent host input."""

    def __init__(self, machine, events, *, state=None, expected=None):
        require(type(events) is list, "/events", "host event list", type(events).__name__)
        self._machine = deepcopy(machine)
        self._events = events
        self.rows = []
        self.seen = {}
        self.at = 0
        self.store = VerifiedJournal(state, machine.manifest) if state is not None else None
        self.token = identity("agent-workspace.v1", machine.manifest)
        if self.store:
            self.store.rebuild(len(events), 256, self._restore, expected)
        else:
            require(expected is None, "/checkpoint", "persistent state", expected)

    def _restore(self, command):
        return self._advance(command)

    def _advance(self, saved=None):
        index = len(self.rows)
        event = deepcopy(self._events[index])
        fields(event, "/events", ("source", "id", "at", "kind", "data"))
        command = dict(index=index, event=identity("decision.input.v1", event))
        if saved is not None:
            require(identity("command", command) == identity("command", saved),
                    "/state/input", "matching host event", index, "E_EVIDENCE")
        at = natural(event["at"], "/at")
        require(at >= self.at, "/at", "nondecreasing arrival time", at)
        key = label(event["source"], "/source"), label(event["id"], "/id")
        kind = label(event["kind"], "/kind")
        body = identity("decision.body.v1", [kind, event["data"]])
        prev = self.seen.get(key)
        machine = deepcopy(self._machine)
        if prev is not None:
            require(prev[0] == body, "/id", "identical retry", key, "E_DUPLICATE")
            outcome = dict(status="duplicate", first=prev[1])
        else:
            outcome = machine.apply(event)
        row = dict(index=index, source=key[0], id=key[1], at=at, kind=kind, input=command["event"],
                   outcome=outcome, state=machine.inspect(at))
        head = identity("decision.transition.v1", [self.token, row])
        token = checkpoint(self.token, command, head, row)
        # SQLite compares the prior tail and writes both the decision and new
        # checkpoint inside BEGIN IMMEDIATE. Discard the staged object on conflict.
        if self.store and saved is None:
            self.store.commit(command, head, row, token)
        self._machine, self.token, self.at = machine, token, at
        self.seen.setdefault(key, (body, index))
        self.rows.append(row)
        return head, row

    def run(self, stop=None):
        count = len(self._events) if stop is None else natural(stop, "/stop")
        require(len(self.rows) <= count <= len(self._events), "/stop", "available forward prefix", count)
        while len(self.rows) < count:
            self._advance()
        return deepcopy(dict(schema="orproof.decision-replay.v1", manifest=self._machine.manifest,
                             checkpoint=self.token, consumed=count, results=self.rows,
                             state=self._machine.inspect(self.at), release="withheld"))
