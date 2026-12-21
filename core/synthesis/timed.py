"""Soft per-slot deadlines for screened comparisons. Replay the observed interpreter boundaries."""
from copy import copy
from hashlib import sha256
from pathlib import Path
from time import monotonic_ns

from core.math import identity
from .contacts import ScreenedComparison, ScreenedPanel, ScreenedRound
from .metered import attempt
from .paired import PLAN, RESULT, require
from .queue import FRESH

PROTOCOL = "orproof.paired-time.v1"


class BoundaryClock:
    """Time includes entry, exploration and terminal verification up to each checkpoint."""
    def __init__(self, limit, *, saved=None):
        self.limit = limit
        self.saved = saved
        self.start = monotonic_ns() if saved is None else None
        self.samples = []

    def expired(self):
        if self.saved is None:
            value = monotonic_ns() - self.start
        else:
            require(len(self.samples) < len(self.saved), "E_EVIDENCE", "/checkpoints")
            value = self.saved[len(self.samples)]
        require(type(value) is int and value >= (self.samples[-1] if self.samples else 0),
                "E_EVIDENCE", "/checkpoints")
        self.samples.append(value)
        return value >= self.limit


class TimedComparison(ScreenedComparison):
    def __init__(self, name, task, arms, policy, calls, history, slot_ms, *, training=FRESH):
        self.slot_ms = slot_ms
        super().__init__(name, task, arms, policy, calls, history, training=training)

    def _plan(self):
        plan = super()._plan()
        allocation = plan["allocation"]
        require(type(self.slot_ms) is int and self.slot_ms > 0 and allocation["total"] <= 100000,
                "E_BUDGET", "/timing")
        plan["evaluator"]["timed.py"] = sha256(Path(__file__).read_bytes()).hexdigest()
        allocation.update(timing=PROTOCOL, slot_ns=self.slot_ms*1000000, clock="monotonic_ns",
                          enforcement="after_interpreter_entry", hard_limit=False)
        return plan

    def assign(self, panel, *, expected):
        require(expected == self.pin == identity(PLAN, self._plan()), "E_EVIDENCE", "/plan")
        return TimedPanel(self, panel)


class TimedPanel(ScreenedPanel):
    recorded = None

    def _attempt(self, slot, program, instance):
        plan = self.comparison
        require((self.record is None) != (self.recorded is None), "E_SCOPE", "/timing")
        samples = None if self.recorded is None else self.recorded[slot]
        clock = BoundaryClock(plan.plan["allocation"]["slot_ns"], saved=samples)
        cell = attempt(program, plan.task, instance, plan.policy["limits"], plan.calls, clock=clock)
        require(samples is None or clock.samples == samples, "E_EVIDENCE", "/checkpoints")
        return cell


class TimedRound(ScreenedRound):
    def replay(self, *, expected, result_pin):
        # Authenticate before consulting any historical time. A new live clock
        # would choose a different prefix and invalidate the replay comparison.
        self._check()
        self._pinned(expected, ("closed",))
        _, _, saved = self._read()
        require(type(saved) is dict and identity(RESULT, saved) == result_pin, "E_EVIDENCE", "/result")
        panel = copy(self.experiment)
        plan = panel.comparison
        rows = saved["rows"]
        require(type(rows) is list and len(rows) == len(panel.panel), "E_EVIDENCE", "/rows")
        panel.recorded = [row[k]["work"]["checkpoints_ns"] for row in rows for k,_,_ in plan.arms]
        require(all(type(ts) is list and 0 < len(ts) <= plan.calls for ts in panel.recorded),
                "E_EVIDENCE", "/checkpoints")
        reader = ScreenedRound(self.file, self.name, panel, head=self.head)
        report = reader.replay(expected=expected)
        require(identity(RESULT, report["evaluation"]) == result_pin, "E_EVIDENCE", "/result")
        return report
