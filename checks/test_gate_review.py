"""Audit evidence must distinguish refused writes, rollbacks and retained facts."""
from copy import deepcopy
from unittest import TestCase

from . import gate_review as gate


class GateControls(TestCase):
    @classmethod
    def setUpClass(cls):
        root = gate.bound.BASE
        cls.events = gate.decision._read(root/"close-01/full-events.observations.json",gate.EVENTS)["facts"]
        cls.record = gate.decision._read(root/"close-03/gates.observations.json",
                                         "7164165ea5e9c516a94d1c95d3322048676ac8ea343bd4a9d395c03656a0751e")

    def test_exact_evidence(self):
        checks = gate.assess(self.record,self.events)
        self.assertEqual(set(checks),{"S20","S26","S27","S28","S29","S30"})
        for result in checks.values():
            self.assertEqual(set(result),{"positive","negative","independent"})

    def test_fault_scope_and_durable_log(self):
        for path,value in (
            (("trace","observed","writes",3),"other"),
            (("trace","observed","release"),"approved"),
            (("S20","observed","rolled_back"),False),
            (("S20","observed","new",0),5),
            (("S20","observed","foreign"),"accepted"),
            (("S26","observed","omission"),"accepted"),
            (("S26","observed","physical"),"accepted"),
            (("S27","observed","unchanged"),False),
            (("S27","observed","replacement","index"),4),
            (("S28","observed","rejected"),"granted"),
            (("S29","observed","restored"),False),
            (("S30","observed","changed",0,"outcome","until"),1832),
            (("S30","observed","status"),"continue_previous"),
        ):
            record = deepcopy(self.record)
            target = record["observations"]
            for k in path[:-1]:
                target = target[k]
            target[path[-1]] = value
            with self.subTest(path=path), self.assertRaises(ValueError):
                gate.assess(record,self.events)

    def test_effects_and_complete_roster(self):
        for key in self.record["observations"]:
            record = deepcopy(self.record)
            del record["observations"][key]
            with self.assertRaises(ValueError):
                gate.assess(record,self.events)
        for key in ("journal_connections","other_databases","external_calls","file_write_requests"):
            record = deepcopy(self.record)
            record["observations"]["S27"]["effects"][key] = 0 if key=="journal_connections" else 1
            with self.subTest(key=key), self.assertRaises(ValueError):
                gate.assess(record,self.events)
