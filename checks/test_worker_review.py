"""Linux observations cannot replace the frozen version, lost cases or open trust gaps."""
from copy import deepcopy
from unittest import TestCase

from . import worker_review as review


class Workers(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = review.decision._read(review.bound.BASE/"close-09/workers.json",review.PIN)
        registry = {k:dict(tests=names) for k,names in cls.data["registered"]["groups"].items()}
        cls.report = dict(review_sha256=review.PRIOR,
                          binding=dict(commit=review.migration.CLIENT_FIX,version=cls.data["version"]),
                          criteria=dict(requirements=registry,packages={}))

    def test_linux_observations(self):
        self.assertEqual(set(review.assess(self.data,self.report)),set(review.ITEMS))

    def test_wrong_run(self):
        for change in ("version","source","machine","missing","prior","failed"):
            data = deepcopy(self.data)
            report = deepcopy(self.report)
            result = data["registered"]["result"]
            if change=="version":
                data["version"]["docs"] = "0"*64
            elif change=="source":
                data["sources"]["worker_probe.py"] = "0"*64
            elif change=="machine":
                result["runtime"]["system"] = "Darwin"
            elif change=="missing":
                result["tests"].popitem()
                result["ran"] -= 1
            elif change=="prior":
                report["review_sha256"] = "0"*64
            else:
                result["tests"][next(iter(result["tests"]))] = "failed"
            with self.subTest(change=change),self.assertRaises(ValueError):
                review.assess(data,report)

    def test_changed_bounds_after_resigning(self):
        with review.candidate.checkout(review.migration.CLIENT_FIX) as root:
            for change in ("quality","providers","bound","point","time"):
                data = deepcopy(self.data["allocation"])
                row = data["runs"]["repair2"]
                ledger = row["worker"]["state"]["report"]["ledger"]
                if change=="point":
                    ledger["point"]["x"][0] += 1
                elif change=="time":
                    ledger["events"][0]["finished_ns"] = -1
                elif change=="bound":
                    ledger["curve"][1]["lower"] += 1
                elif change=="providers":
                    ledger["curve"][1]["providers"]["lower"] = "greedy"
                else:
                    ledger["curve"][1]["quality"]["reached"] = True
                for key in ("point","curve"):
                    row["summary"][key] = deepcopy(ledger[key])
                row["digest"] = review.identity("trial.v1",[row["task"],row["worker"]])
                with self.subTest(change=change),self.assertRaises(ValueError):
                    review.allocation(root,data)

    def test_misbound_ticket_or_unsubstantiated_proof(self):
        changes = [(("paused","ticket","limits","paths"),2),(("paused","pending"),[]),
                   (("paused","resources","paths"),0),(("after","resumed_from"),0),
                   (("cold","proof","status"),"open"),(("after","trust","translation"),"proved"),
                   (("after","trust","assumptions"),["extra"]),(("after","trust","axioms","checkedLoop"),["sorryAx"])]
        with review.candidate.checkout(review.migration.CLIENT_FIX) as root:
            for path,value in changes:
                data = deepcopy(self.data["repair"])
                node = data
                for key in path[:-1]:
                    node = node[key]
                node[path[-1]] = value
                with self.subTest(change=path),self.assertRaises(ValueError):
                    review.repair(root,data)
