"""Independent reconstruction must reject a modified permission, decision or denominator."""
from copy import deepcopy
import json
from unittest import TestCase

from . import close_business as close, criteria_review
from .acceptance import candidate, migration


class BusinessClose(TestCase):
    def test_observations(self):
        cases = dict(business=[("pending",0),("omitted",1),("claim",),
                               ("projected","B/deadline","rule","owner"),
                               ("inputs","forecast",0),("rejected","expired",0)],
                     delivery=[("executed",1),("checked",2),("mapping",1),("swap",0),
                               ("gates",2,1),("projected","decision",0),("decisions",1,1)],
                     scale=[("errors",0,1),("trials",),("admitted",),("environment","threads")])
        for name,spec,pin,_ in close.STAGES:
            path = close.BASE/("full-"+name+".observations.json")
            raw = path.read_bytes().replace(b"\r\n",b"\n")
            self.assertEqual(close.decision.digest(raw),pin)
            record = json.loads(raw)
            registry = {k:dict(tests=g) for k,g in record["registered"]["groups"].items()}
            report = dict(binding=record["binding"],review_sha256=record["prior"],
                          criteria=dict(requirements=registry,packages={}))
            self.assertEqual(set(criteria_review.verify(spec,record,report)),set(spec.ITEMS))
            for change in cases[name]:
                facts = deepcopy(record["facts"])
                obj = facts
                for key in change[:-1]:
                    obj = obj[key]
                obj[change[-1]] = "substitution"
                with self.subTest(change=change), self.assertRaises(ValueError):
                    spec.assess(facts)

    def test_denominator(self):
        with candidate.checkout(migration.CLIENT_FIX) as root:
            archive = json.loads((root/"examples/portfolio/repeated-results.json").read_bytes())
        for change in ("lost","timing","double","timeout"):
            data = dict(archive,rows=deepcopy(archive["rows"]))
            rows = data["rows"]
            if change=="lost":
                rows.pop()
            elif change=="timing":
                rows[0]["recovery_and_verify_ns"] += 1
            elif change=="double":
                rows[1] = rows[0]
            else:
                next(r for r in rows if r["outcome"]=="timeout")["admitted"] = True
            with self.assertRaises(ValueError):
                close.scale_review.recount(data)

    def test_failure_scope_and_denominator(self):
        for name,_,items,keys in close.FAILURES:
            data = json.loads((close.BASE/(name+"-tests.json")).read_bytes())
            reg = {k:dict(tests=g) for k,g in data["groups"].items()}
            report = dict(binding=dict(version=data["result"]["version"]),criteria=dict(requirements=reg,packages={}))
            self.assertEqual(set(close.failures(report,data,items)),keys)
            data["result"]["ran"] -= 1
            with self.assertRaises(ValueError):
                close.failures(report,data,items)
            data["result"]["tests"].popitem()
            with self.assertRaises(ValueError):
                close.failures(report,data,items)
