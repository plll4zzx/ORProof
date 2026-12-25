"""Organizer controls preserve denominators. Public fixtures never attest independence."""
from copy import deepcopy
from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import load
from orproof import cohort
from orproof.driver import save
from tests.test_p7_research_api import reference


class Cohort(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.version = dict(inventory="fixture")
        for name,fn in [("snapshot",lambda p:dict(baseline=p,commit="fixture",tools=self.version)),
                        ("research.version",lambda:self.version)]:
            mock = patch("orproof.cohort."+name,fn)
            mock.start()
            self.addCleanup(mock.stop)
        self.ref = reference()
        config = dict(slots=1,agent="developer control",operations=["prove"],budget=self.ref["budget"],
                      resources=dict(seconds=120),scoring="original family contract",retry="keep every attempt")
        self.seal = cohort.seal(config,"fixture")
        self.seal["frozen_at"] = "2020-01-01T00:00:00+00:00"
        self.pin = cohort.digest(self.seal)
        self.cases = [dict(source="public fixture",reviewer="developer",overlap="public",
                           selected_at=datetime.now(timezone.utc).isoformat(),reference=self.ref)]
        self.packets = self.root/"packets"
        self.packets.mkdir()
        self.receipts = self.root/"receipts"
        self.receipts.mkdir()

    def register(self):
        return cohort.select(self.seal,self.pin,self.cases,self.packets)

    def assess(self,roster,name):
        out = self.root/name
        out.mkdir()
        return cohort.assess(roster,cohort.digest(roster),self.packets,self.receipts,out)

    def test_registration_drift(self):
        original = deepcopy(self.cases)
        with self.assertRaisesRegex(ValueError,"count"):
            cohort.select(self.seal,self.pin,[],self.packets)
        self.cases[0]["selected_at"] = self.seal["frozen_at"]
        with self.assertRaisesRegex(ValueError,"interval"):
            self.register()
        self.cases = original
        self.cases[0]["reference"]["budget"]["attempts"] += 1
        with self.assertRaisesRegex(ValueError,"budget"):
            self.register()
        self.seal["policy"]["agent"] = "changed"
        with self.assertRaisesRegex(ValueError,"freeze mismatch"):
            self.register()

    def test_missing_and_invalid(self):
        roster = self.register()
        folder = self.receipts/"1"
        (folder/"B").mkdir(parents=True)
        (folder/"C").mkdir()
        save(folder/"B/absence.json",dict(status="timeout",reason="limit",packet=roster["cases"][0]["packets"]["B"]))
        r = self.assess(roster,"one")
        self.assertEqual(r["acceptance"],"open")
        self.assertEqual(r["summary"]["A"]["outcomes"],dict(missing=1))
        self.assertEqual(r["summary"]["B"]["outcomes"],dict(timeout=1))
        self.assertEqual(r["summary"]["C"]["outcomes"],dict(unverified=1))
        for arm in "ABC":
            group = r["summary"][arm]
            self.assertEqual(group["proved_per_registered"],[0,1])
            self.assertIsNone(group["proved_per_attempted"])
            self.assertEqual(group["independent_replays"],0)
        (self.receipts/"2").mkdir()
        with self.assertRaisesRegex(ValueError,"unexpected receipt"):
            self.assess(roster,"extra")

    def test_wrong_packet(self):
        roster = self.register()
        c = self.packets/"1/C.json"
        self.assertIsNone(load(c)["given"])
        c.write_bytes((self.packets/"1/A.json").read_bytes())
        with self.assertRaisesRegex(ValueError,"wrong case"):
            self.assess(roster,"bad")

    def test_overlap_ignores_instance_and_object_key_order(self):
        self.ref["data"]["capacity"] = 7
        self.ref["problem"] = dict(reversed(list(self.ref["problem"].items())))
        for label in ("screened","unknown"):
            self.cases[0]["overlap"] = label
            with self.assertRaisesRegex(ValueError,"public example"):
                self.register()
        self.cases[0]["overlap"] = "public"
        roster = self.register()
        row = self.assess(roster,"review")["results"][0]
        self.assertIn("examples/step_capacity.json",row["public_matches"])
        self.assertEqual(row["independent"],"unverified")

    @patch("orproof.research.inventory",return_value="fixture")
    def test_final_execution_exception_preserves_replayed_proof(self,_inventory):
        roster = self.register()
        folder = self.receipts/"1/A"
        folder.mkdir(parents=True)
        packet = load(self.packets/"1/A.json")
        cohort.research.submit(packet,roster["cases"][0]["packets"]["A"],folder,
                               candidate=packet["given"])
        with patch("orproof.cohort.study",side_effect=OSError("execution unavailable")):
            result = self.assess(roster,"failed-run")
        row = result["results"][0]
        self.assertTrue(row["reference_checked"])
        self.assertEqual(row["groups"]["A"]["execution"],
                         dict(status="unverified",reason="execution unavailable"))
        stats = result["summary"]["A"]
        self.assertEqual(stats["proved_per_registered"],[1,1])
        self.assertEqual(stats["execution_attempts"],0)
        self.assertEqual(stats["execution_unverified"],1)
        self.assertEqual(stats["executed_per_registered"],[0,1])
        self.assertEqual(stats["independent_replays"],0)

    def test_separate_unmeasured_outcomes(self):
        good = dict(attempted=True,proved=True,outcome="family_checked",
                    execution=dict(status="executed",exit="execution_checked"))
        bad = dict(attempted=True,proved=False,outcome="open",
                   execution=dict(status="executed",exit="counterexample"))
        empty = dict(attempted=False,proved=False,outcome="missing")
        summary = cohort.summarize([dict(groups=dict(A=good,B=bad,C=empty)),
                                    dict(groups=dict(A=bad,B=empty,C=empty))])
        self.assertEqual(summary["A"]["executed_per_registered"],[1,2])
        self.assertEqual(summary["B"]["proved_per_attempted"],[0,1])
        self.assertEqual(summary["C"]["proved_per_registered"],[0,2])
        self.assertEqual(summary["A"]["independent_replays"],0)
