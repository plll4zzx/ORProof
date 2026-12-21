"""A verified schedule alone cannot attest to the machine or observations."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity, load
from frontends.scale_review import main
from library.allocation import registration as audit, replication, study
from tests.test_replication import PLAN, RESULTS


def seal(archive):
    archive["digest"] = identity("allocation.repetitions", {k:v for k,v in archive.items() if k != "digest"})
    return archive["digest"]


class RegisteredScale(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = dict(PLAN, seeds=[1,2], repeats=2, budget=dict(PLAN["budget"], wall_ms=0, reserve_ms=0))
        cls.host = dict(study.environment(), cpu="test host")
        with patch.object(study, "environment", return_value=cls.host):
            cls.record = audit.register(cls.plan)
            cls.pin = cls.record["id"]
            cls.empty = audit.run(cls.record, cls.pin)

    def test_environment_or_treatment_changes_block_first_worker(self):
        with patch.object(study, "run", side_effect=AssertionError):
            for key, value in [("threads", True), ("implementation", "a"*64), ("cpu", "other"),
                               ("python", "other"), ("memory", "other"), ("logical_cpus", 100)]:
                env = dict(self.host, **{key:value})
                with patch.object(study, "environment", return_value=env):
                    with self.subTest(key=key), self.assertRaisesRegex(Diagnostic,"/environment"):
                        audit.run(self.record, self.pin)
            for changes in (dict(repeats=3), dict(quality=dict(reference="absolute", tolerance=0)),
                            dict(budget=PLAN["budget"]), dict(seeds=[2,1])):
                altered = dict(self.record, plan=dict(self.plan, **changes))
                with self.assertRaisesRegex(Diagnostic, "/registration"):
                    audit.run(altered,self.pin)
            with self.assertRaisesRegex(Diagnostic, "/registration"):
                audit.run(self.record,"old")

    def test_expansion_is_bounded_before_enumeration(self):
        with patch.object(replication,"prepare",side_effect=AssertionError):
            for changes in [dict(repeats=10**30), dict(tiers=[dict(orders=10**20,buckets=5,eligible=10)])]:
                with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                    audit.register(dict(PLAN,**changes))

    def test_timeouts_remain_in_all_pairs_on_a_different_review_host(self):
        with patch.object(study,"run",side_effect=AssertionError), \
             patch.object(study,"environment",return_value=dict(self.host, cpu="other")):
            result = audit.review(self.empty,self.empty["digest"],registration=self.record,pin=self.pin)
        self.assertEqual(result["outcomes"],{"timeout":72})
        self.assertFalse(result["calibrated"])
        self.assertEqual(result["admitted"],0)
        for pair in result["contrasts"].values():
            self.assertEqual(pair["counts"]["neither"],12)
            self.assertIsNone(pair["worst_regression"])
            self.assertIsNone(pair["largest_delay"])

    def test_environment_relabel_and_resigned_loss_rejected(self):
        for how in ("hardware","missing","tag","summary","digest"):
            row = deepcopy(self.empty)
            if how == "hardware":
                row["environment"]["cpu"] = "other"
            elif how == "missing":
                row["runs"].pop()
            elif how == "tag":
                row["rows"][0]["tag"] = row["rows"][1]["tag"]
            elif how == "summary":
                row["summary"]["admitted"] = 1
            pin = "wrong" if how == "digest" else seal(row)
            with self.subTest(change=how), self.assertRaises(Diagnostic):
                audit.review(row,pin,registration=self.record,pin=self.pin)

    def test_preexisting_trials_cannot_be_registered_retroactively(self):
        with patch.object(study,"environment",return_value=self.host):
            row = replication.repeated(self.plan)
        row.update(registration=self.pin, schema=self.empty["schema"])
        self.assertNotEqual(row["runs"][0]["task"],self.empty["runs"][0]["task"])
        with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
            audit.review(row,seal(row),registration=self.record,pin=self.pin)

    def test_historical_pairs_and_worst_degradation(self):
        archive = load(RESULTS)
        with patch.object(study, "run", side_effect=AssertionError):
            result = audit.review(archive,archive["digest"],plan=PLAN,schedule_id=archive["manifest"]["id"])
        self.assertEqual(result["environment"],"historical_only")
        self.assertIsNone(result["registration"])
        self.assertEqual(result["trials"],162)
        self.assertEqual(result["admitted"],135)
        self.assertEqual(result["outcomes"]["timeout"],27)
        metrics = result["contrasts"]
        self.assertEqual(len(metrics["cooperative -> no_rewrite"]["lost"]),9)
        worst = metrics["flow -> cooperative"]["worst_regression"]
        self.assertEqual((worst["tier"],worst["seed"],worst["delta"]),(2,507,[0,12]))
        left,right = [next(r for r in archive["rows"] if r["tag"] == worst[k]) for k in ("left","right")]
        self.assertEqual((left["score"],right["score"]),([411,11],[411,23]))
        with self.assertRaisesRegex(Diagnostic,"/schedule"):
            audit.review(archive,archive["digest"],plan=PLAN,schedule_id="other")

    def test_cli_archives_are_exclusive_and_replay_never_solves(self):
        def invoke(*args, code=0):
            with redirect_stdout(StringIO()) as out:
                self.assertEqual(main(list(map(str,args))),code)
            return json.loads(out.getvalue())

        with TemporaryDirectory() as folder, patch.object(study,"environment",return_value=self.host):
            plan,record,path = [Path(folder)/name for name in ("plan","registration","result")]
            plan.write_text(json.dumps(self.plan))
            pin = invoke("register","--plan",plan,"--output",record)["id"]
            self.assertEqual(pin,self.pin)
            common = ["--registration",record,"--expect",pin]
            output = invoke("run",*common,"--output",path)
            with patch.object(study,"run",side_effect=AssertionError):
                invoke("run",*common,"--output",path,code=1)
                checked = invoke("review",*common,"--archive",path,"--digest",output["digest"])
                self.assertEqual(checked["registration"],pin)
                invoke("review",*common,"--archive",path,"--digest","wrong",code=1)
                denied = invoke("history","--plan",plan,"--archive",path,"--digest",output["digest"],
                                "--expect",self.record["schedule"],code=1)
                self.assertEqual(denied["status"],"rejected")
