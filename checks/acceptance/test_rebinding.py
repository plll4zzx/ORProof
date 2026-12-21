"""Real archived M1 trials plus deliberately inconsistent submissions."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from . import candidate, migration, oracle, rebinding, replay


class Rebinding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tree = candidate.checkout(migration.TASK_FIX)
        cls.root = tree.__enter__()
        cls.addClassCleanup(tree.__exit__,None,None,None)
        cls.path = candidate.EVIDENCE/"495e294"/"tasks.zip"
        cls.old = oracle.read_bundle()
        cls.rows,cls.pin = replay.transcript(cls.path,migration.TASK_FIX)

    def test_observed_repaired_chain_and_task_summary(self):
        self.assertEqual(self.pin,rebinding.TASK_RUNS)
        self.assertEqual(rebinding.compare(self.root,self.old,self.rows),
                         {"schedule":30,"pack":52,"schedule-longest":15,"pack-swapped":26})
        results = rebinding.verify_fresh(self.root,migration.TASK_FIX,self.old,self.rows,self.pin)
        raw = json.dumps(results,sort_keys=True,allow_nan=False).encode()
        self.assertEqual(sha256(raw).hexdigest(),rebinding.TASK_RESULT)
        self.assertEqual(sum(r["points"] for r in results.values()),2080)
        self.assertEqual(results["schedule-longest"]["status"],"refuted")
        self.assertNotEqual(self.old["pack-run"]["digest"],results["pack"]["digest"])

    def test_prior_task_archive_cannot_supply_client_execution(self):
        self.assertNotEqual(self.pin,rebinding.task_pin(migration.CLIENT_FIX))
        with self.assertRaisesRegex(ValueError,"task bundle"):
            replay.transcript(self.path,migration.CLIENT_FIX)
        path = candidate.EVIDENCE/"bcee359"/"tasks.zip"
        with self.assertRaisesRegex(ValueError,"task bundle"):
            replay.transcript(path,migration.TASK_FIX)
        rows,pin = replay.transcript(path,migration.CLIENT_FIX)
        self.assertEqual(pin,rebinding.CLIENT_RUNS)
        with candidate.checkout(migration.CLIENT_FIX) as root:
            results = rebinding.verify_fresh(root,migration.CLIENT_FIX,self.old,rows,pin)
            self.assertEqual(sum(r["points"] for r in results.values()),2080)
        with self.assertRaisesRegex(ValueError,"unregistered"):
            rebinding.task_pin("main")

    def test_old_environment_and_wrong_anchor(self):
        with self.assertRaisesRegex(ValueError,"environment file"):
            rebinding.verify_fresh(self.root,migration.TASK_FIX,self.old,self.old,self.pin)
        with self.assertRaisesRegex(ValueError,"unknown task repair transcript"):
            rebinding.verify_fresh(self.root,migration.TASK_FIX,self.old,self.rows,"f"*64)
        with self.assertRaisesRegex(ValueError,"different candidate"):
            replay.transcript(self.path,migration.REPAIRED)
        with TemporaryDirectory() as tmp:
            altered = Path(tmp)/"tasks.zip"
            altered.write_bytes(self.path.read_bytes()+b" ")
            with self.assertRaisesRegex(ValueError,"task bundle"):
                replay.transcript(altered,migration.TASK_FIX)

    def test_rejects_changed_local_claim_even_with_recomputed_ids(self):
        for key in ("key","theorem","proposition","status","uses","axioms"):
            rows = deepcopy(self.rows)
            proof = rows["pack"]["proof"]
            proof["local"]["goals"][0][key] = "changed"
            proof["id"] = oracle.identity("orproof.instance-exit.v1",{k:v for k,v in proof.items() if k!="id"})
            for suffix in ("-run","-replay"):
                rows["pack"+suffix].update(proof=proof,digest=oracle.identity(rows["pack"]["schema"],rows["pack"]))
            with self.subTest(field=key), self.assertRaises(ValueError):
                rebinding.compare(self.root,self.old,rows)

    def test_historical_links_and_cold_modules_are_checked(self):
        for change in (
                lambda r:r["schedule"]["history"][0]["local"]["changed"][0].update(old="replaced"),
                lambda r:r["pack-run"]["local_work"][0]["modules"][0].update(module="replaced"),
                lambda r:r["pack-replay"]["local_work"][1]["modules"][0]["declarations"].reverse(),
                lambda r:r["periods-ab"]["proof"].update(status="open")):
            rows = deepcopy(self.rows)
            change(rows)
            with self.assertRaises(ValueError):
                rebinding.compare(self.root,self.old,rows)
