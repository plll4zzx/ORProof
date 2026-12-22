"""Reject substituted M1 archives, missing host observations and old worker receipts."""
from copy import deepcopy
import json
from unittest import TestCase

from . import retention_candidate as rc
from .acceptance import decision, migration, oracle, replay


class RetentionCandidate(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.before = rc.export(migration.CLIENT_FIX)
        cls.after = rc.export(rc.COMMIT)
        cls.host = decision._read(rc.BASE/"retention.json",rc.HOST)
        cls.workers = decision._read(rc.BASE/"workers.json",rc.WORKERS)

    def test_candidate_only(self):
        result = rc.review()
        self.assertEqual((result["acceptance"],result["portable"],len(result["native_required"])),
                         ("open",132,9))
        self.assertEqual(result["host"]["verifier"],"substituted")
        self.assertEqual(set(result["workers"]),{"R34","P5-06","Q01","Q03"})
        self.assertEqual(set(result["tasks"]),set(replay.TASKS))
        self.assertEqual([k for k,v in result["tasks"].items() if v["status"]=="refuted"],["schedule-longest"])
        self.assertNotEqual(result["version"]["baseline"],migration.PINS[migration.CLIENT_FIX])

    def test_protected_and_supporting_files(self):
        for name in (*rc.EDITS,*rc.ADDED,*rc.SUPPORT,"checks/m1.json","formal/ORProof/Audit.lean"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                rc.difference(self.before,{**self.after,name:self.after[name]+b" "})
        for name in rc.ADDED:
            with self.subTest(missing=name),self.assertRaises(ValueError):
                rc.difference(self.before,{k:v for k,v in self.after.items() if k!=name})
        with self.assertRaises(ValueError):
            rc.difference(self.before,{**self.after,"tests/test_extra.py":b""})

    def test_old_transcript_and_misbound_work(self):
        rows = oracle.pinned_bundle(rc.BASE/"tasks.zip",rc.BUNDLE)
        self.assertNotEqual(replay.transcript_digest(rows,migration.CLIENT_FIX),rc.TASKS)
        with rc.checkout() as (root,_):
            old,_ = replay.transcript(rc.BASE.parent/"bcee359/tasks.zip",migration.CLIENT_FIX)
            with self.assertRaisesRegex(ValueError,"new transcript"):
                rc.verify_tasks(root,old)
            forged = deepcopy(rows)
            forged["pack-replay"]["digest"] = rows["schedule-replay"]["digest"]
            with self.assertRaises(ValueError):
                rc.verify_tasks(root,forged)

    def test_missing_refusals_or_invented_isolation(self):
        for path,value in [(("impact","calls"),1),(("impact","restored"),"case"),
                           (("impact","files"),1),(("impact","permissions"),0o644),
                           (("impact","reads"),[1,1]),(("impact","withdrawn"),False),
                           (("verifier",),"native"),(("version","baseline"),migration.PINS[migration.CLIENT_FIX]),
                           (("tests",),{}),(("ran",),10),(("incidents",),["error"])]:
            data = deepcopy(self.host)
            current = data
            for key in path[:-1]:
                current = current[key]
            current[path[-1]] = value
            with self.subTest(path=path),self.assertRaises(ValueError):
                rc.verify_host(data)

    def test_old_worker_data_or_fewer_tests(self):
        with rc.checkout() as (root,_):
            roster = self.workers["registered"]["groups"]
            old = json.loads((rc.BASE.parent/"bcee359/close-09/workers.json").read_bytes())
            with self.assertRaisesRegex(ValueError,"worker version"):
                rc.verify_workers(root,old,roster)
            for change in ("dropped","substituted","interrupted","old","replayed"):
                record = deepcopy(self.workers)
                register = record["registered"]
                result = register["result"]
                if change=="dropped":
                    register["groups"]["Q01"].pop()
                elif change=="substituted":
                    result["tests"].popitem()
                elif change=="interrupted":
                    result["incidents"] = ["error"]
                elif change=="old":
                    result["version"] = old["version"]
                else:
                    record["repair"]["denied"][-1] = "accepted"
                with self.subTest(change=change),self.assertRaises(ValueError):
                    rc.verify_workers(root,record,roster)

    def test_audit_rejects_missing_revision_and_forged_dependencies(self):
        from . import retention_math as math
        original = decision._read(rc.BASE/"terms.json",math.TERMS)
        self.assertEqual(math.compare(original,original)["revisions"],6)
        for change in ("wrong-base","omitted","dependencies","claim","repeated","untrusted"):
            data = deepcopy(original)
            row = data["proofs"]["schedule"][0]
            if change=="wrong-base":
                data["commit"] = migration.CLIENT_FIX
            elif change=="omitted":
                data["refusals"].pop("omitted")
            elif change=="dependencies":
                data["modules"].popitem()
            elif change=="claim":
                row["decision"]["status"] = "refuted"
            elif change=="repeated":
                row["revision"] = data["proofs"]["pack"][0]["revision"]
            else:
                row["names"].append(row["names"][0])
            with self.subTest(change=change),self.assertRaises(ValueError):
                math.compare(data,original if change in ("dependencies","claim") else data)

    def test_measurements_require_scans_and_both_executions(self):
        from . import retention_math as math
        with rc.checkout() as (root,_):
            archive = math.transcript(root)
            original = decision._read(rc.BASE/"cost.json",math.COST)
            result = math.costs(root,archive,original)
            self.assertEqual(sum(len(runs) for modes in result.values() for runs in modes.values()),10)
            for change in ("tasks","missing","empty","conclusion","proof","execution"):
                data = deepcopy(original)
                modes = data["attempts"]["schedule"]
                row = modes["cold"]["rows"][-1]
                if change=="tasks":
                    data["tasks"] = rc.BUNDLE
                elif change=="missing":
                    modes.pop("cold")
                elif change=="empty":
                    row["scans"] = []
                elif change=="conclusion":
                    row["conclusion"]["point"] = {}
                else:
                    row[change] = "0"*64
                with self.subTest(change=change),self.assertRaises(ValueError):
                    math.costs(root,archive,data)

    def test_historical_workspace_cannot_replace_observation(self):
        from . import retention_controls as controls
        original = decision._read(rc.BASE/"controls.json",controls.RECORD)
        with rc.checkout() as (root,_):
            groups = original["groups"]
            result = controls.review(root,groups)
            self.assertNotEqual(result["workspace"],result["historical"])
            self.assertEqual(result["original_controls"],dict(S11="FAILED",S15="FAILED"))
            self.assertEqual((result["registered"],result["ran"]),(6,5))
            for change in ("scope","replay","missing","python","event","side-effect","leak","fewer"):
                data = deepcopy(original)
                agent = data["agent"]
                if change=="scope":
                    data["manifest"]["writable"].append("helpers")
                elif change=="replay":
                    agent["workspace"] = result["historical"]
                elif change=="missing":
                    data["result"]["tests"].popitem()
                elif change=="python":
                    data["python"] += " edited"
                elif change=="event":
                    agent["committed_events"].pop()
                elif change=="side-effect":
                    agent["effects"]["external_calls"] = 1
                elif change=="leak":
                    agent["leaks"]["journal"] = True
                else:
                    agent["rejected_codes"].pop()
                with self.subTest(change=change),self.assertRaises(ValueError):
                    controls.verify(root,data,groups)
