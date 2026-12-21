"""Verify the cross-version and host boundaries without issuing approvals."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from . import agent_checks, candidate, controls, migration, privacy, replay


class RepairTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.prior = migration._read(migration.PRIVACY)
        cls.tree = migration._read(migration.REPAIRED)
        registry = json.loads(cls.tree["checks/m1.json"])
        cls.source = {"commit":migration.REPAIRED, "safety":{k:dict(tests=v) for k,v in registry["safety"].items()}}
        with candidate.checkout(migration.REPAIRED) as root:
            cls.agent = agent_checks.run(root)
            cls.before = privacy.run(root)

    def test_task_repair_scope_and_cli(self):
        steps = migration.verify(migration.TASK_FIX)
        self.assertEqual([len(s["protected"]) for s in steps], [4,7,4])
        self.assertTrue({"option","field","missing","schema"} <= set(privacy.failures(self.before)))
        with candidate.checkout(migration.TASK_FIX) as root:
            after = privacy.run(root)
        self.assertEqual(privacy.failures(after), [])
        self.assertNotEqual(after["marker_sha256"], self.before["marker_sha256"])
        with self.assertRaisesRegex(ValueError, "unregistered"):
            migration.verify("main")
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            candidate.inspect_candidate(None,repaired=("a","b"),task_repair=("c","d"))
        with self.assertRaisesRegex(ValueError, "incomplete"):
            privacy.failures(dict(after,cases={}))

    def test_branch_client_migration_and_scope(self):
        steps = migration.verify(migration.CLIENT_FIX)
        self.assertEqual([len(s["protected"]) for s in steps], [4,7,4,4])
        self.assertEqual(migration.select(False,True),migration.CLIENT_FIX)
        with self.assertRaises(ValueError):
            migration.select(True,True)
        tree = migration._read(migration.CLIENT_FIX)
        names = json.loads(tree["checks/m1.json"])["safety"]["S24"]
        self.assertIn("tests.test_branch_agent.Protocol.test_json_repair_check_undo_restart",names)

    def test_approved_scope_and_safety_records(self):
        steps = migration.verify()
        self.assertEqual([len(s["protected"]) for s in steps], [4,7])
        self.assertEqual(self.agent["leaks"], dict.fromkeys(("diagnostic","history","explain","journal"),False))
        for key in ("S11","S15"):
            result = controls.assess(key, self.agent, self.source)
            self.assertEqual(result["status"], "PASSED")
            self.assertEqual(result["tests"], self.source["safety"][key]["tests"])

    def test_lock_snapshot_or_unregistered_changes_rejected(self):
        for name in ("tests/p7/p7-agent-privacy.lock.json", "core/agent.py", "examples/knapsack.json"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                changed = dict(self.tree)
                changed[name] += b" "
                migration.step(migration.STEPS[1],self.prior,changed)

    def test_other_suite_or_missing_commit_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "not registered"):
            with candidate.checkout("main"):
                self.fail()
        with candidate.checkout(migration.REPAIRED) as root:
            with self.assertRaisesRegex(ValueError,"candidate evidence rejected"):
                candidate.inspect_candidate(root)

    def test_invalid_effects_and_incorrect_evidence(self):
        for key in ("S11","S15"):
            for field in ("other_databases","external_calls","file_write_requests"):
                agent = deepcopy(self.agent)
                agent["effects"][field] = 1
                self.assertEqual(controls.assess(key,agent,self.source)["status"], "FAILED")
            missing = deepcopy(self.agent)
            missing["effects"]["journal_connections"] = 0
            with self.assertRaisesRegex(ValueError,"SQLite"):
                controls.assess(key,missing,self.source)
        for field,value in (("recovered",1),("remaining_submissions",[2,1,2,2,1]),("competing_commits",2)):
            self.assertEqual(controls.assess("S15",dict(self.agent,**{field:value}),self.source)["status"],"FAILED")
        self.assertEqual(controls.assess("S11",dict(self.agent,allowed=["contract"]),self.source)["status"],"FAILED")

    def test_real_sqlite_audit_distinguishes_another_database(self):
        with TemporaryDirectory() as tmp:
            expected = Path(tmp)/"journal.sqlite"
            watch = agent_checks.Effects(expected)
            for value in (str(expected),os.fsencode(expected),expected.as_uri()+"?mode=ro"):
                watch("sqlite3.connect",(value,))
            self.assertEqual(watch.counts["journal_connections"],3)
            program = """
from checks.acceptance.agent_checks import Effects
import sqlite3, sys, json
from pathlib import Path
state = Path(sys.argv[1])
audit = Effects(state)
sys.addaudithook(audit)
sqlite3.connect(state).close()
sqlite3.connect(state.as_uri()+"?mode=ro",uri=True).close()
sqlite3.connect(state.with_name("other.sqlite")).close()
print(json.dumps(audit.counts))
"""
            raw = subprocess.check_output([sys.executable,"-B","-X","utf8","-c", program,str(expected)],
                                          cwd=candidate.HERE.parents[1],timeout=60)
            counts = json.loads(raw)
            self.assertEqual(counts["journal_connections"],2)
            self.assertEqual(counts["other_databases"],1)

    def test_replay_transcript_cannot_change_candidate(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)
            for key in replay.FILES:
                (path/(key+".json")).write_bytes(b"{}")
            _, before = replay.transcript(path, migration.ORIGINAL)
            _, after = replay.transcript(path, migration.REPAIRED)
            self.assertNotEqual(before,after)
            self.assertNotEqual(after,replay.transcript(path,migration.TASK_FIX)[1])
            (path/"pack.json").write_bytes(b"null")
            self.assertNotEqual(after,replay.transcript(path,migration.REPAIRED)[1])
            (path/"pack.json").unlink()
            with self.assertRaisesRegex(ValueError,"25 records"):
                replay.transcript(path,migration.REPAIRED)
