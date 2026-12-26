"""Exercise the ratio protocol through real Lean, journal restarts and hostile edits."""
from copy import deepcopy
from pathlib import Path
from contextlib import closing
import sqlite3
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.agent import SCHEMA
from core.math import Diagnostic, load
from core.synthesis.gap import Study, search
from core.synthesis.progress import Progress
from examples.agent.gap import begin, finish, session
from frontends.gap_session import GapWorkspace, PATCH

ROOT = Path(__file__).resolve().parents[1]/"examples/gap"
CAP = load(ROOT/"capacity.json")
COVER = load(ROOT/"cover.json")


def send(host, op, **args):
    return host.handle(dict(schema=SCHEMA,op=op,**args))


def submit(host, before, actions):
    return send(host,"apply",cursor=before["cursor"],
                patch=dict(schema=PATCH,task=before["task"],base=before["head"],edits=actions))


def check(host, before, rules):
    return send(host,"check",cursor=before["cursor"],revision=before["head"],limits=dict(rules=rules))


class RatioSession(TestCase):
    def rejected(self, reply, code):
        self.assertEqual(reply["status"],"rejected")
        self.assertEqual(reply["result"]["diagnostic"]["code"],code)

    def test_two_hosts_cross_process_match_uninterrupted(self):
        for name,limit in [("capacity",13),("cover",9)]:
            with self.subTest(name=name), TemporaryDirectory() as td:
                task = ROOT/(name+".json")
                db = Path(td)/"agent.sqlite"
                with session(task,db,limit) as client:
                    paused = begin(client)
                    self.assertEqual(paused["remaining"]["rules"],limit-4)
                    self.assertEqual(paused["result"]["reused"],3)
                    self.assertEqual(paused["result"]["cost"]["rule_attempts"],1)
                    self.assertEqual(paused["result"]["ticket"]["pending"],"rules")
                with session(task,db,limit,paused["checkpoint"]) as client:
                    restored = client("inspect")
                    self.assertNotEqual(restored["cursor"],paused["cursor"])
                    self.assertEqual(restored["result"]["ticket"],paused["result"]["ticket"])
                    done = finish(client)
                    history = client("history")["result"]
                    self.assertEqual(history["recovery"]["rules"],4)
                    self.assertEqual(history["spent"],limit)
                    self.assertEqual(done["remaining"]["rules"],0)
                    self.assertEqual(done["result"]["reused"],4)
                    report = done["result"]["report"]
                    self.assertEqual(report["status"],"proved")
                    self.assertEqual(client("report",index=2)["result"],done["result"])
                    self.assertEqual(client("explain",index=2,goal="apply/route001")
                                     ["result"]["node"]["status"],"proved")
                with session(task,Path(td)/"cold.sqlite",limit) as client:
                    initial = client("inspect")
                    plan = client("apply",cursor=initial["cursor"],patch=dict(schema=PATCH,
                                  task=initial["task"],base=initial["head"],edits=initial["result"]["allowed"]))
                    cold = client("check",cursor=plan["cursor"],revision=plan["head"])
                    self.assertEqual(cold["result"]["report"],report)
                    self.assertEqual(cold["head"],done["head"])
                    for k,v in report["work"].items():
                        self.assertEqual(v,sum(r["cost"][k] for r in history["checks"]),k)

    def test_actual_reuse_and_changed_premise(self):
        actions = Study(CAP).actions()
        _,prefix,first = Progress().advance(CAP,actions,4)
        self.assertEqual(first["executions"],2)
        expected = search(CAP,actions=actions,budget=5)
        with patch.object(Study,"program",side_effect=AssertionError("ran a cached program")), \
             patch.object(Study,"bound",side_effect=AssertionError("solved a cached relaxation")):
            report,_,extra = Progress(prefix).advance(CAP,actions,1)
        self.assertEqual(extra["comparisons"],1)
        self.assertEqual(extra["executions"],0)
        self.assertEqual(report,expected)
        with self.assertRaisesRegex(Diagnostic,"E_PREFIX"):
            Progress(prefix).advance(COVER,Study(COVER).actions(),3)
        with self.assertRaisesRegex(Diagnostic,"E_PREFIX"):
            Progress(prefix).advance(CAP,list(reversed(actions)),3)

    def test_tickets_limits_and_consumption(self):
        w = GapWorkspace(COVER,budget=3)
        initial = send(w,"inspect")
        self.rejected(check(w,initial,4),"E_BUDGET")
        self.rejected(check(w,initial,True),"E_BUDGET")
        part = check(w,initial,2)
        ticket = part["result"]["ticket"]
        self.rejected(check(w,part,1),"E_PENDING")
        self.rejected(send(w,"resume",cursor=part["cursor"],ticket=dict(ticket,after=0)),"E_STALE")
        self.rejected(send(w,"resume",cursor=initial["cursor"],ticket=ticket),"E_STALE")
        self.rejected(send(w,"resume",cursor=part["cursor"],ticket=ticket,limits={"rules":2}),"E_BUDGET")
        done = send(w,"resume",cursor=part["cursor"],ticket=ticket)
        self.assertEqual(done["remaining"]["rules"],0)
        self.assertEqual(done["result"]["resumed_from"],0)
        self.assertEqual(done["result"]["report"]["baseline"]["lower"],5)
        self.rejected(send(w,"resume",cursor=done["cursor"],ticket=ticket),"E_STALE")
        self.rejected(check(w,done,1),"E_BUDGET")
        self.assertEqual(send(w,"history")["result"]["spent"],3)

    def test_kernel_timeout_preserves_cost_and_retries_only_proof(self):
        with TemporaryDirectory() as td:
            path = Path(td)/"retry.db"
            w = GapWorkspace(COVER,state=path,budget=3)
            with patch("frontends.gap_session._certify",side_effect=TimeoutExpired("lean",1)):
                failed = check(w,send(w,"inspect"),3)
            self.assertEqual(failed["result"]["report"]["outcome"],"kernel_timeout")
            self.assertNotIn("proof",failed["result"]["report"])
            self.assertEqual(failed["remaining"]["rules"],0)
            w = GapWorkspace(COVER,state=path,budget=3,expected=failed["checkpoint"])
            now = send(w,"inspect")
            ticket = now["result"]["ticket"]
            self.assertEqual(ticket["pending"],"verification")
            with patch.object(Study,"program",side_effect=AssertionError("charged twice")):
                done = send(w,"resume",cursor=now["cursor"],ticket=ticket)
            self.assertIn("proof",done["result"]["report"])
            self.assertFalse(any(done["result"]["cost"].values()))
            self.assertEqual(done["remaining"]["rules"],0)
            self.assertEqual(done["remaining"]["checks"],62)

    def test_timeout_cannot_advertise_an_unproved_candidate(self):
        w = GapWorkspace(COVER,checks=1)
        initial = send(w,"inspect")
        plan = submit(w,initial,[initial["result"]["allowed"][0]])
        with patch("frontends.gap_session._certify",side_effect=TimeoutExpired("lean",1)):
            row = check(w,plan,5)
        self.assertIsNone(row["result"]["ticket"])
        self.assertEqual(row["remaining"]["checks"],0)
        self.assertEqual(row["result"]["report"]["status"],"open")
        self.assertEqual(row["result"]["report"]["graph"]["status"],"proved")
        self.assertIsNone(send(w,"inspect")["result"]["latest"]["selected"])
        self.rejected(check(w,row,5),"E_BUDGET")

    def test_program_edits_undo_and_replay_charge(self):
        w = GapWorkspace(COVER,budget=10)
        first = send(w,"inspect")
        edit = dict(first["result"]["allowed"][0],body=[["let","picked",1]])
        plan = submit(w,first,[edit])
        hit = check(w,plan,5)
        report = hit["result"]["report"]
        self.assertEqual(report["graph"]["result"]["upper"],5)
        self.assertEqual(report["graph"]["proposals"]["candidate0"]["origin"],"agent")
        bad = send(w,"replay",cursor=hit["cursor"],index=0,digest="forged")
        self.rejected(bad,"E_EVIDENCE")
        again = send(w,"replay",cursor=hit["cursor"],index=0,digest=report["id"])
        self.assertEqual(again["result"]["report"],report)
        self.assertEqual(again["remaining"]["rules"],0)
        undone = send(w,"undo",cursor=again["cursor"],base=plan["head"],task=first["task"])
        self.assertEqual(undone["head"],first["head"])
        self.assertEqual(undone["remaining"]["rules"],0)
        comparison = send(w,"compare",base=first["head"],revision=plan["head"])["result"]
        self.assertEqual(comparison["base"]["status"],"unchecked")
        self.assertEqual(comparison["revision"]["digest"],report["id"])
        self.rejected(submit(w,first,[edit]),"E_STALE")

    def test_untrusted_edits_are_atomic(self):
        w = GapWorkspace(CAP,submissions=1)
        first = send(w,"inspect")
        self.assertEqual(first["result"]["model"],CAP["model"])
        self.assertEqual(first["result"]["source"]["body"][1][0],"choose")
        edit = first["result"]["allowed"][0]
        for bad,code in [(dict(edit,ratio=3),"E_UNKNOWN"),(dict(edit,parent="other"),"E_STALE"),
                         (dict(edit,body=[["let","picked",15],["update",[["index",0]]]]),"E_WRITE"),
                         (dict(edit,body=[["let","picked",["fill",100,1]]]),"E_ENCODING")]:
            reply = submit(w,first,[edit,bad])
            self.rejected(reply,code)
            self.assertEqual(reply["result"]["diagnostic"]["pointer"],"/patch/edits/1")
            self.assertEqual(reply["checkpoint"],first["checkpoint"])
            self.assertEqual(reply["remaining"]["submissions"],1)
        ok = submit(w,first,[edit])
        self.rejected(submit(w,ok,[edit]),"E_BUDGET")
        locked = GapWorkspace(CAP,writable=[])
        inspect = send(locked,"inspect")
        self.assertTrue(all(a["kind"]=="provide_proof" for a in inspect["result"]["allowed"]))
        self.rejected(submit(locked,inspect,[edit]),"E_PERMISSION")

    def test_tampered_results_commands_and_tail(self):
        for sql in ["UPDATE events SET result='{}'","UPDATE events SET command='{}'",
                    "UPDATE events SET head='bad'","DELETE FROM events","UPDATE checkpoint SET token=hex(zeroblob(32))"]:
            with self.subTest(sql=sql), TemporaryDirectory() as td:
                path = Path(td)/"session.db"
                w = GapWorkspace(CAP,state=path)
                row = submit(w,send(w,"inspect"),Study(CAP).actions())
                self.assertEqual(row["status"],"ok")
                with closing(sqlite3.connect(path)) as db, db:
                    db.execute(sql)
                db.close()
                with self.assertRaises(Diagnostic):
                    GapWorkspace(CAP,state=path)

    def test_cross_host_policy_and_writer(self):
        with TemporaryDirectory() as td:
            state = Path(td)/"study.db"
            a,b = GapWorkspace(CAP,state=state),GapWorkspace(CAP,state=state)
            p,q = send(a,"inspect"),send(b,"inspect")
            edits = p["result"]["allowed"]
            accepted = submit(a,p,edits)
            self.rejected(submit(b,q,edits),"E_STALE")
            self.assertEqual(len(send(b,"history")["result"]["revisions"]),1)
            with self.assertRaisesRegex(Diagnostic,"E_STALE"):
                GapWorkspace(CAP,state=state,expected=p["checkpoint"])
            for options in [dict(policy="next"),dict(writable=[]),dict(budget=65),dict(checks=12)]:
                with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
                    GapWorkspace(CAP,state=state,**options)
            changed = deepcopy(CAP)
            changed["model"]["unit"] = "USD"
            for other in [COVER,changed,dict(CAP,ratio=3)]:
                with self.assertRaisesRegex(Diagnostic,"E_SCOPE"):
                    GapWorkspace(other,state=state)
            new = GapWorkspace(CAP,state=state,expected=accepted["checkpoint"])
            self.rejected(submit(new,accepted,edits),"E_STALE")
