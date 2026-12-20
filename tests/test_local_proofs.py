"""Revisions may reuse an implication, never its old program binding."""
from copy import deepcopy
import json
from pathlib import Path
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.dependencies import compare_graphs, compare_local, program_graph
from core.math import Diagnostic, load
from formal import kernel
from formal.local_proofs import LocalSession, environment
from formal.revision import verifier
from frontends.task import compile_task, execute

ROOT = Path(__file__).resolve().parents[1]


def example(name):
    return load(ROOT/"examples/tasks"/(name+".json"))


def edit(current, **values):
    changes = []
    for key, value in values.items():
        field = "body" if current.space.slots[key].kind=="procedures" else "expression"
        changes.append({"node":key, "op":"fill", field:value})
    return current.revise(dict(schema="orproof.revise.v1", task=current.task_ref,
                               base=current.id, edits=changes))


def goal(report, kind):
    return next(g for g in report["goals"] if g["kind"] == kind)


class LocalProofTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = environment(kernel.build(kernel.ROOT))

    def test_guard_changes_reachability_and_pending_is_never_reused(self):
        manifest = example("schedule")
        manifest["editable"].append(dict(name="guard", kind="guard", path="/body/5/4/2/3",
                                         reads=["load","machine","best"], operations=[], limit=1))
        seed = compile_task(ROOT, manifest)
        broken = edit(seed, guard=False)
        work = []
        prover = LocalSession(work=work)
        old = prover.check(seed, self.env)
        new = prover.check(broken, self.env)
        delta = compare_local(old, new)
        self.assertIn(goal(old,"guard_domain")["site"], delta["removed"])
        self.assertEqual(goal(new, "progress_or_fallback")["status"], "open")
        self.assertEqual(new["status"], "open")
        self.assertEqual(goal(old,"rank_nonnegative")["key"],goal(new,"rank_nonnegative")["key"])
        for kind in ("progress_or_fallback","selector_membership","preserve","rank_decrease"):
            self.assertNotEqual(goal(old,kind)["key"],goal(new,kind)["key"])
        again = prover.check(broken, self.env)
        self.assertEqual(again, new)
        self.assertEqual(work[-1]["rechecked"], [goal(new,"progress_or_fallback")["site"]])
        self.assertEqual(compare_local(new,again)["retry"], work[-1]["rechecked"])
        self.assertTrue(any(m["status"] != "accepted" for m in work[1]["modules"]))
        self.assertEqual(work[1]["modules"][-1]["status"], "accepted")

    def test_score_is_a_dependency_of_fixed_successors_only(self):
        with TemporaryDirectory(dir=ROOT) as folder:
            m = example("schedule")
            path = Path(folder)/"fixed.json"
            data = dict(load(ROOT/m["imports"]["contract"]["path"]), actions="fixed")
            text = json.dumps(data)
            path.write_bytes(text.encode())
            m["imports"]["contract"] = dict(path=path.relative_to(ROOT).as_posix(), sha256=kernel.digest(text))
            fixed = compile_task(ROOT,m)
            universal = compile_task(ROOT,example("schedule"))
            work = []
            prover = LocalSession(work=work)
            for seed in (universal,fixed):
                old = prover.check(seed,self.env)
                self.assertFalse(work[-1]["reused"])
                new = prover.check(edit(seed,preference=["-",1,"machine"]),self.env)
                self.assertEqual(old["status"],"local_only")
                self.assertEqual(new["status"],"local_only")
                for kind in ("guard_domain","progress_or_fallback"):
                    self.assertEqual(goal(old,kind)["key"],goal(new,kind)["key"])
                self.assertNotEqual(goal(old,"selector_membership")["key"],goal(new,"selector_membership")["key"])
                for kind in ("preserve","rank_decrease","definedness"):
                    self.assertEqual(goal(old,kind)["key"]==goal(new,kind)["key"], seed is universal)

    def test_cycle_and_callers_lose_implementation_even_when_interface_survives(self):
        c = compile_task(ROOT,example("pack"))
        before = program_graph(c)
        body = deepcopy(c.revision.parts["value_function"])
        body[0]["body"][1][3][0] = "i"  # recursive call with unchanged rank
        broken = edit(c, value_function=body)
        delta = compare_graphs(before, program_graph(broken))
        self.assertEqual(delta["procedures"]["changed"],["Best","Pack"])
        self.assertEqual(delta["interfaces"]["changed"],[])
        prover = LocalSession()
        old = prover.check(c,self.env)
        new = prover.check(broken,self.env)
        bad = [g for g in new["goals"] if g["status"]=="open"]
        self.assertEqual([(g["procedure"],g["kind"]) for g in bad],[("Best","termination")])
        self.assertEqual(new["coverage"], "open")
        self.assertEqual(goal(old,"precondition")["key"],goal(new,"precondition")["key"])
        body[0]["ensures"] = [["<=", 1, "result"]]
        changed = edit(c, value_function=body)
        self.assertEqual(compare_graphs(before,program_graph(changed))["interfaces"]["changed"],["Best"])
        updated = prover.check(changed,self.env)
        self.assertNotEqual(goal(old,"precondition")["key"],goal(updated,"precondition")["key"])
        self.assertEqual(goal(updated,"exit_contract")["status"],"open")

    def test_interruption_scope_and_report_mutation(self):
        current = compile_task(ROOT,example("schedule"))
        work = []
        prover = LocalSession(work=work)
        with patch.object(kernel,"check_module", side_effect=TimeoutExpired("lean", 1)):
            with self.assertRaises(TimeoutExpired):
                prover.check(current,self.env)
        self.assertFalse(prover.cache)
        a = prover.check(current,self.env)
        a["goals"][0]["axioms"].append("sorryAx")
        self.assertNotIn("sorryAx",prover.check(current,self.env)["goals"][0]["axioms"])
        other = prover.check(current,dict(self.env,runtime="different"))
        self.assertNotEqual(a["scope"],other["scope"])
        self.assertFalse(work[-1]["reused"])
        self.assertEqual(len(work[-1]["rechecked"]),15)
        saved = execute(ROOT, example("schedule"), [], prove=True)
        saved["proof"]["local"]["goals"][0]["uses"].clear()
        with self.assertRaisesRegex(Diagnostic, "/proof"):
            execute(ROOT, example("schedule"), [], saved=saved, prove=True)

    def test_refutation_runs_again_and_does_not_sign_family(self):
        m = example("schedule-longest")
        current = compile_task(ROOT,m)
        execution = execute(ROOT,m,[])["execution"]
        verify = verifier()
        with patch.object(kernel,"check_module",wraps=kernel.check_module) as lean:
            for _ in range(2):
                report = verify(current,execution)
                self.assertEqual(report["status"],"refuted")
                self.assertEqual(report["local"]["status"],"local_only")
                self.assertEqual(report["family"],"open")
            self.assertEqual(sum("sourceExit" in args[2] for args, _ in lean.call_args_list),2)
