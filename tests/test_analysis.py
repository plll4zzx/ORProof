from copy import deepcopy
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import json
import unittest

from core.analysis import assess_point, class_lower, compare, declare_analysis, replay_class_lower
from core.contracts import declare_contract
from core.math import Diagnostic, elaborate, load
from core.problem import declare
from formal.analysis import render, verify_floor
from formal.kernel import ROOT, build, check_module
from frontends.analysis import inspect

EX = Path(__file__).resolve().parents[1] / "examples"
A = EX / "analysis"
P = declare(load(EX / "two_machines.json"))


def jobs(*p):
    return P.bind(dict(n=len(p), p=p))


def task(reference="b01", settings=None, subject=P):
    spec = load(A / f"{reference}.json") if type(reference) is str else reference
    return declare_analysis(declare_contract(subject, spec), settings or load(A / "offline.json"))


class TaskTests(unittest.TestCase):
    def test_exact_reductions(self):
        self.assertEqual(elaborate(["ceil_div", 2**100 + 1, 2], {}).evaluate({}), 2**99 + 1)
        self.assertEqual(elaborate(["maximum", "i", 3, "i", 9], {}).evaluate({}), 2)
        self.assertEqual(elaborate(["maximum", "i", 0, "i", 9], {}).evaluate({}), 9)
        with self.assertRaisesRegex(Diagnostic, "E_ZERO"):
            elaborate(["ceil_div", 1, 0], {}).evaluate({})
        with self.assertRaisesRegex(Diagnostic, "E_TYPE"):
            elaborate(["ceil_div", -1, 2], {})
        with self.assertRaisesRegex(Diagnostic, "E_UNBOUND"):
            elaborate(["maximum", "i", 0, "i", "i"], {})

    def test_three_references(self):
        tasks = [task(name) for name in ("half", "b01", "optimum")]
        self.assertEqual(len({t.id for t in tasks}), 3)
        self.assertEqual(len({t.reference_id for t in tasks}), 3)
        self.assertEqual(len({t.algorithm_class.id for t in tasks}), 1)
        for case, expected in [
            ((2, 2, 2), [3, 3, 4]), ((3, 1), [2, 3, 3]),
            ((1, 1, 1), [Fraction(3, 2), 2, 2]), ((), [0, 0, 0])
        ]:
            self.assertEqual([compare(t, jobs(*case)).benchmark for t in tasks], expected)
        self.assertEqual(assess_point(tasks[0], jobs(3, 1), {"m": [0, 1]})["status"], "violated")
        self.assertEqual(assess_point(tasks[1], jobs(3, 1), {"m": [0, 1]})["status"], "satisfied")

    def test_independent_identities(self):
        original = task()
        for field, value in [("encoding", "unary"), ("limits", dict(steps=10, reads=None,
                                                                       writes=None, comparisons=None))]:
            spec = load(A / "offline.json")
            spec["computation"][field] = value
            self.assertNotEqual(original.id, task(settings=spec).id)
        online = task(settings=load(A / "online.json"))
        self.assertNotEqual(original.id, online.id)
        self.assertEqual(original.reference_id, online.reference_id)
        spec = load(A / "offline.json")
        spec["algorithm_class"]["membership"] = "deterministic_total"
        self.assertNotEqual(original.algorithm_class.id, task(settings=spec).algorithm_class.id)
        self.assertNotEqual(original.id, task(settings=spec).id)
        a, b = original.bind_subject("programA@1"), original.bind_subject("programB@1")
        self.assertNotEqual(a.id, b.id)
        self.assertEqual(a.task.id, b.task.id)
        self.assertNotEqual(a.goals(), b.goals())
        with self.assertRaisesRegex(Diagnostic, "E_QUANTIFIER"):
            original.bind_subject("a", "first")
        fixed = task(dict(load(A / "b01.json"), actions="fixed"))
        self.assertNotEqual(fixed.bind_subject("a", "first").id, fixed.bind_subject("a", "last").id)

    def test_version_and_budget(self):
        bad = dict(load(A / "b01.json"), computation_ref="hidden")
        with self.assertRaisesRegex(Diagnostic, "E_UNKNOWN"):
            task(bad)
        spec = load(A / "offline.json")
        spec["computation"]["charged_phases"].remove("preprocess")
        with self.assertRaisesRegex(Diagnostic, "E_CHARGES"):
            task(settings=spec)
        spec = load(A / "offline.json")
        spec["computation"]["limits"]["reads"] = 3
        rules = task(settings=spec).computation
        with self.assertRaisesRegex(Diagnostic, "E_UNMETERED"):
            rules.check_budget({})
        with self.assertRaisesRegex(Diagnostic, "E_RESOURCE"):
            rules.check_budget({"reads": 4})
        spec["computation"]["oracles"] = {"score": dict(signature="Cost", readable_inputs=["p"],
            charges={"reads": 1}, guarantees=["exact"], failure_exits=["timeout"])}
        self.assertNotEqual(rules.id, task(settings=spec).computation.id)
        spec["computation"]["oracles"]["score"]["charges"] = {}
        with self.assertRaisesRegex(Diagnostic, "E_CHARGES"):
            task(settings=spec)
        online = task(settings=load(A / "online.json")).computation
        online.require_read("p", "/score", position=1, arrived=2)
        for p in (None, 2, -1):
            with self.assertRaisesRegex(Diagnostic, "E_VISIBILITY"):
                online.require_read("p", "/score", position=p, arrived=2)

    def test_maximize_and_additive(self):
        model = declare(load(EX / "knapsack.json"))
        i = model.bind(load(EX / "items.json"))
        point = dict(x=[0, 0, 0, 0, 1])
        settings = load(A / "offline.json")
        obs = settings["computation"]["observations"]
        settings["computation"]["observations"] = {d.name: obs["n"] for d in model.params}
        ratio = task("optimum", settings, model)
        self.assertEqual(assess_point(ratio, i, point)["violation"], {"rat": [5, 3]})
        maximum = verify_floor(ratio, i, class_lower(ratio, i)["certificate"])
        self.assertEqual(maximum["status"], "kernel_lower_checked", maximum["kernel"]["log"])
        spec = load(A / "optimum.json")
        spec["guarantees"][0].update(kind="additive", amount=4)
        add = task(spec, settings, model)
        self.assertEqual(assess_point(add, i, point)["violation"], {"rat": [1, 1]})
        with self.assertRaisesRegex(Diagnostic, "E_CLASS_SCOPE"):
            class_lower(add, i)

    def test_single_bad_exit_cannot_prove_class_lower(self):
        t, instance = task(), jobs(1, 1, 2)
        bad = assess_point(t, instance, {"m": [0, 1, 0]})
        self.assertEqual((bad["status"], bad["scope"]), ("violated", "decision_only"))
        self.assertEqual(bad["violation"], {"rat": [1, 3]})
        with self.assertRaisesRegex(Diagnostic, "E_MISSING"):
            replay_class_lower(t, instance, bad)
        result = class_lower(t, instance)
        self.assertEqual(result["lower"], {"rat": [1, 1]})
        self.assertEqual(result["tightness"], "open")

    def test_replay_rejects_tampering(self):
        t, instance = task(), jobs(2, 2, 2)
        r = class_lower(t, instance)
        self.assertEqual(r["status"], "requires_kernel")
        self.assertEqual(r["comparison"]["checked"], 8)
        self.assertEqual(r["lower"], {"rat": [4, 3]})
        self.assertEqual(class_lower(task("optimum"), instance)["lower"], {"rat": [1, 1]})
        spec = load(A / "offline.json")
        spec["algorithm_class"]["membership"] = "deterministic_total"
        for wrong in [task("half"), task("optimum"), task(settings=spec), task(settings=load(A / "online.json"))]:
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                replay_class_lower(wrong, instance, r["certificate"])
        for field in ("lower", "comparison", "task", "reference", "instance", "algorithm_class"):
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                replay_class_lower(t, instance, {**r["certificate"], field: "changed"})
        self.assertEqual(class_lower(t, instance, limit=7)["status"], "unknown")
        with self.assertRaisesRegex(Diagnostic, "E_CLASS_SCOPE"):
            class_lower(task(dict(load(A / "b01.json"), stop="bounded", steps=10)), instance)

    def test_invalid_reference_and_empty(self):
        spec = load(A / "b01.json")
        spec["guarantees"][0]["bound"] = 6
        self.assertEqual(class_lower(task(spec), jobs(2, 2, 2))["status"], "blocked")
        empty = declare(dict(load(EX / "two_machines.json"), constraints=[False]))
        result = class_lower(task("optimum", subject=empty), empty.bind(dict(n=0, p=[])))
        self.assertEqual(result["status"], "empty")
        self.assertNotIn("certificate", result)

    def test_replay_saved_report_does_not_trust_receipt(self):
        with TemporaryDirectory() as folder:
            config = Path(folder) / "analysis.json"
            config.write_text(json.dumps(dict(load(A / "offline.json"), trust="exact_finite")), encoding="utf8")
            args = SimpleNamespace(problem=EX / "two_machines.json", contract=A / "b01.json",
                                   analysis=config, data=[A / "odd.json"], on=0, limit=8,
                                   class_lower=True, point=None, replay=None)
            saved = inspect(args)
            saved["result"]["status"] = "kernel_lower_checked"
            args.replay = Path(folder) / "report.json"
            args.class_lower = False
            args.replay.write_text(json.dumps(saved), encoding="utf8")
            replayed = inspect(args)
            self.assertEqual(replayed["result"]["status"], "finite_lower_checked")
            saved["result"]["certificate"]["lower"] = {"rat": [5, 3]}
            args.replay.write_text(json.dumps(saved), encoding="utf8")
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                inspect(args)

    def test_positive_optimum_zero_bound(self):
        spec = load(A / "b01.json")
        spec["guarantees"][0]["bound"] = 0
        t, i = task(spec), jobs(1)
        result = verify_floor(t, i, class_lower(t, i)["certificate"])
        self.assertEqual(result["status"], "kernel_lower_checked", result["kernel"]["log"])
        self.assertEqual(result["lower"], "no_finite_ratio")

    def test_kernel_checks_bounds_and_zero_branch(self):
        for name, point, expected in [
                ("b01", jobs(2, 2, 2), [4, 3]), ("optimum", jobs(2, 2, 2), [1, 1]),
                ("half", jobs(1, 1, 1), [4, 3]), ("b01", jobs(), [1, 1])]:
            with self.subTest(reference=name, params=point.parameters):
                t = task(name)
                r = verify_floor(t, point, class_lower(t, point)["certificate"])
                self.assertEqual(r["status"], "kernel_lower_checked", r["kernel"]["log"])
                self.assertEqual(r["lower"]["rat"], expected)
                self.assertEqual(set(r["kernel"]["axioms"]),
                                 {"checkedOptimum", "checkedReference", "checkedWitness", "checkedFloor"})

    def test_kernel_rejects_false_targets(self):
        t, i = task(), jobs(2, 2, 2)
        cert = class_lower(t, i)["certificate"]
        build(ROOT)
        for change in ("lower", "witness"):
            bad = deepcopy(cert)
            if change == "lower":
                bad["lower"] = {"rat": [5, 3]}
            else:
                bad["comparison"]["witness"]["m"] = [0, 0, 0]
            # Deliberately bypass the normal Python precheck to exercise the independent kernel.
            source, names, _ = render(t, i, bad)
            status, _, log = check_module(ROOT, source, names)
            self.assertNotEqual(status, "accepted", log)
