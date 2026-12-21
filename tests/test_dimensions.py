"""Physical unit consistency is independent of numerical equality and optimality."""
from copy import deepcopy
from dataclasses import replace
import json
from pathlib import Path
from unittest import TestCase

from core.contracts import declare_contract
from core.dimensions import check, parse
from core.math import Diagnostic, load
from core.problem import declare
from core.wire import REPORT
from formal import kernel
from formal.revision import render
from frontends.task import compile_task, execute

ROOT = Path(__file__).resolve().parents[1]


def task(name):
    return load(ROOT/"examples/tasks"/(name+".json"))


def priced(*, objective=None, constraints=None, bound=None):
    model = declare(dict(schema="orproof.problem.v1",
                         params={"price":"Nat","n":"Nat","limit":"Nat","units":"Nat"},
                         decisions={"y":{"type":["Vec","n","Nat"],"domain":[0,3]}},
                         assumptions=[], constraints=constraints or [], direction="minimize",
                         objective=objective or ["sum","i","n",["*","price",["at","y","i"]]]))
    guarantee = dict(kind="ratio", amount=2, reference="lower", bound=bound if bound is not None else 0)
    return declare_contract(model,dict(schema="orproof.contract.v1",scope="family",actions="all",
                                      stop="solution",steps=None,guarantees=[guarantee]))


LABELS = dict(parameters=dict(n="count", price="CNY/piece", limit="CNY", units="piece"),
              decisions=dict(y="piece"), objective="CNY")


class Dimensions(TestCase):
    def test_composition_and_exact_scaling(self):
        index = check(priced(bound=["*","price","units"]), LABELS)
        self.assertEqual(index["terms"]["/objective"]["powers"], {"CNY":1})
        self.assertEqual(index["variables"]["price"], {"CNY":1,"piece":-1})
        quota = check(priced(objective=["ceil_div","limit","price"]), dict(LABELS, objective="piece"))
        self.assertEqual(quota["terms"]["/objective"]["powers"], {"piece":1})
        self.assertEqual(parse("kg*m/s/s*m", "/"), {"kg":1,"m":2,"s":-2})
        for invalid in ("", "CNY//piece", "/time", "mass ", "s*", "10", None, "a"*129):
            with self.assertRaisesRegex(Diagnostic, "E_UNIT"):
                parse(invalid, "/test")

    def test_hidden_branch_index_and_bound(self):
        for goal, path in (
                (priced(objective=["max", "limit", "units"]), "/objective/2"),
                (priced(objective=["maximum","i","n","limit","units"]), "/objective/4"),
                (priced(constraints=[["or",True,["<=","units","limit"]]]), "/constraints/0/2/2"),
                (priced(constraints=[["==",["at","y","limit"],0]]), "/constraints/0/1/2"),
                (priced(objective=["sum","i","limit","limit"]), "/objective/2"),
                (priced(bound="units"), "/contract/guarantees/0/bound"),
                (priced(bound="n"), "/contract/guarantees/0/bound")):
            with self.subTest(path=path), self.assertRaises(Diagnostic) as error:
                check(goal, LABELS)
            self.assertEqual((error.exception.code,error.exception.path), ("E_UNIT",path))

    def test_mixed_capacity_and_changed_unit_receipt(self):
        m = task("pack")
        saved = execute(ROOT,m,[])
        for group, key, label, location in (
                ("parameters","capacity","piece","/constraints/0/2"),
                ("parameters","n","kg","/units/parameters/n"),
                ("parameters","v","mass","/objective"),
                ("decisions","x","hour","/constraints/0/2")):
            other = deepcopy(m)
            other["units"][group][key] = label
            with self.assertRaises(Diagnostic) as failure:
                compile_task(ROOT,other)
            self.assertEqual((failure.exception.code,failure.exception.path), ("E_UNIT",location))
        other = deepcopy(m)
        other["units"]["parameters"].update(capacity="kg", w="kg")
        fresh = execute(ROOT,other,[])
        self.assertEqual(saved["execution"]["output"],fresh["execution"]["output"])
        for field in ("task_ref","revision_ref"):
            self.assertNotEqual(saved["compiled"][field], fresh["compiled"][field])
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            execute(ROOT,other,[],saved=saved)
        for name in ("schedule","pack","periods-bc"):
            seed = compile_task(ROOT,task(name))
            index = seed.index()
            self.assertEqual(index["dimensions"]["contract"],index["contract_ref"])
            if name != "periods-bc":
                derived = seed.revise(task(name+"-changes")[0])
                self.assertEqual(derived.index()["dimensions"],index["dimensions"])

    def test_ordered_wire_preserves_unit_theorem_and_real_edits_change_it(self):
        for name in ("schedule", "pack"):
            raw = task(name)
            sent = REPORT.parse(REPORT.encode(raw, "/manifest").decode("utf8"), "/manifest")
            raw["units"] = dict(reversed(list(sent["units"].items())))
            params = sent["units"]["parameters"]
            raw["units"]["parameters"] = dict(reversed(list(params.items())))
            for change in (None, task(name+"-changes")[0]):
                original, wire = (compile_task(ROOT, m) for m in (raw, sent))
                if change:
                    original, wire = original.revise(change), wire.revise(change)
                execution = execute(ROOT, raw, [change] if change else [])["execution"]
                self.assertEqual((original.id, original.documents), (wire.id, wire.documents))
                expected = render(original, execution)
                actual = render(wire, execution)
                self.assertEqual(kernel.digest(expected[0]), kernel.digest(actual[0]))
                self.assertEqual(expected[1:], actual[1:])
            changed = deepcopy(raw)
            changed["units"]["parameters"]["n"] = "index"
            revised = compile_task(ROOT, changed)
            base = compile_task(ROOT, raw)
            self.assertNotEqual(revised.task_ref, base.task_ref)
            self.assertNotEqual(render(revised, execute(ROOT, changed, [])["execution"])[0],
                                render(base, execute(ROOT, raw, [])["execution"])[0])

    def test_lean_independently_rechecks_units(self):
        kernel.build(kernel.ROOT)
        self.assertEqual(kernel.lake(kernel.ROOT, "build", "ORProof.VectorTask").returncode,0)
        m = task("schedule")
        m["units"]["parameters"]["p"] = "CNY/piece*piece"
        m["units"]["objective"] = "CNY"
        current = compile_task(ROOT,m)
        execution = execute(ROOT,m,[])["execution"]
        source, names, proof = render(current,execution)
        self.assertEqual(proof["source_check"]["units"]["physical_meaning"],"open")
        status, axioms, _ = kernel.check_module(kernel.ROOT,source,names)
        self.assertEqual(status,"accepted")
        for key in ("sourceUnitLabels","sourceUnits"):
            self.assertIn(key,axioms)
            self.assertEqual(axioms[key],[])
        # Simulate a faulty host. Keep the exact same point, costs and bounds.
        # A changed typed label alone and a shared source/IR error fail separately.
        for same_error in (False,True):
            units, documents = deepcopy(current.units), dict(current.documents)
            units["objective"] = "mass"
            if same_error:
                documents["units"] = json.dumps(units)
            changed = replace(current,units=units,documents=tuple(documents.items()))
            source, names, _ = render(changed,execution)
            status, _, log = kernel.check_module(kernel.ROOT,source,names)
            self.assertNotEqual(status,"accepted")
            expected = "sourceUnits" if same_error else "sourceUnitLabels"
            line = next(i for i,s in enumerate(source.splitlines(),1) if s.startswith("theorem "+expected+" "))
            self.assertIn(f"Replay.lean:{line}:",log)
