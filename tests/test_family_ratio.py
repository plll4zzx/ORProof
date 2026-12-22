"""A non-optimal algorithm, a sharp guarantee, and independent source and sign checks."""
import json
from itertools import product
from unittest import TestCase

from core.analysis import compare
from core.math import Diagnostic, load
from core.program import run
from formal import family_goal, family_graph, kernel
from frontends import family_evidence, task
from tests.p7.unweighted import ROOT, PIN
from tests.test_family_goal import change, minimum, DIRECT

DIR = ROOT/"examples/p7/secondary"
PROFILE = "SecondaryFamily.json"
APPROVED = "6e9dc49199b38ea4f24ffec750586b484b29fe033dd4b16c4e1ce4139471260d"


def compile_documents(manifest, docs):
    for k, text in docs.items():
        manifest["imports"][k]["sha256"] = kernel.digest(text)
    return task.compile_task(None, manifest, documents=docs)


def minimization(reference="optimum", bound="a", *, negative=False, extra=False):
    _, manifest, docs = minimum()
    model = json.loads(docs["problem"])
    if not negative:
        model["assumptions"][0][1] = 0
    contract = json.loads(docs["contract"])
    g = dict(kind="ratio", amount={"rat":[-6,-4]}, reference=reference)
    if reference != "optimum":
        g.update(bound=bound)
    contract.update(guarantees=[g], stop="solution")
    docs.update(problem=json.dumps(model), instance='{"a":0}', contract=json.dumps(contract),
                library=(ROOT/"library/instance_lemmas.json").read_text(encoding="utf8"))
    if extra:
        docs["program"] = docs["program"].replace("x = a", "x = min(a + 1, 7)")
    return compile_documents(manifest, docs)


class RatioGoals(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", *family_graph.MODULES).check_returncode()
        cls.current = task.compile_task(ROOT, load(DIR/"task.json"))
        cls.bundle = family_graph.package(PROFILE, APPROVED)

    def test_tight_ratio_is_not_global_optimality(self):
        goal = family_goal.preview(self.current)
        report, _ = family_evidence.review((DIR/"task.json").read_text(encoding="utf8"), None,
                                           PIN, PROFILE, APPROVED)
        proof = report["task"]["proof"]
        self.assertEqual((proof["point"], proof["objective"], proof["optimum"], proof["benchmark"]),
                         ({"x":0, "y":1}, {"rat":[1,1]}, {"rat":[2,1]}, {"rat":[2,1]}))
        graph, = report["revisions"]
        self.assertEqual((proof["status"], graph["status"], report["acceptance"]), ("proved","proved","open"))
        self.assertEqual(graph["dependencies"][graph["theorem"]], ["ORProof.Secondary.fill"])
        self.assertEqual(goal["approximation"], graph["approximation"])
        self.assertNotIn("optimality", graph)
        links = {v["kind"]:v["family"]["aspect"] for v in graph["goals"].values() if "family" in v}
        self.assertEqual(links["quality"], "multiplicative_ratio")
        self.assertEqual(links["reference_validity"], "nonnegative_upper")
        self.assertNotIn("global_optimum", links.values())

    def test_stronger_factor_passes_one_sample_but_fails_in_lean(self):
        manifest = load(DIR/"task.json")
        docs = {k:task.source(ROOT, k, v) for k,v in manifest["imports"].items()}
        contract = json.loads(docs["contract"])
        contract["guarantees"][0]["amount"] = {"rat":[3,2]}
        docs["contract"] = json.dumps(contract)
        tight = compile_documents(manifest, docs)
        self.assertEqual(run(tight.revision.program, tight.analysis, tight.instance)["status"], "counterexample")
        docs["instance"] = '{"a":1,"b":0,"capacity":1}'
        sample = compile_documents(manifest, docs)
        execution = task.execute(None, manifest, [], prove=True, cold=True, documents=docs)
        proof = execution["proof"]
        self.assertEqual(proof["status"], "proved")
        profile, target, fragments = self.bundle
        with self.assertRaises(Diagnostic):
            family_graph.context(profile, sample.index())
        # Even a newly reviewed import cannot authorize the old proof for a stronger proposition.
        updated = dict(profile, imports=dict(profile["imports"], contract=kernel.digest(docs["contract"])))
        graph = family_graph.graph((updated,target,fragments), sample, execution["execution"], proof, proof["toolchain"])
        self.assertEqual(graph["status"], "open")
        self.assertEqual(graph["failed_declarations"], ["ORProof.Secondary.sourceRatio"])
        self.assertFalse(any("family" in v for v in graph["goals"].values()))

    def test_domain_reference_and_fraction_are_checked_from_original_json(self):
        for updates, field in [({"amount":{"rat":[5,3]}}, "amount"), ({"bound":["*", 2, "capacity"]}, "bound"),
                               ({"reference":"lower"}, None), ({"amount":{"rat":[1,0]}}, None),
                               ({"amount":{"rat":[2,-1]}}, None), ({"amount":{"rat":[2,3]}}, None)]:
            raw = change(self.current, "contract", lambda c:c["guarantees"][0].update(updates))
            with self.subTest(updates=updates), self.assertRaises(Diagnostic) as error:
                family_goal.preview(raw)
            self.assertEqual(error.exception.code, "E_BINDING")
            self.assertEqual(error.exception.path, "/contract/guarantees/0/"+field if field else "/contract")
        optimum = change(self.current, "contract", lambda c:c.update(
            guarantees=[dict(kind="ratio", amount=2, reference="optimum")]))
        with self.assertRaises(Diagnostic) as failure:
            family_goal.preview(optimum)
        self.assertEqual(failure.exception.path, "/contract/guarantees/0/reference")

    def test_zero_minimum_and_invalid_lower(self):
        bad = minimization(extra=True)
        self.assertEqual(run(bad.revision.program, bad.analysis, bad.instance)["status"], "counterexample")
        for b, reason in [(1,"invalid_bound"), (-1,"nonnegative_domain_required")]:
            c = minimization("lower", b)
            self.assertEqual(compare(c.analysis, c.instance).reason, reason)

    def test_maximum_against_every_competitor_including_negative_rivals(self):
        _, manifest, docs = minimum()
        model = json.loads(docs["problem"])
        model.update(direction="maximize", constraints=[["<=", "x", "a"]])
        model["assumptions"][0][1] = 0
        contract = json.loads(docs["contract"])
        contract.update(stop="solution", guarantees=[dict(kind="ratio", reference="optimum", amount=2)])
        docs.update(contract=json.dumps(contract), instance='{"a":1}')
        for lower in (0, -7):
            model["decisions"]["x"]["domain"][0] = lower
            docs["problem"] = json.dumps(model)
            current = compile_documents(manifest, docs)
            preview = family_goal.preview(current)
            self.assertIn("1 * y0 ≤ 2 * x0", preview["approximation"]["statement"])
            self.assertEqual(self.audit_scalar(current), "accepted" if lower == 0 else "open")
            self.assertEqual(compare(current.analysis, current.instance).reason,
                             "" if lower == 0 else "nonnegative_domain_required")

    def test_optimal_root_cannot_label_a_ratio_proof(self):
        profile, target, fragments = self.bundle
        names = [n.replace("sourceRatio", "sourceOptimal") for n in profile["declarations"]]
        wrong = (dict(profile, declarations=names), target, fragments)
        execution = run(self.current.revision.program, self.current.analysis, self.current.instance)
        with self.assertRaises(Diagnostic) as failure:
            family_graph.generate(wrong, self.current, execution)
        self.assertEqual(failure.exception.code, "E_SCOPE")

    def test_exact_fraction_and_both_minimum_references(self):
        for ref in ("optimum", "lower"):
            current = minimization(ref)
            goal = family_goal.preview(current)
            self.assertEqual(goal["approximation"]["amount"], {"rat":[3,2]})
            self.assertIn("2 * x0 ≤ 3 * ", goal["approximation"]["statement"])
            self.assertEqual(self.audit_scalar(current), "accepted")
            # A negative objective is possible away from the nonnegative sample.
            negative = minimization(ref, negative=True)
            self.assertEqual(compare(negative.analysis, negative.instance).status, "instance_checked")
            self.assertEqual(self.audit_scalar(negative), "open")

    def audit_scalar(self, current):
        proof = DIRECT.split("theorem checked")[0].replace("sourceOptimal", "sourceRatio")
        quality = ("by intro y h; omega" if current.analysis.guarantee.reference == "optimum" else
                   "⟨by omega, by intro y h; omega, by omega⟩")
        proof = proof.replace("⟨lo,hi⟩", "⟨by omega,by omega⟩").replace("fun _ h => h.2", quality)
        proof = proof.replace("intro a lo hi m", "intro a lo hi m\n  simp only [Int.ofNat_eq_coe] at *")
        src = """import ORProof.FamilySource
namespace ORProof.Minimum
open StackMachine
""" + family_goal.goals(current, "ORProof.Minimum") + """
end ORProof.Minimum
""" + proof + """
end ORProof.Minimum
run_cmd ORProof.audit `ORProof.Minimum.sourceRatio
"""
        status, _, log = kernel.audited_module(kernel.ROOT, src, ["ORProof.Minimum.sourceRatio"])
        if status != "accepted":
            self.assertIn("omega could not prove", log)
        return status

    def test_independent_box_enumeration(self):
        for a,b,c in product(range(10), range(10), range(17)):
            current = self.current
            inst = current.instance.problem.bind(dict(a=a,b=b,capacity=c))
            result = run(current.revision.program, current.analysis, inst)
            self.assertEqual(result["status"], "execution_checked")
            x,y = (result["output"]["point"][k] for k in ("x","y"))
            points = [(u,v) for u,v in product(range(8), repeat=2) if u<=a and v<=b and u+v<=c]
            best = max(2*u+v for u,v in points)
            self.assertIn((x,y), points)
            bound = 2*min(c,min(7,a)+min(7,b))
            self.assertLessEqual(best, bound)
            self.assertLessEqual(bound, 2*(2*x+y))
