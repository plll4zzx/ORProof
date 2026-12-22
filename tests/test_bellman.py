"""Check the staged optimizer against raw path enumeration and independent Lean decoding."""
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from random import Random
from unittest import TestCase
from unittest.mock import patch

from core.analysis.bellman import SCHEMA, compile_scope, reconstruct, solve
from core.analysis.scopes import StageDomain
from core.math import Diagnostic, identity, load
from formal import bellman, kernel
from frontends import bellman as cli
from tests.test_scopes import ROOT, example, rat


def pack(items):
    names = [f"c{i}" for i in range(items["capacity"]+1)]
    stages = [[dict(state=u, action=a, next=names[i-b*w], reward=b*v)
               for i, u in enumerate(names) for b, a in enumerate(("skip", "take")) if i >= b*w]
              for w, v in zip(items["w"], items["v"])]
    return dict(schema=SCHEMA, model=dict(kind="recurrence", states=names, initial=names[-1],
                stages=stages, terminal=dict.fromkeys(names, 0), direction="maximize", recovery="actions"))


def number(v):
    return Fraction(v) if type(v) is int else Fraction(*v["rat"])


def paths(m, i, s):
    if i == len(m["stages"]):
        yield number(m["terminal"][s]), []
    else:
        for e in m["stages"][i]:
            if e["state"] == s:
                for total, actions in paths(m, i+1, e["next"]):
                    yield number(e["reward"]) + total, [e["action"]] + actions


def verify(scope, candidate=None):
    answers = solve(scope, candidate)
    proof = bellman.certify(json.dumps(scope), json.dumps(candidate) if candidate else None, answers)
    return answers[0], proof


class BellmanChecks(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.build(kernel.ROOT)
        kernel.lake(kernel.ROOT, "build", "ORProof.Bellman").check_returncode()

    def reject_in_kernel(self, scope, answer, claim="checked", candidate=None):
        # Intentionally submit untrusted cells straight to the Lean audit.
        domain, scale = compile_scope(scope)
        code, names = bellman.render(json.dumps(scope), json.dumps(candidate) if candidate else None,
                                      answer, scale, domain.minimize)
        status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
        self.assertNotEqual(status, "accepted", log[:450])
        self.assertIn("sorryAx", axioms[claim], log[:450])
        if claim == "checked":
            self.assertIn("sorryAx", axioms["recoveredOptimum"])

    def check_all_states(self, scope):
        m = scope["model"]
        rows = solve(scope)
        with patch.object(StageDomain, "backward", side_effect=AssertionError):
            reconstruct(scope, None, rows)
        policy = [dict(r) for r in rows[0]["rows"]]
        for i, row in enumerate(policy):
            self.assertEqual(list(row), m["states"])
            for s, (units, _) in row.items():
                options = list(paths(m, i, s))
                goal = min if m["direction"] == "minimize" else max
                optimum = goal(v for v, _ in options)
                self.assertEqual(Fraction(units, rows[0]["scale"]), optimum)
                state, actions = s, []
                for j in range(i, len(m["stages"])):
                    a = policy[j][state][1]
                    actions.append(a)
                    state, = [e["next"] for e in m["stages"][j] if e["state"] == state and e["action"] == a]
                self.assertIn((optimum, actions), options)

    def test_complete_policies_against_exhaustive_paths(self):
        rng = Random(1138)
        for n, horizon, sense in product(range(1, 5), range(1, 6), ("minimize", "maximize")):
            states = [f"s{i}" for i in range(n)]

            def cost():
                return rat(rng.randrange(-5, 6), rng.choice([-3, 1, 2, 4]))

            stages = [[dict(state=s, next=rng.choice(states), action=f"a{k}", reward=cost())
                       for s in states for k in range(rng.randint(1, 3))] for _ in range(horizon)]
            m = dict(kind="recurrence", states=states, initial=states[-1], direction=sense,
                     recovery="actions", stages=stages, terminal={s: cost() for s in states})
            self.check_all_states(dict(schema=SCHEMA, model=m))

    def test_knapsack_against_original_binary_choices(self):
        items = load(ROOT/"examples/items.json")
        scope = pack(items)
        answer, proof = verify(scope)
        best = max(sum(b*v for b, v in zip(bits, items["v"])) for bits in product([0, 1], repeat=items["n"])
                   if sum(b*w for b, w in zip(bits, items["w"])) <= items["capacity"])
        self.assertEqual(answer["value"], [best, 1])
        self.assertEqual([e["action"] for e in answer["path"]], ["take", "take", "skip", "take", "skip"])
        self.assertEqual(answer["path"][-1]["dst"], "c0")
        self.assertEqual((proof["stages"], proof["states"]), (5, 11))
        self.assertIn("allCells", proof["axioms"])
        self.assertEqual(proof["original_state_sufficiency"], "open")
        self.check_all_states(scope)

    def test_forbid_using_one_item_twice(self):
        s, c = example("single-item")
        answer, _ = verify(s, c)
        bad = dict(actions=["take", "take"], value=6)
        with self.assertRaisesRegex(Diagnostic, "E_RECOVERY"):
            solve(s, bad)
        repeated = deepcopy(answer)
        repeated["path"].append(dict(src="c2", action="take", dst="c0", gain=3))
        self.reject_in_kernel(s, repeated)
        # Updating capacity upwards within the same stage would read the new value at c2.
        answer["rows"][0][-1][1][0] = 6
        answer["value"] = [6, 1]
        self.reject_in_kernel(s, answer)
        with self.assertRaisesRegex(Diagnostic, "E_RECOVERY"):
            reconstruct(s, None, [answer])
        s["model"]["stages"] *= 2
        self.assertEqual(verify(s, bad)[0]["value"], [6, 1])

    def test_signed_terminal_and_exact_fractions(self):
        s, c = example("maintenance")
        s["model"]["stages"][2][2]["reward"] = rat(-10, -6)
        self.check_all_states(s)
        answer, proof = verify(s, c)
        self.assertEqual((answer["scale"], answer["value"]), (6, [7, 3]))
        self.assertEqual([e["gain"] for e in answer["path"]], [6, 0, 10])
        self.assertEqual(proof["direction"], "minimize")
        self.assertIn("boundSubmission", proof["axioms"])
        with self.assertRaisesRegex(Diagnostic, "E_RECOVERY"):
            solve(s, dict(c, value=rat(8, 3)))
        answer["value"] = [8, 3]
        self.reject_in_kernel(s, answer)
        answer["value"] = [7, 3]
        s["model"]["terminal"]["ready"] = 0
        self.reject_in_kernel(s, answer)

    def test_unvisited_state_needs_a_bound_and_a_tight_action(self):
        s, c = example("maintenance")
        original = solve(s, c)[0]
        for delta, code in ((-1, "E_RECOVERY"), (1, "E_BOUND")):
            answer = deepcopy(original)
            answer["rows"][0][1][1][0] += delta
            with self.assertRaisesRegex(Diagnostic, code):
                reconstruct(s, c, [answer])
            self.reject_in_kernel(s, answer)
        original["rows"][0].pop(1)
        self.reject_in_kernel(s, original)

    def test_new_better_action_or_wrong_direction_invalidates_table(self):
        s, c = example("single-item")
        answer = solve(s, c)[0]
        s["model"]["direction"] = "minimize"
        self.reject_in_kernel(s, answer)
        s["model"]["direction"] = "maximize"
        s["model"]["stages"][0].append(dict(state="c4", action="other", next="c2", reward=4))
        with self.assertRaisesRegex(Diagnostic, "E_BOUND"):
            reconstruct(s, c, [answer])
        self.reject_in_kernel(s, answer)

    def test_submission_binds_an_alternate_optimal_path(self):
        s, c = example("single-item")
        s["model"]["stages"][0][-1]["reward"] = 0
        c["value"] = 0
        chosen, _ = verify(s, c)
        default = solve(s)[0]
        self.assertEqual(chosen["path"][0]["action"], "take")
        self.assertEqual(default["path"][0]["action"], "skip")
        self.reject_in_kernel(s, default, "boundSubmission", c)
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            reconstruct(s, c, [default])
        default["path"] = chosen["path"]
        self.reject_in_kernel(s, default)

    def test_malformed_model_or_changed_report(self):
        s, c = example("maintenance")
        rows = solve(s, c)
        for k, v in (("scale", 3), ("value", [14, 6]), ("path", [])):
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                reconstruct(s, c, [dict(rows[0], **{k: v})])
        with self.assertRaisesRegex(Diagnostic, "E_CAPABILITY"):
            solve(example("expected")[0])
        with self.assertRaisesRegex(Diagnostic, "E_RECOVERY"):
            solve(s, dict(c, actions=["repair", "run", "repair"]))
        s["model"]["stages"][0] = s["model"]["stages"][0][:2]
        with self.assertRaisesRegex(Diagnostic, "E_COVERAGE"):
            solve(s)

    def test_bad_baseline_stops_before_search_and_after_proof(self):
        raw = json.dumps(example("single-item")[0])
        with patch.object(cli, "solve", side_effect=AssertionError):
            with self.assertRaisesRegex(Diagnostic, "/baseline: E_EVIDENCE"):
                cli.review(raw, None, "0"*64)
        with patch.object(cli.freeze, "verify", side_effect=[dict(status="unchanged"), dict(status="drift")]), \
                patch.object(bellman, "certify", return_value={}):
            with self.assertRaisesRegex(Diagnostic, "/baseline: E_EVIDENCE"):
                cli.review(raw, None, "pin")

    def test_review_rebuilds_instead_of_running_optimizer(self):
        s, c = example("single-item")
        raw, submitted = json.dumps(s), json.dumps(c)
        with patch.object(cli.freeze, "verify", return_value=dict(status="unchanged")):
            report, pin = cli.review(raw, submitted, "pin")
            with patch.object(StageDomain, "backward", side_effect=AssertionError):
                self.assertEqual(cli.review(raw, submitted, "pin", saved=report, expected=pin), (report, pin))
                for a, b, p in [(raw+" ", submitted, "pin"), (raw, None, "pin"), (raw, submitted, "other")]:
                    with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                        cli.review(a, b, p, saved=report, expected=pin)
                report["answers"][0]["path"][0]["dst"] = "c0"
                with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                    cli.review(raw, submitted, "pin", saved=report, expected=identity(cli.SCHEMA, report))
