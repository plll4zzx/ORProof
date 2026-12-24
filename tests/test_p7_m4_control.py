"""Control, exposure and proof boundaries for the M4 development study."""
from copy import deepcopy
from hashlib import sha256
from unittest import TestCase

from core.math import load
from formal import kernel
from tests.p7 import m4_close as study, m4_control as ctl, m4_discovery as search, m4_scale
from tests.p7.m4_symbolic import encode


def admit(model, seen):
    raw = encode(dict(model=model, ratio=1))
    return ctl.admit(raw, sha256(raw).hexdigest(), seen)


class Intake(TestCase):
    def test_exposure_permutation_scaling_and_commitment(self):
        for n in (4, 12, 32, 64):
            model = m4_scale.draw(n, 501)[1]
            seen = set()
            _, _, key = admit(model, seen)
            if n == 4:
                self.assertEqual(key, ctl.m4_transfer.family(model))
            model["variables"].reverse()
            model["objective"].reverse()
            for s in model["scenarios"]:
                for r in s["rows"]:
                    r.update(coefficients=[-2*x for x in reversed(r["coefficients"])],
                             sense="le" if r["sense"] == "ge" else "ge", rhs=-2*r["rhs"])
            with self.assertRaisesRegex(ValueError, "prior_exposure"):
                admit(model, seen)
        with self.assertRaisesRegex(ValueError, "commitment_mismatch"):
            ctl.admit(b"{}", "wrong", set())
        with self.assertRaises(ValueError):
            admit(study.dense(65), set())
        with self.assertRaises(ValueError):
            admit(dict(study.dense(12), quantifier="expected"), set())

    def test_no_wide_scan(self):
        source = (ctl.SOURCE/"scan.orp").read_text()
        with self.assertRaisesRegex(ValueError, "scan_budget"):
            ctl.propose(study.dense(64), ctl.compile_policy(source))

    def test_search_keeps_incomplete(self):
        rows = search.search([next(search.training())])
        self.assertEqual(len(set(row["program"] for row in rows)), 8)
        rows[2]["edits"] = [None]
        self.assertNotIn(2, search.finalists(rows))


class Proof(TestCase):
    @classmethod
    def setUpClass(cls):
        study.m4_challenge.build()
        kernel.lake(kernel.ROOT, "build", "ORProof.SymbolicMap").check_returncode()
        cls.model = load(ctl.m4_transfer.PUBLIC/"B05.json")["model"]

    def check_goal(self, model, policy, history, calls, good):
        code, names = ctl.generate(model, 1, policy, history, calls)
        status, _, log = kernel.audited_module(kernel.ROOT, code, names)
        if good:
            self.assertEqual(status, "accepted", log)
        else:
            self.assertEqual(status, "forbidden_axiom", log[:500])
            self.assertIn("tactic 'decide' proved that the proposition", log)
            self.assertIn("ORPROOF_FORBIDDEN sorryAx", log)

    def test_scan_and_feedback_mutation(self):
        policy = ctl.compile_policy((ctl.SOURCE/"scan.orp").read_text())
        history, calls = ctl.propose(self.model, policy)
        self.check_goal(self.model, policy, history, calls, True)
        calls[-1]["data"]["gaps"][0] += 1
        self.check_goal(self.model, policy, history, calls, False)

    def test_policy_and_premise_invalidation(self):
        source = next(search.programs())
        policy = ctl.compile_policy(source)
        history, calls = ctl.propose(self.model, policy)
        self.check_goal(self.model, policy, history, calls, True)
        altered = ctl.compile_policy(source.replace("i + 2", "0"))
        self.check_goal(self.model, altered, history, calls, False)
        changed = deepcopy(self.model)
        changed["constant"] += 1
        self.check_goal(changed, policy, history, calls, False)
        self.check_goal(changed, policy, *ctl.propose(changed, policy), True)

    def test_coupled_and_wrong_cut(self):
        policy = ctl.compile_policy(list(search.programs())[6])
        model = study.dense(64)
        history, calls = ctl.propose(model, policy)
        self.assertEqual(history[-1]["cost"], 64)
        self.check_goal(model, policy, history, calls, True)
        history[0]["point"] = history[-1]["point"]
        self.check_goal(model, policy, history, calls, False)

    def test_retry_retains_original_goal(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from tests.p7.m4_symbolic import parse
        model, ratio = parse(study.m4_challenge.draw("373d6de150887f788616cd97e12660bb", 5))
        with TemporaryDirectory() as tmp:
            out = Path(tmp)/"retry"
            result = study.trial(model, ratio, next(search.programs()), out)
            self.assertEqual([a["status"] for a in result["attempts"]], ["open", "accepted"])
            self.assertEqual((out/"omega.lean").read_text().replace("<;> omega", "<;> grind"),
                             (out/"grind.lean").read_text())
