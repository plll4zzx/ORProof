"""Compare raw named formulas with separately decoded indexed expressions in Lean."""
from copy import deepcopy
import json
from unittest import TestCase

from formal import kernel, named
from tests.test_revision import ROOT, example
from core.math import load


class NamedFolds(TestCase):
    @classmethod
    def setUpClass(cls):
        kernel.lake(kernel.ROOT, "build", "ORProof.Named").check_returncode()
        paths = example("schedule")["imports"]
        cls.problem, cls.data, cls.contract = (load(ROOT/paths[key]["path"])
                                               for key in ("problem", "instance", "contract"))
        cls.problem["assumptions"] = [["or", True, ["==", ["ceil_div", 1, 0], 0]]]
        cls.problem["constraints"] = [["==", ["sum", "i", "n", ["at", "m", "i"]], 1]]
        cls.problem["objective"] = ["sum", "i", "n",
                                    ["maximum", "i", "i", ["at", "p", "i"], ["at", "p", "i"]]]

    def check(self, problem, contract):
        raw = " ".join(json.dumps(json.dumps(d)) for d in (self.problem, self.data, self.contract))
        module = f"""import ORProof.Named
import ORProof.Audit
open ORProof.VectorTask
def reviewed : Model := readVectorModel {raw}
"""
        module += named.obligations(json.dumps(problem), json.dumps(contract))
        module += "".join(f"run_cmd ORProof.audit `{name}\n" for name in named.AUDITS)
        return kernel.audited_module(kernel.ROOT, module, named.AUDITS)

    def test_shadowing_outer_extent_default_and_alpha_renaming(self):
        other = deepcopy(self.problem)
        other["objective"][3][1] = "j"
        other["objective"][3][3][2] = "j"
        status, audit, log = self.check(other, self.contract)
        self.assertEqual(status, "accepted", log[:900])
        self.assertEqual(set(audit), set(named.AUDITS))

    def test_capture_omission_and_altered_guard_rejected_even_without_value_change(self):
        for change in ("capture", "extent", "default", "constraint", "guard", "reference"):
            other, contract = deepcopy(self.problem), deepcopy(self.contract)
            inner = other["objective"][3]
            if change == "capture":
                inner[1] = "j"
            elif change == "extent":
                inner[2] = 0
            elif change == "default":
                inner[4] = ["at", "p", 0]
            elif change == "constraint":
                other["constraints"].clear()
            elif change == "guard":
                other["assumptions"][0][2][1][2] = 1
            else:
                contract["guarantees"][0]["bound"] = 2
            with self.subTest(change=change):
                status, _, log = self.check(other, contract)
                self.assertNotEqual(status, "accepted")
                self.assertIn("type mismatch", log.lower(), log[:900])

    def test_unknown_operators_and_invalid_identifiers_are_not_emitted(self):
        for value in (["sum", "bad name", 1, 0], ["at", "x", 0, 1], ["apply", 1, 2],
                      ["maximum", "i", 1, 2], ["or", True], ["at", ["+", 1, 1], 0], {}):
            with self.assertRaises(ValueError):
                named.expression(value)
