"""Metamorphic checks for organizer-generated MPS test inputs."""
from copy import deepcopy
import unittest

from tests.p7.machine_transfer import study_cases, trial, variant


class Transfer(unittest.TestCase):
    def test_same_program_on_renamed_and_reordered_data(self):
        for label,raw,ref in study_cases():
            with self.subTest(label=label):
                before = deepcopy(ref)
                data = trial.table(raw)
                n = data["n"]
                renamed,same = variant(raw,ref,list(range(n)))
                self.assertNotEqual(renamed,raw)
                self.assertEqual(trial.table(renamed),data)
                self.assertEqual(same,ref)
                order = [n-1,*range(n-1)]
                moved,proposal = variant(raw,ref,order)
                self.assertEqual(proposal["source"],ref["source"])
                self.assertEqual(before,ref)
                other = trial.table(moved)
                self.assertEqual(other["cost"],[data["cost"][j] for j in order])
                base = data["m"]-2*n
                self.assertEqual(other["a"][:base*n],
                                 [data["a"][i*n+j] for i in range(base) for j in order])
                self.assertEqual(other["b"],data["b"])
                _,restored = variant(moved,proposal,[*range(1,n),0])
                self.assertEqual(restored,ref)
                run = trial.execute(moved,ref["source"])[-1]
                if label.startswith("assignment"):
                    self.assertEqual(run["status"],"counterexample")
                    self.assertEqual(run["exit"]["reason"],"infeasible_point")
                else:
                    self.assertEqual(run["status"],"execution_checked")

    def test_proposal_mapping_and_invalid_orders(self):
        _,raw,ref = next(study_cases())
        self.assertEqual(trial.table(raw)["n"],7)
        ref["parts"][0]["split"] = [[0,2],[7,3]]
        _,proposal = variant(raw,ref,[6,*range(6)])
        self.assertEqual(proposal["parts"][0]["form"],[[2,1]])
        self.assertEqual(proposal["parts"][0]["split"],[[0,2],[1,3]])
        self.assertEqual(proposal["witnesses"]["part0"]["rows"],[[10,1]])
        for order in ([0]*7,[False,*range(1,7)],list(range(6)),list(range(1,8))):
            with self.assertRaises(ValueError):
                variant(raw,ref,order)
        with self.assertRaises(ValueError):
            variant(raw+b"garbage",ref,list(range(7)))
