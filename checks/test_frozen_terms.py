"""An edited declaration, import, task or site invalidates the frozen terms supplement."""
from copy import deepcopy
from unittest import TestCase

from . import frozen_terms as review


class Terms(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = review.decision._read(review.bound.BASE/"close-06/terms.json",
                                         "8e40512d4250d83d4e9075d23c92f829ecda66d77a889724e8bf1141f359d70a")

    def test_candidate_and_comparators(self):
        rows = review.compare(self.data,self.data)
        self.assertEqual([r["decision"]["status"] for r in rows],["proved"]*4+["refuted","proved"])
        self.assertEqual(sum(r["domains"]["decisions"] for r in rows),120)
        self.assertEqual(self.data["modules"]["ORProof.VectorTask"][0],"ORProofF0")

    def test_source_rendering(self):
        with review.candidate.checkout(review.migration.CLIENT_FIX) as tree:
            rendered = review.render(tree)
            for name,rows in rendered.items():
                docs = review.documents(tree,name)
                for i,row in enumerate(rows):
                    saved = self.data["proofs"][name][i]
                    self.assertEqual(row["producer"],saved["producer"])
                    self.assertEqual(review.kernel.digest(review.compose(row,docs)),saved["combined"])

    def test_changed_observation(self):
        for path in (("modules","Mathlib.Order.Bounds.Basic",1),("packages","mathlib"),
                     ("proofs","pack",1,"revision"),("proofs","schedule",0,"producer"),
                     ("proofs","pack",0,"domains","goals",1,"reached"),
                     ("proofs","schedule-longest",0,"decision","status"),
                     ("refusals","short_circuit","module")):
            altered = deepcopy(self.data)
            row = altered
            for k in path[:-1]:
                row = row[k]
            row[path[-1]] = "changed"
            with self.subTest(path=path), self.assertRaises(ValueError):
                review.compare(altered,self.data)

    def test_incomplete_or_forbidden(self):
        for name in review.AUDITS:
            changed = deepcopy(self.data)
            del changed["proofs"]["schedule"][0]["axioms"][name]
            with self.subTest(name=name), self.assertRaises(ValueError):
                review.compare(changed,changed)
        changed = deepcopy(self.data)
        changed["proofs"]["pack"][0]["axioms"]["reviewOrder"] = ["sorryAx"]
        with self.assertRaises(ValueError):
            review.compare(changed,changed)
