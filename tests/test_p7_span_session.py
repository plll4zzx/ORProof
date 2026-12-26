"""Only unchanged modules from the immediately preceding proof may be reused."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from tests.p7 import span_session
from tests.test_p7_packing import MODEL

REVISED = MODEL.replace(b" a AC 1",b" a AC 2")
GOAL = dict(lines=None,columns=2,split=9,width=1)


def graph(raw,scope="fixed"):
    parts = span_session.Parts(raw,GOAL)
    return {node["declarations"][-1]:node["key"] for node,_ in parts.modules(raw,parts.names,scope)}


class SpanSession(TestCase):
    def test_invalidation(self):
        first,second = graph(MODEL),graph(REVISED)
        self.assertEqual(set(first),set(second))
        shared = {name for name in first if first[name]==second[name]}
        self.assertEqual(shared,{"ORProof.SparseSpan.fromStart","span0"})
        suffix = graph(MODEL+b"\n")
        self.assertEqual({k for k in first if first[k]!=suffix[k]},{"columnsFromBytes"})
        self.assertFalse(set(first.values()) & set(graph(MODEL,"changed").values()))

    def test_stale_input_or_missing_declaration(self):
        parts = span_session.Parts(MODEL,GOAL)
        for raw,names in [(REVISED,parts.names),(MODEL,parts.names[:-1])]:
            with self.assertRaises(ValueError):
                list(parts.modules(raw,names,"fixed"))

    def test_reject_different_cold_evidence(self):
        base = dict(reused=[],evidence=dict(axioms={"covered":[]},modules=["a"],claim="x"))
        for key in base["evidence"]:
            altered = deepcopy(base)
            del altered["evidence"][key]
            with self.assertRaises(ValueError):
                span_session.compare(base,altered)
        with self.assertRaises(ValueError):
            span_session.compare(base,dict(base,reused=["a"]))

    def test_revised_proof_matches_cold(self):
        with TemporaryDirectory() as tmp:
            result = span_session.run(MODEL,REVISED,Path(tmp)/"proof",**GOAL)
        self.assertTrue(result["cold_checked"])
        self.assertEqual(result["original_model_kernel_proof"],"open")
        parent,warm,cold = (result[k] for k in ("parent","revised","cold"))
        self.assertEqual(parent["reused"],[])
        self.assertEqual(cold["reused"],[])
        self.assertEqual(warm["evidence"],cold["evidence"])
        self.assertNotEqual(parent["evidence"]["claim"],warm["evidence"]["claim"])
        shared = [n["declarations"][-1] for n in warm["evidence"]["modules"] if n["key"] in warm["reused"]]
        self.assertEqual(shared,["ORProof.SparseSpan.fromStart","span0"])
        self.assertEqual(warm["evidence"]["claim"]["observation"]["columns"][0][1][-1],("AC",2))
