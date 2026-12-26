"""Adversarial checks for derived integer inequalities and open prefixes."""
from itertools import product
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from orproof import packed, packing, rounding
from orproof import half_frame, packing_search, rounding_search
from tests.p7 import frame_profile, stream_prefix
from tests.test_p7_packing import MODEL, POINT


def proof(cuts, weights, model=MODEL):
    return json.dumps(dict(model=packing.digest(model), cuts=cuts, weights=weights, scale=1)).encode()


TRIANGLE = [[0, 1, 2], []]


class Rounding(TestCase):
    def test_nested(self):
        # The second derivation repeats a proved row twice before halving.
        doc = proof([TRIANGLE, [[3, 3], []]], [[4, 1]])
        result = rounding.check(MODEL, POINT, doc)
        self.assertEqual((result["lower"], result["upper"], result["cuts"]), (-1, -1, 2))
        self.assertEqual(result["original_model_kernel_proof"], "open")

    def test_negative_rhs(self):
        # 2x >= 1, then -2x <= -1, then -x <= floor(-1/2).
        raw = (b"NAME sign\nROWS\n N cost\n G row\nCOLUMNS\n m 'MARKER' 'INTORG'\n"
               b" a cost 1 row 2\n m 'MARKER' 'INTEND'\nRHS\n r row 1\n"
               b"BOUNDS\n UP u a 3\nENDATA\n")
        result = rounding.check(raw, b"=obj= 1\na 1\n", proof([[[0], []]], [[1, 1]], raw))
        self.assertEqual((result["lower"], result["upper"]), (1, 1))

    def test_bad_derivations(self):
        for cuts, weights, msg in [
                ([[[0, 1, 3], []]], [[3, 1]], "forward or unknown"),
                ([[[0], [0, 0]]], [[3, 1]], "duplicate upper"),
                ([[[0], [2]]], [[3, 1]], "unused upper"),
                ([TRIANGLE], [[3, -1]], "invalid row multiplier"),
                ([TRIANGLE], [[3, 1], [3, 1]], "invalid row multiplier")]:
            with self.subTest(msg=msg), self.assertRaisesRegex(ValueError, msg):
                rounding.check(MODEL, POINT, proof(cuts, weights))

    def test_identity(self):
        with self.assertRaisesRegex(ValueError, "another model"):
            rounding.encode(proof([TRIANGLE], [[3, 1]]), MODEL+b"\n")
        with self.assertRaisesRegex(ValueError, "integer"):
            rounding.encode(proof([TRIANGLE], [[3, True]]), MODEL)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            rounding.encode(b'{"scale":1,"scale":2}', MODEL)

    def test_half_cuts_exhaustive(self):
        bounds = [(-2, 3), (0, 1), (1, 4)]
        rows = [({0: -3, 1: 1, 2: 1}, -1), ({0: 1, 2: -2}, -1), ({1: 3, 2: 1}, 5)]
        points = [x for x in product(*(range(a,b+1) for a,b in bounds))
                  if all(sum(x[j]*a for j,a in row.items()) <= b for row,b in rows)]
        self.assertGreater(len(points), 1)
        for up in (set(), {0}, {1, 2}, {0, 1, 2}):
            for indices in ([0], [0, 1], [0, 1, 2]):
                row,b = rounding_search.derive(rows, indices, up, bounds)
                for x in points:
                    self.assertLessEqual(sum(x[j]*a for j,a in row.items()), b)

    def test_find_cut(self):
        rows = [({0: 1, 1: 1}, 1), ({1: 1, 2: 1}, 1), ({2: 1, 0: 1}, 1)]
        groups = rounding_search.tight_groups(rows, [(0,1)]*3, [0.5]*3, 17, 3)
        self.assertEqual(list(groups), [([0,1,2], [])])
        data = packing_search.packing_proposal.parse(MODEL)
        cuts, stats = packing_search.separate(*data, [0.5]*3, {}, 10, 10)
        self.assertEqual(list(cuts), [(0,1,2)])
        self.assertEqual(stats["added"], 1)
        self.assertEqual(packing_search.exact_cost(data, [1,0,0], "cost"), -1)
        with self.assertRaisesRegex(ValueError, "violates"):
            packing_search.exact_cost(data, [1,1,0], "cost")

    def test_probes_do_not_replace_joint_check(self):
        body = "theorem lines2 : True := trivial\ntheorem domain1 : True := trivial\ntheorem prices1 : True := trivial"
        wave = [("alignment", ["domain1","prices1","lines2"], body, ["previous"])]
        plan = frame_profile.split_controls([wave], 2)
        self.assertEqual(len(plan), 4)
        self.assertEqual(plan[-1], wave)
        self.assertTrue(all(item[0][-1] == ["previous"] for item in plan))

    def test_first_column(self):
        with TemporaryDirectory() as directory:
            doc = stream_prefix.replay(MODEL, None, Path(directory)/"proof", column=True, split=9)
        self.assertEqual(doc["status"], "kernel_first_column")
        self.assertEqual(doc["observation"]["entries"], [("cost", -1), ("AB", 1), ("AC", 1)])
        self.assertEqual(doc["original_model_kernel_proof"], "open")
        self.assertEqual(doc["modules"][-1]["declarations"][-1], "firstColumnFromBytes")

    def test_changed_column_claim(self):
        observation = stream_prefix.first_column(MODEL)
        observation["entries"][1] = ("AB", 2)
        raw = b"\n".join(MODEL.split(b"\n")[:observation["lines"]])
        waves = stream_prefix.plan(raw, observation, 9)
        with TemporaryDirectory() as directory:
            out = Path(directory)/"bad"
            with self.assertRaisesRegex(ValueError, "proof failed at firstColumnFromBytes"):
                packed.audit(raw,out,1,waves,None)
            self.assertIn("error: tactic 'decide'", (out/"firstColumnFromBytes.log").read_text(encoding="utf8"))

    def test_column_batches(self):
        observation = stream_prefix.columns_before_change(MODEL, 2)
        self.assertEqual((observation["next"], observation["lines"]), ("c",13))
        self.assertEqual(observation["columns"][1], ("b",[("cost",-1),("BC",1),("AB",1)]))
        prefix = b"\n".join(MODEL.split(b"\n")[:observation["lines"]])
        waves = stream_prefix.plan(prefix,observation,9,width=1)
        self.assertEqual([item[1] for item in waves[-2] if item[0]=="columns"],
                         [["observed0"],["observed1"],["observed2"]])
        code = "\n".join(body for wave in waves for _,_,body,_ in wave)
        code += "\nrun_cmd ORProof.audit `columnsFromBytes\n"
        kernel.build(kernel.ROOT)
        built = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
        self.assertEqual(built.returncode,0,built.stdout[-1000:])
        def audit(text):
            return kernel.audited_module(kernel.ROOT,text,["columnsFromBytes"])
        status,_,log = audit(code)
        self.assertEqual(status,"accepted",log[-1000:])
        # Keep bytes, parser edges, and the first column intact.
        before,sep,last = code.partition("theorem observed2")
        self.assertTrue(sep)
        batch,root,rest = last.partition("theorem prefixFromBytes")
        self.assertTrue(root)
        for old,new in [('("BC",(1))','("BC",(2))'), ('("b",','("a",'),
                        ('("AB",(1))','("BC",(1))'), (' 1 "c" [',' 0 "c" [')]:
            with self.subTest(change=old):
                self.assertEqual(batch.count(old),1)
                status,_,log = audit(before+sep+batch.replace(old,new)+root+rest)
                self.assertNotEqual(status,"accepted")
                self.assertIn("error: tactic 'decide'",log)
        for n in [0,3]:
            with self.assertRaises(ValueError):
                stream_prefix.columns_before_change(MODEL,n)

    def test_kernel_rejects_altered_provenance(self):
        cert = proof([TRIANGLE, [[3,3], []]], [[4,1]])
        waves, *_ = half_frame.obligations(MODEL, POINT, cert)
        # Bypass the proposal code and mutate the proof after generation.
        src = waves[0][0][2]+"\n"+packed.OPTIONS
        src += "\n".join(body for wave in waves[1:] for _,_,body,_ in wave)
        src += "\nrun_cmd ORProof.audit `originalInterval\n"
        names = ["originalInterval"]
        kernel.build(kernel.ROOT)
        built = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
        self.assertEqual(built.returncode,0,built.stdout[-1000:])
        ok, _, log = kernel.audited_module(kernel.ROOT, src, names)
        self.assertEqual(ok, "accepted", log[-1000:])
        for before, after in [("[[0], [1], [2]]","[[1], [1], [2]]"),
                              ("ORProof.Half.add cut3 cut3","ORProof.Half.add cut3 fromRows4"),
                              ("Half.scale 1 ","Half.scale 2 ")]:
            self.assertEqual(src.count(before), 1)
            status, _, log = kernel.audited_module(kernel.ROOT, src.replace(before,after), names)
            self.assertNotEqual(status, "accepted")
            self.assertIn("error: tactic 'decide'", log)

    def test_cycle_reordered(self):
        # An odd cycle with five edges needs a five-row cut, with no triangles.
        for order in ([0,1,2,3,4],[4,1,3,0,2]):
            rows = "\n".join(f" L e{j}" for j in reversed(order))
            cols = "\n".join(f" x{j} cost -1 e{j} 1\n x{j} e{(j-1)%5} 1" for j in order)
            rhs = "\n".join(f" r e{j} 1" for j in order)
            bounds = "\n".join(f" UP u x{j} 1" for j in order)
            raw = (f"NAME cycle\nROWS\n N cost\n{rows}\nCOLUMNS\n m 'MARKER' 'INTORG'\n"
                   f"{cols}\n m 'MARKER' 'INTEND'\nRHS\n{rhs}\nBOUNDS\n{bounds}\nENDATA\n").encode()
            point = b"=obj= -2\nx0 1\nx2 1\n"
            doc = proof([[[0,1,2,3,4],[]]], [[5,1]], raw)
            with TemporaryDirectory() as directory:
                report = half_frame.replay(raw,point,doc,Path(directory)/"out",mode="stream")
            self.assertEqual((report["status"],report["lower"],report["upper"]),("kernel_optimal",-2,-2))
