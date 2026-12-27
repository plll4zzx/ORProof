"""Byte-range composition, active-column cuts and kernel rejection paths."""
import json
import re
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from formal import kernel
from orproof import packing
from tests.p7 import span_phases, span_prefix, stream_prefix
from tests.test_p7_packing import MODEL


class SpanPrefix(TestCase):
    def test_ranges(self):
        raw = (b"\n L a\r\n*comment\n"*31)+b" "
        for split in (None,1,31,32,33,79):
            chunks,offsets,windows = span_prefix.ranges(raw,split)
            self.assertEqual([raw[a:b] for a,b in offsets],chunks)
            self.assertEqual([j for w in windows for j in w],list(range(len(chunks))))
            self.assertEqual(b"\n".join(raw[offsets[w[0]][0]:offsets[w[-1]][1]]
                                       for w in windows),raw)
            for (_,end),(start,_) in zip(offsets,offsets[1:]):
                self.assertEqual(raw[end:start],b"\n")
        for bad in (0,95):
            with self.assertRaises(ValueError):
                span_prefix.ranges(raw,bad)

    def test_prefix_scope(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp)/"proof"
            for opts in ({},{"columns":2,"lines":4},{"lines":0},{"lines":999},
                         {"lines":3,"width":0},{"lines":4,"split":4}):
                with self.assertRaises(ValueError):
                    span_prefix.replay(MODEL,out,**opts)
                self.assertFalse(out.exists())

    def test_column_cuts(self):
        # Before COLUMNS, inside a column, and just after a change of name.
        obs = stream_prefix.columns_before_change(MODEL,2)
        prefix = b"\n".join(MODEL.split(b"\n")[:obs["lines"]])
        for split,expected in [(6,(0,None)),(8,(0,None)),(9,(0,"a")),(11,(1,"b"))]:
            waves,index = span_prefix.plan(prefix,obs,split,1)
            self.assertEqual([(i["closed"],i["active"]) for i in index],[expected,(2,"c")])
            self.assertEqual(waves[-1][0][1][-1],"columnsFromBytes")
            self.assertEqual(waves[2][0][3],["openEnd","span0"])
            self.assertEqual(waves[2][1][3],["openEnd","span1"])
            self.assertEqual(waves[-1][0][3][:2],["boundary0","boundary1"])

    def test_kernel_column_replay(self):
        with TemporaryDirectory() as tmp:
            doc = span_prefix.replay(MODEL,Path(tmp)/"proof",columns=2,split=9,width=1,fuse=True)
        self.assertTrue(doc["fused"])
        self.assertEqual(doc["status"],"kernel_columns")
        self.assertEqual(doc["original_model_kernel_proof"],"open")
        self.assertEqual(doc["source"],packing.digest(MODEL))
        self.assertEqual(doc["prefix"],packing.digest(MODEL[:138]))
        self.assertEqual(doc["observation"],stream_prefix.columns_before_change(MODEL,2))
        self.assertEqual([(x["start"],x["stop"]) for x in doc["ranges"]],[(0,90),(91,138)])
        for x in doc["ranges"]:
            self.assertEqual(x["sha256"],packing.digest(MODEL[x["start"]:x["stop"]]))
        for m in doc["modules"]:
            for ax in m["axioms"].values():
                self.assertLessEqual(set(ax),{"Quot.sound","propext"})
        self.assertEqual(doc["modules"][-1]["declarations"],
                         ["covered","exactSize","prefixFromBytes","columnsFromBytes"])

    def test_same_obligations_after_fusion(self):
        raw = b"NAME p\nROWS\n N cost\n"+b"".join(
            f" L r{i}\n".encode() for i in range(540))
        a,ix = span_prefix.plan(raw,split=259)
        b,iy = span_prefix.plan(raw,split=259,fuse=True)
        self.assertEqual(ix,iy)
        def declarations(waves):
            return sorted(n for wave in waves for _,ns,_,_ in wave for n in ns)
        self.assertEqual(declarations(a),declarations(b))
        self.assertEqual(a[-1],b[-1])
        self.assertEqual([len(w) for w in b],[1,1,len(iy),1])
        self.assertTrue(all(stage=="window" and deps==["openEnd"]
                            for stage,_,_,deps in b[2]))

    def test_window_probe_has_no_global_conclusion(self):
        prefix,waves,index = span_prefix.window_probe(MODEL,2,[1],split=9)
        self.assertEqual(prefix,MODEL[:138])
        self.assertEqual([i["state"] for i in index],[1])
        self.assertEqual([node[0] for wave in waves for node in wave],["library","states","window"])
        self.assertEqual(waves[-1][0][1][-1],"boundary1")
        for selected in ([],[-1],[0,0],[1,0],[2]):
            with self.assertRaises(ValueError):
                span_prefix.window_probe(MODEL,2,selected,split=9)

    def test_character_binding_preserves_scope(self):
        prefix,_,obs = span_prefix.prepare(MODEL,None,2)
        old,ix = span_prefix.plan(prefix,obs,9,fuse=True)
        new,iy = span_prefix.plan(prefix,obs,9,fuse=True,chars=True)
        self.assertEqual(ix,iy)
        self.assertEqual(old[-1],new[-1])
        self.assertIn("bindChars",new[2][1][2])
        self.assertNotIn("bindChars",new[2][0][2])
        for length in (2048,2049,3455):
            chunk = b" "+b"x"*(length-1)
            generated = span_prefix.piece(0,chunk,0,length,chars=True)
            self.assertEqual("bindChars" in generated,length<=2048)
            self.assertIn(f"byteSize 0 {length} boundBytes0",generated)
            self.assertIn("boundBytes0 : input0 = chunk0",generated)
        _,probes,_ = span_phases.probes(MODEL,2,[0])
        self.assertEqual([w[0][0] for w in probes],["library","states","bytes","transition","boundary"])
        self.assertNotIn("columnsFromBytes",probes[-1][0][1])

    def test_character_binding_rejects_altered_input(self):
        kernel.build(kernel.ROOT)
        self.assertEqual(kernel.lake(kernel.ROOT,"build","ORProof.Mps").returncode,0)
        prefix,_,obs = span_prefix.prepare(MODEL,None,2)
        waves,_ = span_prefix.plan(prefix,obs,9,fuse=True,chars=True)
        src = "\n".join(t for wave in waves for _,_,t,_ in wave)
        src += "\nrun_cmd ORProof.audit `columnsFromBytes\n"
        sample = prefix[91:].decode("ascii")
        for altered in (" "+sample,sample.replace("AC 1","AC 2")):
            self.assertNotEqual(sample,altered)
            src += f"example : {json.dumps(altered)}.toList = ORProof.SparseRecords.characters rowData1 := by spanRefl\n"
        src += f"example : 91 + {json.dumps(sample)}.toList.length = 139 := by spanRefl\n"
        src += "example : 91 + input1.length = 139 := ORProof.SparseRecords.byteSize 91 139 boundBytes1 (by spanRefl)\n"
        status,_,log = kernel.audited_module(kernel.ROOT,src,["columnsFromBytes"])
        self.assertNotEqual(status,"accepted")
        self.assertIn("ORPROOF_AXIOMS columnsFromBytes",log)
        errors = re.findall(r"Replay\.lean:(\d+):\d+: error: ([^\n]*)",log)
        self.assertEqual(len(errors),4,log[-1000:])
        self.assertTrue(all("type mismatch" in message for _,message in errors))

    def test_split_only_at_original_lf(self):
        for data in (b"a"*2048, b"a"*3455, b"a"*2049+b"\n"+b"b"*10):
            self.assertIsNone(span_prefix.char_pair(data))
        for raw in (b"\n".join([b"  "+b"b"*105]*32), b"a"*2048+b"\n"+b"b"*2048,
                    b" "*2048+b"\n\n"):
            a,b = span_prefix.char_pair(raw)
            self.assertLessEqual(max(len(a),len(b)),2048)
            self.assertEqual(a+b"\n"+b,raw)

    def test_window_bundles_preserve_declarations_bodies_and_root(self):
        raw = b"\n".join([b" row value"]*1030)
        before,ix = span_prefix.plan(raw,fuse=True,chars=True)
        after,iy = span_prefix.plan(raw,fuse=True,chars=True,bundle=4)
        self.assertEqual(ix,iy)
        self.assertEqual(len(ix),5)
        self.assertEqual(len(after[2]),2)
        self.assertEqual(before[-1][0][:3],after[-1][0][:3])
        self.assertEqual(after[-1][0][3],["step3","step4"])
        def obligations(wave):
            return [name for _,ns,_,_ in wave for name in ns],"\n".join(src for _,_,src,_ in wave)
        self.assertEqual(obligations(before[2]),obligations(after[2]))
        for size in (0,-1,True):
            with self.assertRaisesRegex(ValueError,"bundling"):
                span_prefix.plan(raw,fuse=True,bundle=size)
        with self.assertRaisesRegex(ValueError,"bundling"):
            span_prefix.plan(raw,bundle=2)
        with self.assertRaisesRegex(ValueError,"independently fused"):
            span_prefix.bundle_windows([("window",["step0"],"code",["different"])],2)

    def test_kernel_checks_both_fragments_lf_and_shared_columns(self):
        kernel.build(kernel.ROOT)
        self.assertEqual(kernel.lake(kernel.ROOT,"build","ORProof.Mps").returncode,0)
        prefix,_,obs = span_prefix.prepare(MODEL,None,2)
        waves,_ = span_prefix.plan(prefix,obs,9,1,fuse=True,chars=True,bundle=2)
        self.assertIn("expectedColumns1",waves[-1][0][2])
        self.assertNotIn('("BC",(1))',waves[-1][0][2])
        src = "\n".join(t for wave in waves for _,_,t,_ in wave)
        block = b"\n".join([b"  column     row 1".ljust(107)]*32)
        code = span_prefix.piece(88,block,0,len(block),chars=True)
        self.assertIn("bindPair",code)
        src += "\n"+code+"\nrun_cmd ORProof.audit `span88\nrun_cmd ORProof.audit `columnsFromBytes\n"
        left,right = (json.dumps(b.decode()) for b in span_prefix.char_pair(block))
        bad = [
            f'example : {left.replace("row 1","row 2",1)}.toList = ORProof.SparseRecords.characters leftRows88 := by spanRefl',
            f'example : {right.replace("row 1","row 2",1)}.toList = ORProof.SparseRecords.characters rightRows88 := by spanRefl',
            f'example : input88[{len(json.loads(left))}]? = some 32 := by spanRefl',
            'example : columnBatch (stateAt states 1) 1 "c" [("b",[("cost",(-1)),("BC",(2)),("AB",(1))])] = true := by spanRefl']
        first = src.count("\n")+1
        status,_,log = kernel.audited_module(kernel.ROOT,src+"\n".join(bad)+"\n",["span88","columnsFromBytes"])
        self.assertNotEqual(status,"accepted")
        for name in ("span88","columnsFromBytes"):
            self.assertIn("ORPROOF_AXIOMS "+name,log)
        errors = re.findall(r"Replay\.lean:(\d+):\d+: error: ([^\n]*)",log)
        self.assertEqual([int(n) for n,_ in errors],list(range(first,first+len(bad))),log[-1100:])
        self.assertTrue(all("type mismatch" in msg for _,msg in errors),errors)

    def test_kernel_rejects_bad_joins(self):
        kernel.build(kernel.ROOT)
        built = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
        self.assertEqual(built.returncode,0,built.stdout[-1000:])
        obs = stream_prefix.columns_before_change(MODEL,2)
        waves,_ = span_prefix.plan(MODEL[:138],obs,9,1)
        src = "\n".join(t for wave in waves for _,_,t,_ in wave)
        # A blank line, padding, quotes, a backslash and an indented star.
        sample = b'\n  \n *  x"  \\    \n'
        src += "\n"+span_prefix.piece(99,sample,10,10+len(sample))
        src += "\nrun_cmd ORProof.audit `columnsFromBytes\n"
        # Each bad proposal must produce its own error after the positive audit.
        head = "example : Run 0 138 rawInput recordsIn initial (stateAt states 1) := "
        bad = [head+"step0",
               head+"(ORProof.SparseSpan.merge step0 step0)",
               head+"(ORProof.SparseSpan.merge step1 step0)",
               "example : Span 91 137 input1 token1 := leaf (by spanRefl) boundBytes1 scan1",
               "example : feed (stateAt states 0) token1 = .ok (stateAt states 0) := by spanRefl",
               'example : columnBoundary (stateAt states 0) "cost" "b" 0 = true := by spanRefl',
               'example : columnBoundary (stateAt states 1) "cost" "c" 1 = true := by spanRefl']
        for before,after in [(" a AC 1","  a AC 1"),(" a AC 1"," a BC 1"),(" a AC 1"," a AC 2")]:
            altered = MODEL[91:138].replace(before.encode(),after.encode())
            self.assertNotEqual(altered,MODEL[91:138])
            bad.append(f'example : input1 = ({json.dumps(altered.decode())} : String).toList.map Char.toNat := by spanRefl')
        start = src.count("\n")+1
        status,_,log = kernel.audited_module(kernel.ROOT,src+"\n".join(bad)+"\n",["columnsFromBytes"])
        self.assertNotEqual(status,"accepted")
        self.assertIn("ORPROOF_AXIOMS columnsFromBytes",log)
        errors = re.findall(r"Replay\.lean:(\d+):\d+: error: ([^\n]*)",log)
        self.assertEqual([int(n) for n,_ in errors],list(range(start,start+len(bad))),log[-1500:])
        for _,message in errors:
            self.assertIn("type mismatch",message)
