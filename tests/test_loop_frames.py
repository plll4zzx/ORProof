"""Nested and sequential loop implications, frame changes, and replay."""
from copy import deepcopy
from unittest import TestCase

from core.dependencies import compare_graphs, compare_local, program_graph
from formal import kernel
from formal.local_proofs import LocalSession, environment
from frontends.task import compile_task, execute
from tests.test_local_proofs import ROOT, edit, example


def counter(name, limit, body):
    return ["while", ["<",name,limit], [["<=",name,limit]], ["-",limit,name], body]


def increment(name):
    return ["update", [[name, ["+",name,1]]]]


def helper(body):
    manifest = example("pack")
    manifest["editable"][0].update(
        operations=["call","state","let","while","choose","if","update","assert","return"], limit=32)
    seed = compile_task(ROOT, manifest)
    definitions = deepcopy(seed.revision.parts["value_function"])
    definitions[0]["body"] = [*body, ["return",0]]
    return edit(seed, value_function=definitions)


def nested():
    inner = counter("col","row",[increment("col")])
    outer = counter("row","n",[["state","col",0],inner,
                              ["assert",["==","col","row"]],increment("row")])
    return [["state","row",0],outer,["assert",["==","row","n"]],
            ["state","last",0],counter("last","row",[increment("last")]),
            ["assert",["==","last","n"]]]


class LoopFrames(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.env = environment(kernel.build(kernel.ROOT))

    def test_sequential_and_nested_cutpoints_and_independent_ranks(self):
        seed = helper(nested())
        proof = LocalSession().check(seed,self.env)
        self.assertEqual(proof["status"],"local_only")
        self.assertEqual(proof["family"],"open")
        for kind in ("init","rank_nonnegative","rank_decrease","preserve"):
            self.assertEqual(len([x for x in proof["goals"] if x["kind"]==kind and
                                  x["procedure"]=="Best"]),3)
        for inner in (False,True):
            body = nested()
            row = body[1][4]
            if inner:
                row[1][4][0] = ["update",[["col","col"]]]
            else:
                row[-1] = ["update",[["row","row"]]]
            report = LocalSession().check(helper(body),self.env)
            bad = [(g["path"],g["kind"]) for g in report["goals"] if g["status"]=="open"]
            self.assertEqual(bad,[("/procedures/0/body/1"+("/4/1" if inner else ""),"rank_decrease")])

    def test_nested_may_write_invalidates_exit_and_cold_matches(self):
        # The flag is initially zero. Only one arm of the inner loop can change it.
        base = nested()
        base.insert(0,["state","flag",0])
        inner = base[2][4][1][4]
        inner.insert(0,["if",["==","col",0],[],[["update",[["col","col"]]]]])
        base.append(["assert",["==","flag",0]])
        before = helper(base)
        changed = deepcopy(base)
        changed[2][4][1][4][0][3][0] = ["update",[["flag",1]]]
        after = helper(changed)
        graph = compare_graphs(program_graph(before),program_graph(after))
        outer = "/procedures/0/body/2#frame"
        nested_key = "/procedures/0/body/2/4/1#frame"
        self.assertTrue({outer,nested_key} <= set(graph["sites"]["changed"]))
        work = []
        session = LocalSession(work=work)
        old = session.check(before,self.env)
        new = session.check(after,self.env)
        self.assertEqual(old["status"],"local_only")
        self.assertEqual(new["status"],"open")
        self.assertEqual(new,LocalSession(cold=True).check(after,self.env))
        bad, = [n for n in new["goals"] if n["status"]=="open"]
        self.assertEqual(bad["kind"],"assertion")
        self.assertIn(outer,bad["uses"])
        delta = compare_local(old,new)
        self.assertIn(outer,next(c["causes"] for c in delta["changed"] if c["site"]==bad["site"]))
        self.assertIn(bad["site"],work[-1]["rechecked"])
        self.assertTrue(work[-1]["reused"])

    def test_choice_and_vector_write_cannot_retain_initial_values(self):
        for writer,read in ((["choose","flag",2,True,0,None],"flag"),
                            (["update",[[["at","bits",0],1]]],["at","bits",0])):
            body = [["state","flag",0],["state","bits",["fill",1,0]],["state","k",0],
                    counter("k","n",[writer,increment("k")]),["assert",["==",read,0]]]
            with self.subTest(writer=writer):
                row = LocalSession().check(helper(body),self.env)
                self.assertEqual(row["status"],"open")
                self.assertIn("assertion",[g["kind"] for g in row["goals"] if g["status"]=="open"])

    def test_sums_guard_bound_access_even_when_equality_is_reflexive(self):
        for size,index,expected in ((0,"n","local_only"),("n","h","local_only"),("n","n","open")):
            term = ["sum","h",size,["at","w",index]]
            row = LocalSession().check(helper([["assert",["==",term,term]]]),self.env)
            self.assertEqual(row["status"],expected, (size,index))
            if expected == "open":
                self.assertEqual([g["kind"] for g in row["goals"] if g["status"]=="open"],
                                 ["assertion_domain"])

    def test_row_major_address_requires_a_valid_row_and_column(self):
        width = ["+","n",1]
        area = ["*",width,width]
        for offset, expected in (("n","local_only"),(width,"open")):
            index = ["+",["*","n",width],offset]
            body = [["state","data",["fill",area,0]],["let","cell",["at","data",index]]]
            row = LocalSession().check(helper(body),self.env)
            target, = [g for g in row["goals"] if g["procedure"]=="Best" and g["kind"]=="definedness"]
            self.assertTrue(target["strides"])
            self.assertEqual(row["status"],expected)

    def test_table_task_proves_local_bounds_but_keeps_missing_recurrence_open(self):
        manifest = example("pack-table")
        row = execute(ROOT,manifest,[],prove=True)
        self.assertEqual(row["proof"]["status"],"proved")
        self.assertEqual(row["proof"]["objective"],{"rat":[15,1]})
        local = row["proof"]["local"]
        self.assertEqual(local["status"],"open")
        self.assertEqual(local["coverage"],"open")
        self.assertEqual((local["proved"],local["pending"]), (24,2))
        frames = [s for s in row["compiled"]["dependencies"]["sites"].values() if s["facet"]=="frame"]
        self.assertEqual(len(frames),3)
        self.assertEqual([(n["path"],n["kind"]) for n in local["goals"] if n["status"]=="open"],
                         [("/body/10","preserve"),("/body/13","assertion")])
        self.assertTrue(any(n["strides"] and n["status"]=="proved" for n in local["goals"]))
        self.assertEqual(row,execute(ROOT,manifest,[],prove=True,cold=True,saved=row))
