"""Exercise family invalidation independently of report identities and default runs."""
import json
from pathlib import Path
import tempfile
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, identity
from core.program import run
from formal import family_parts, kernel
from frontends import family_cost, family_revisions as cli
from tests.test_family_cost import BASE, CONTRACT, SPEC, compile_family
from tests.test_prefix_comparison import DIR, FIT, SIZES, compile_fold


TASK, PLAN = [(DIR/name).read_text(encoding="utf8") for name in ("sizes.json", "sizes-revisions.json")]


class RevisionTests(TestCase):
    def test_order_source_and_edit_budget(self):
        original = json.loads(PLAN)["edits"]
        self.assertEqual(len(cli.sources(TASK, PLAN)), 4)
        for edits, error in [(original[::-1], "E_VERSION"), (original[1:], "E_VERSION"),
                             ([original[0]]*9, "E_BUDGET"), ([], "E_BUDGET"),
                             ([dict(original[0], program=original[1]["program"] | {"sha256":"0"*64})], "E_VERSION"),
                             ([dict(original[0], proof=True)], "E_UNKNOWN")]:
            with self.subTest(error=error), self.assertRaisesRegex(Diagnostic, error):
                cli.sources(TASK, json.dumps(dict(schema="orproof.family-edits.v1", edits=edits)))

    def test_dependency_closure_and_dropped_goals(self):
        # Same generated downstream bytes, different imported family.
        graphs = []
        for source in cli.sources(TASK, PLAN):
            gen,_,_,_ = compile_fold(source, SIZES)
            parts = family_parts.Partition()
            text, names, _ = gen.generate(parts=parts)
            graph = [n for n,_ in parts.modules(text,names,"scope")]
            graphs.append(graph)
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                list(parts.modules(text+"\n",names,"scope"))
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                list(parts.modules(text,names[:-1],"scope"))
            self.assertNotEqual(graph[0]["key"],next(parts.modules(text,names,"another"))[0]["key"])
        (base, score, guard, other) = graphs
        changes = cli.changes(base,score,[base[0]["key"]])
        self.assertIn("host_directGuarantee",changes["reused"])
        self.assertIn("host_stackGuarantee",changes["rechecked"])
        for a,b in [(score,guard),(guard,other)]:
            self.assertFalse(cli.changes(a,b,[])["reused"])
        stage, body, *rest = parts.blocks[0]
        parts.blocks[0] = (stage,"-- revised proof\n"+body,*rest)
        revised = [n for n,_ in parts.modules(text.replace(body,"-- revised proof\n"+body,1),names,"scope")]
        self.assertEqual(other[1]["source"],revised[1]["source"])
        self.assertNotEqual(other[1]["key"],revised[1]["key"])
        self.assertFalse(cli.changes(other,revised,[])["reused"])
        self.assertIn("host_stackFamily",cli.changes(base,score[:1],[base[0]["key"]])["removed"])
        with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
            cli.changes(base,score,[base[1]["key"]])

    def test_independent_semantics_and_rehashed_saved_work(self):
        warm = dict(binding=cli.scope_proof.binding(TASK,PLAN,"pin"), revisions=[dict(steps=1)])
        with patch.object(cli.scope_proof,"check_baseline"), patch.object(cli,"collect",return_value=(warm,[])), \
                patch.object(cli,"independent",return_value=warm) as cold:
            row, digest = cli.review(TASK,PLAN,"pin")
            altered = dict(row,changes=[dict(reused=["fake"])])
            for expected in (digest,identity(cli.SCHEMA,altered)):
                with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                    cli.review(TASK,PLAN,"pin",saved=altered,expected=expected)
            cold.return_value = dict(warm,revisions=[dict(steps=True)])
            with self.assertRaisesRegex(Diagnostic,"E_EVIDENCE"):
                cli.review(TASK,PLAN,"pin")

    def test_scalar_price_reuses_only_universal_module(self):
        with tempfile.TemporaryDirectory(dir=kernel.ROOT/".lake") as folder:
            session = family_parts.Session(Path(folder),{})
            def prove(source):
                _,p,t,cases = compile_family(source)
                return family_cost.prove(p,t,cases,SPEC["data"],CONTRACT,session=session)
            first = prove(BASE)
            parent = session.graph
            score = BASE.replace("prefer delta","prefer 3 - delta")
            second = prove(score)
            changes = cli.changes(parent,session.graph,session.reused)
            self.assertIn("host_familyBound",changes["reused"])
            self.assertIn("host_matches1",changes["rechecked"])
            self.assertNotEqual(first["cases"][1]["selected"],second["cases"][1]["selected"])
            artifact = Path(folder)/("Part"+parent[0]["key"]+".olean")
            artifact.write_bytes(b"changed")
            with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                prove(BASE)
            self.assertFalse(session._cache)

    def test_unseen_deleted_optimum_cannot_pass_on_sample_agreement(self):
        # On length one force a zero. The three supplied lengths do not expose this.
        broken = FIT.replace("take == 1 and", "take == 1 and (n < 1 or 1 < n) and").replace(
            "w[i] == 0 or", "n == 1 or w[i] == 0 or")
        _,p,t,cases = compile_fold(broken,SIZES)
        _,old,_,_ = compile_fold(FIT,SIZES)
        for case in cases:
            self.assertEqual(run(p,t,case)["output"],run(old,t,case)["output"])
        unseen = t.contract.problem.bind(dict(n=1,capacity=3,w=[1]))
        self.assertEqual(run(p,t,unseen)["status"],"counterexample")
        with tempfile.TemporaryDirectory(dir=kernel.ROOT/".lake") as folder:
            session = family_parts.Session(Path(folder),{})
            with self.assertRaisesRegex(Diagnostic, "E_PROOF") as rejected:
                family_cost.prove(p,t,cases,SIZES["data"],json.dumps(SIZES["contract"]),session=session)
            self.assertIn("/family",str(rejected.exception))
            self.assertFalse(session._cache)
