"""Resource admission and partial proof preservation at the box portfolio boundary."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.backends import exchange
from core.math import Diagnostic, identity, load
from core.problem import declare
from core.wire import Bounds, MODULE, REPORT
from frontends import exchange as command
from tests.test_box_exchange import EX, JOBS, PACK, PLAN

LIMITED = load(EX/"portfolio/boxes-limited.json")


class BoundedExchange(TestCase):
    def test_all_sources_admitted_before_layout_and_assumptions_are_metered(self):
        model = load(EX/"search/ties.json")
        decl = dict(x=dict(type=["Vec","n","Nat"], domain=[0,1]))
        spec = dict(model, params=dict(n="Nat"), decisions=decl, objective=0)
        with patch.object(exchange, "Ledger", side_effect=AssertionError):
            for width in (10**20, 10000):
                instance = declare(spec).bind(dict(n=width))
                with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                    exchange.run(instance, LIMITED)
            for value in (True, -1, 0, REPORT.size//4+1):
                with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                    exchange.run(PACK, dict(LIMITED,payload_bytes=value))
        heavy = ["==",["sum","i","n",0],0]
        for first in (False,True):
            model = declare(dict(spec, assumptions=[["or",first,heavy]]))
            with patch.object(exchange, "MAX_WORK", 8):
                if not first:
                    with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                        exchange.bind_input(model,dict(n=100))
                else:
                    self.assertEqual(exchange.bind_input(model,dict(n=100)),model.bind(dict(n=100)))
        with self.assertRaisesRegex(Diagnostic, "E_ASSUMPTION"):
            exchange.bind_input(declare(dict(spec,assumptions=[False])), dict(n=1))

    def test_one_byte_short_preserves_only_prior_verified_facts(self):
        for instance in (PACK, JOBS):
            old = exchange.run(instance, PLAN)
            first, second = [len(REPORT.encode(x["payload"], "/")) for x in old["events"][:2]]
            for cap, accepted in ((first-1,0), (first,1), (first+second-1,1), (first+second,2)):
                plan = dict(LIMITED,payload_bytes=cap)
                out = exchange.run(instance, plan)
                with self.subTest(cap=cap):
                    self.assertEqual(len(out["curve"]),accepted)
                    self.assertEqual(out["point"],old["events"][0]["payload"] if accepted else None)
                    self.assertEqual(out["payload"]["bytes_used"], sum([first,second][:accepted]))
                    if accepted < 2:
                        self.assertEqual(out["attempts"][-1]["status"], "payload_limit")
                        self.assertEqual(out["attempts"][-1]["check_ns"],0)
                        self.assertEqual(out["stop"], "exhausted")
                        self.assertIsNone(out["upper" if instance is PACK else "lower"])
                    saved = json.loads(REPORT.encode(out,"/"))
                    self.assertEqual(exchange.run(instance,plan,saved=saved,expect=identity(exchange.LIMITED,saved)),out)

    def test_node_budget_is_independent_of_remaining_bytes(self):
        with patch.object(exchange, "REPORT", Bounds(REPORT.size, REPORT.depth, 28)):
            out = exchange.run(PACK, dict(LIMITED,payload_bytes=4096), clock=iter(range(10)).__next__)
            self.assertEqual(out["payload"]["nodes_left"],0)
            self.assertGreater(out["payload"]["bytes_left"],3000)
            self.assertEqual(out["attempts"][-1]["status"],"payload_limit")
            self.assertEqual(out["attempts"][-1]["admission_ns"],1)
            self.assertEqual(out["elapsed_ns"],6)

    def test_rehashed_limit_and_unchecked_bound_cannot_replace_a_proof(self):
        with patch.object(exchange, "region", side_effect=AssertionError):
            result = exchange.run(PACK,LIMITED)
        for edit in (lambda r:r["payload"].update(bytes_used=1),
                     lambda r:r.update(upper=r["lower"],stop="optimal"),
                     lambda r:r["attempts"].pop()):
            saved = deepcopy(result)
            edit(saved)
            with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
                exchange.run(PACK,LIMITED,saved=saved,expect=identity(exchange.LIMITED,saved))
        with self.assertRaisesRegex(Diagnostic, "E_SCOPE"):
            exchange.run(PACK,dict(LIMITED,payload_bytes=4096),saved=result,expect=identity(exchange.LIMITED,result))

    def test_wire_limits_redaction_and_exclusive_write(self):
        with TemporaryDirectory() as tmp:
            marker = "private_case_782560"
            source = Path(tmp)/(marker+".json")
            target = Path(tmp)/"report.json"
            problem, plan, data = EX/"knapsack.json", EX/"portfolio/boxes-limited.json", EX/"items.json"
            def invoke(*args, code=1):
                out = StringIO()
                with redirect_stdout(out):
                    self.assertEqual(command.main(list(map(str,args))),code)
                self.assertNotIn(marker,out.getvalue())
                return json.loads(out.getvalue())
            source.write_bytes(b" "*(MODULE.size+1))
            with patch.object(command,"run",side_effect=AssertionError):
                for p,b,d in ((source,plan,data),(problem,source,data),(problem,plan,source)):
                    r = invoke(p,b,"--data",d,"--save",target)
                    self.assertEqual(r["diagnostic"]["code"],"E_BUDGET")
                source.write_text("["*REPORT.depth+"0"+"]"*REPORT.depth)
                r = invoke(problem,plan,"--data",data,"--replay",source,"--expect",marker)
                self.assertEqual(r["diagnostic"]["code"],"E_BUDGET")
            args = (problem,plan,"--data",data,"--save",target)
            with patch.object(command,"REPORT",Bounds(32,32,32)):
                self.assertEqual(invoke(*args)["diagnostic"]["code"],"E_BUDGET")
            self.assertFalse(target.exists())
            r = invoke(*args,code=0)
            original = target.read_bytes()
            self.assertEqual(invoke(*args)["diagnostic"]["code"],"E_INPUT")
            self.assertEqual(target.read_bytes(),original)
            self.assertTrue(invoke(problem,plan,"--data",data,"--replay",target,
                                   "--expect",r["digest"],code=0)["replayed"])
