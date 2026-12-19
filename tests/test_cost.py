"""Cost, execution identity and exact algorithm comparisons."""
from copy import deepcopy
from random import Random
import unittest

from core.analysis import declare_analysis
from core.math import Diagnostic, load
from core.program import lower, profile, replay, run
from core.program.cost import input_size
from frontends.program_text import parse
from tests.test_box_search import EX, MODEL, PACK, brute, execute, program, task
from tests.test_program import jobs, simple, task as scheduling_task


DP = (EX / "program/knapsack_dp.orp").read_text(encoding="utf8")
TABLE = lower(MODEL, parse(DP)[0])


class CostTests(unittest.TestCase):
    def test_separate_charges_and_replay(self):
        host = task(PACK)
        measurement = profile(TABLE, host, PACK)
        record = measurement["execution"]
        self.assertEqual(record["status"], "execution_checked")
        self.assertEqual(record["exit"]["objective"], 15)
        meter, totals = record["cost"], record["counts"]
        self.assertEqual(meter["input"]["bits"], 71)
        self.assertEqual(meter["input"]["by_parameter"]["capacity"], 7)
        self.assertEqual(meter["phases"]["compute"]["vector_updates"], 55)
        self.assertEqual(meter["phases"]["postprocess"]["vector_updates"], 3)
        self.assertEqual(meter["peak_local_vector_cells"], 71)
        self.assertEqual(totals["solver_calls"], 0)
        self.assertEqual(totals["region_work"], 0)
        self.assertEqual(meter["complexity"], "open")
        for unit, amount in totals.items():
            self.assertEqual(sum(row[unit] for row in meter["phases"].values()), amount)
        self.assertEqual(meter["calls"], {"TablePack": 1})
        self.assertEqual([item["iterations"] for item in meter["loop_iterations"]], [5, 55, 5])
        self.assertNotIn("wall_ns", record)
        self.assertTrue(all(v >= 0 for v in measurement["wall_ns"].values()))
        self.assertEqual(replay(TABLE, host, PACK, record), record)
        bad = deepcopy(record)
        bad["cost"]["phases"]["compute"]["vector_updates"] = 0
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            replay(TABLE, host, PACK, bad)
        search = run(program(PACK), host, PACK, limit=1)
        self.assertEqual(search["task"], record["task"])
        self.assertGreater(search["counts"]["region_work"], 0)

    def test_binary_and_unary_are_different_from_capacity(self):
        for c in [0, 1, 3, 15, 255, 1023]:
            i = MODEL.bind(dict(n=1, capacity=c, w=[2], v=[3]))
            binary, unary = (input_size(i, code) for code in ("binary", "unary"))
            self.assertEqual(binary["by_parameter"]["capacity"], 2 * (c+1).bit_length() - 1)
            self.assertEqual(unary["by_parameter"]["capacity"], c+1)
            r = run(TABLE, task(i), i)
            self.assertEqual(r["status"], "execution_checked")
            self.assertEqual(r["cost"]["phases"]["compute"]["vector_updates"], c+1)
            self.assertEqual(r["exit"]["objective"], 3 if c >= 2 else 0)
        config = load(EX / "program/pack_analysis.json")
        config["computation"]["encoding"] = "unary"
        host = declare_analysis(task(PACK).contract, config)
        u = run(TABLE, host, PACK)
        self.assertEqual(u["cost"]["input"]["by_parameter"]["capacity"], 11)
        self.assertEqual(u["cost"]["phases"]["compute"]["vector_updates"], 55)

    def test_phase_relabel_cannot_avoid_budget(self):
        config = load(EX / "program/pack_analysis.json")
        config["computation"]["cost_units"].append("vector_updates")
        config["computation"]["limits"]["vector_updates"] = 54
        host = declare_analysis(task(PACK).contract, config)
        for phase in ("compute", "train", "preprocess", "query"):
            altered = program(PACK, DP.replace("phase compute", "phase " + phase))
            bad = run(altered, host, PACK)
            self.assertEqual(bad["diagnostic"]["code"], "E_RESOURCE")
            self.assertEqual(bad["counts"]["vector_updates"], 55)
            self.assertNotIn("output", bad)
        with self.assertRaisesRegex(Diagnostic, "E_PHASE"):
            program(PACK, DP.replace("phase compute", "phase free"))
        with self.assertRaisesRegex(Diagnostic, "E_UNBOUND"):
            program(PACK, DP.replace("(n + 1) * (capacity + 1)", "stride"))

    def test_no_same_item_reuse_and_recovery(self):
        i = MODEL.bind(dict(n=1, capacity=4, w=[2], v=[3]))
        good = run(TABLE, task(i), i)
        self.assertEqual(good["exit"]["objective"], 3)
        # Deliberately read the current row while scanning columns in ascending order.
        broken = program(i, DP.replace("previous - w[i]", "previous + stride - w[i]"))
        refuted = run(broken, task(i), i)
        self.assertEqual(refuted["diagnostic"]["code"], "E_ASSERT")
        self.assertTrue(any(row.get("assignments", [[None]])[0][2] == 6
                            for row in refuted["trace"] if "assignments" in row))
        self.assertNotIn("output", refuted)
        rng = Random(41)
        for n in range(7):
            for _ in range(5):
                data = MODEL.bind(dict(n=n, capacity=rng.randrange(7), w=[rng.randrange(4) for _ in range(n)],
                                       v=[rng.randrange(-3, 7) for _ in range(n)]))
                dp = run(TABLE, task(data), data)
                self.assertEqual(dp["exit"]["objective"], brute(data))
                self.assertEqual(dp["exit"]["objective"], execute(data)["exit"]["objective"])
                self.assertEqual(dp["cost"]["phases"]["compute"]["vector_updates"],
                                 n * (dict(data.parameters)["capacity"] + 1))

    def test_vector_value_semantics(self):
        i = jobs(1, 1)
        p = simple("let saved = plan\nstate copy = plan\nupdate plan[0] = 1\n"
                   "assert saved[0] == 0 and copy[0] == 0\nupdate copy = plan, plan[0] = 0\n"
                   "assert copy[0] == 1 and plan[0] == 0\nupdate copy[0] = 0, plan = copy\n"
                   "assert plan[0] == 1 and copy[0] == 0")
        r = run(p, scheduling_task(), i)
        self.assertEqual(r["status"], "execution_checked")
        self.assertEqual(r["output"]["point"]["m"], [1, 0])
        copies = simple("state copy = p\nupdate copy[0] = 0\nassert p[0] == 1\nupdate plan[1] = 1")
        self.assertEqual(run(copies, scheduling_task(), i)["status"], "execution_checked")
        self.assertEqual(dict(i.parameters)["p"], (1, 1))

    def test_replay_unmetered_schema_keeps_old_scope(self):
        i, t, p = jobs(0), scheduling_task(), simple("assert true")
        old = run(p, t, i)
        old.pop("implementation")
        old.pop("cost")
        old["schema"] = "orproof.execution.v1"
        old["evidence"]["cost"] = "instrumented_blocks.v1"
        old["counts"] = {k: old["counts"][k] for k in ("reads", "steps", "writes", "comparisons")}
        self.assertEqual(replay(p, t, i, old), old)
        old["counts"]["steps"] += 1
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            replay(p, t, i, old)
