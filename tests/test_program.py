"""Differential tests for lowering, execution and scope-preserving replay."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import unittest

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, load
from core.problem import declare
from core.program import explore, lower, replay, run
from frontends.analysis import inputs
from frontends.program import inspect
from frontends.program_text import parse

EX = Path(__file__).resolve().parents[1] / "examples"
A, SRC = EX / "analysis", EX / "program"
P = declare(load(EX / "two_machines.json"))
GREEDY = (SRC / "greedy.orp").read_text(encoding="utf8")
MOVE = (SRC / "move_first.orp").read_text(encoding="utf8")


def jobs(*p):
    return P.bind(dict(n=len(p), p=p))


def task(actions="all", online=False, **limits):
    contract = declare_contract(P, dict(load(A / "b01.json"), actions=actions))
    model = load(A / ("online.json" if online else "offline.json"))
    model["computation"]["limits"].update(limits)
    return declare_analysis(contract, model)


def compile_text(source, problem=P):
    return lower(problem, parse(source)[0])


def simple(body):
    text = "program v1\nalgorithm Try() implements host\n  state plan = fill(n, 0)\n"
    return compile_text(text + "".join(f"  {line}\n" for line in body.splitlines()) + "  return m = plan\n")


class Lowering(unittest.TestCase):
    def test_two_dialects_alpha_and_goal_identity(self):
        raw = load(SRC / "greedy.json")
        spec, spans = parse(GREEDY)
        self.assertEqual(raw, spec)
        j, t = lower(P, raw), compile_text("# comment\n\n" + GREEDY.replace("machine", "position"))
        self.assertEqual(j.id, t.id)
        host = task()
        self.assertEqual(j.obligations(host), t.obligations(host))
        report = inspect(j, host, spans)
        self.assertEqual(len([x for x in report["blocks"] if x["instruction"][0] == "return"]), 4)
        self.assertTrue(all(x["source"] for x in report["blocks"]))
        self.assertEqual({x["status"] for x in report["obligations"]}, {"open"})
        self.assertNotEqual(j.id, compile_text(GREEDY.replace("prefer machine", "prefer 0")).id)
        self.assertNotEqual(j.bind(host).id, j.bind(task("fixed")).id)
        self.assertEqual(j.bind(task("fixed")).selector, j.selector)
        self.assertIsNone(j.bind(host).selector)

    def test_invalid_sources_and_scope(self):
        for body, code in (
            ("let x = missing", "E_UNBOUND"), ("state n = 0", "E_DUPLICATE"),
            ("if true\n  let x = 1\nassert x == 1", "E_UNBOUND"),
            ("let a = 0\nupdate a = 1", "E_WRITE"),
            ("update p[0] = 0", "E_WRITE"), ("update plan[0] = true", "E_TYPE"),
            ("update plan[0] = 0, plan[0] = 1", "E_ALIAS"),
            ("update plan = plan, plan[0] = 1", "E_ALIAS"),
            ("assert 1 < n < 2", "E_SYNTAX"), ("assert __import__('os')", "E_SYNTAX"),
            ("while true decreases 0\n  assert true", "E_INVARIANT"),
            ("return m = plan", "E_UNREACHABLE"), ("call a = Ghost()", "E_UNBOUND")
        ):
            with self.subTest(body=body), self.assertRaisesRegex(Diagnostic, code):
                simple(body)
        with self.assertRaisesRegex(Diagnostic, "E_EXIT"):
            compile_text(GREEDY.rsplit("  return m = plan", 1)[0])
        with self.assertRaisesRegex(Diagnostic, "E_SCHEMA"):
            lower(P, dict(load(SRC / "greedy.json"), schema="latest"))
        with self.assertRaisesRegex(Diagnostic, "E_SYNTAX"):
            parse(GREEDY.replace("program v1", "program v2"))

    def test_hole_blocks_only_reached_path(self):
        p = simple("if n == 1\n  ?repair")
        t = task()
        goals = [x for x in p.obligations(t) if x.get("hole")]
        self.assertEqual(len(goals), 1)
        self.assertEqual((goals[0]["hole"], goals[0]["status"]), ("repair", "blocked"))
        self.assertEqual(run(p, t, jobs())["status"], "execution_checked")
        r = run(p, t, jobs(1))
        self.assertEqual((r["status"], r["diagnostic"]["path"]), ("blocked", goals[0]["path"]))


class Execution(unittest.TestCase):
    def test_parallel_read_before_write_and_dynamic_alias(self):
        before = "state k = 0\nupdate plan[0] = 1\n"
        p = simple(before + "update k = 1, plan[k] = plan[1], plan[1] = plan[k]")
        r = run(p, task(), jobs(1, 1))
        self.assertEqual(r["output"]["point"]["m"], [0, 1])
        alias = simple(before + "update plan[k] = 1, plan[0] = 0")
        err = run(alias, task(), jobs(1, 1))
        self.assertEqual(err["diagnostic"]["code"], "E_ALIAS")
        self.assertNotIn("output", err)

    def test_loops_and_early_return(self):
        nested = simple("state i = 0\nwhile i < n invariant i <= n decreases n - i\n"
                        "  state j = 0\n  while j < i invariant j <= i decreases i - j\n"
                        "    update j = j + 1\n  update i = i + 1")
        self.assertEqual(run(nested, task(), jobs(0, 0, 0))["status"], "execution_checked")
        empty = run(compile_text(GREEDY), task(), jobs())
        self.assertEqual([x["op"] for x in empty["trace"]], ["state", "if", "return"])
        for old, new, code in (("n - i", "n", "E_RANK"), ("i <= n", "i < n", "E_INVARIANT"),
                               ("0 <= a", "0 < a", "E_PRE"), ("result <= a", "result < a", "E_POST")):
            with self.subTest(code=code):
                r = run(compile_text(GREEDY.replace(old, new)), task(), jobs(1))
                self.assertEqual(r["diagnostic"]["code"], code)
                self.assertEqual(r["status"], "execution_error")

    def test_choice_quantifiers_fallback_and_frontier(self):
        p = simple("state k = 0\nchoose k in range(2) where true prefer 1 - k\nupdate plan[1] = k")
        i, t = jobs(1, 1), task()
        chosen = run(p, t, i)
        self.assertEqual((chosen["actions"], chosen["status"], chosen["coverage"]),
                         ([1], "execution_checked", "open"))
        all_paths = explore(p, t, i)
        self.assertEqual(all_paths["status"], "counterexample")
        self.assertEqual(all_paths["coverage"], "complete")
        self.assertEqual([x["actions"] for x in all_paths["executions"]], [[0], [1]])
        for leaf in all_paths["executions"]:
            self.assertEqual(replay(p, t, i, leaf), leaf)
        fixed = explore(p, task("fixed"), i)
        self.assertEqual((fixed["status"], len(fixed["executions"])), ("instance_checked", 1))
        with self.assertRaisesRegex(Diagnostic, "E_ACTION"):
            replay(p, task("fixed"), i, dict(fixed["executions"][0], actions=[0]))
        for extra, expected in (("", "E_NO_ACTION"), ("\nelse\n  while true invariant true decreases 1\n"
                                                     "    update k = k", "E_RANK")):
            bad = simple("state k = 0\nchoose k in range(2) where false" + extra)
            self.assertEqual(run(bad, t, i)["diagnostic"]["code"], expected)
        fallback = simple("state k = 0\nchoose k in range(0) where true\nelse\n  update plan[1] = 1")
        self.assertEqual(run(fallback, t, i)["status"], "execution_checked")
        cut = explore(compile_text(MOVE), t, jobs(1, 1, 2), paths=1)
        self.assertEqual((cut["status"], cut["coverage"], cut["frontier"]), ("unknown", "open", [[1]]))

    def test_observation_and_limits(self):
        i, t = jobs(2, 1), task("fixed", online=True)
        for read in ("let x = p[1]", "let cache = p", "let x = sum(j, n, p[j])",
                     "let x = maximum(j, n, p[j], 0)",
                     "state k = 0\nchoose k in range(2) where true prefer p[k]"):
            r = run(simple(read), t, i, arrived={"p": 1})
            self.assertEqual(r["diagnostic"]["code"], "E_VISIBILITY")
        hidden = compile_text(GREEDY.replace("0 <= a", "p[1] <= a"))
        self.assertEqual(run(hidden, t, i, arrived={"p": 1})["diagnostic"]["code"], "E_VISIBILITY")
        indirect = compile_text(GREEDY.replace("0 <= a", "p[1] <= a").replace("+ p[j]", "+ 1"))
        self.assertEqual(indirect.read_sets()["Greedy"], dict(direct=["n"], transitive=["n", "p"]))
        self.assertEqual(run(indirect, t, i, arrived={"p": 1})["diagnostic"]["code"], "E_VISIBILITY")
        skip = simple("assert true or p[99] == 0")
        self.assertNotIn("diagnostic", run(skip, t, i))
        for unit in ("steps", "reads", "writes", "comparisons"):
            r = run(compile_text(GREEDY), task(**{unit: 0}), i)
            self.assertEqual(r["diagnostic"]["code"], "E_RESOURCE")
        self.assertEqual(run(compile_text(GREEDY), t, i, fuel=1)["status"], "unknown")
        self.assertEqual(run(compile_text(GREEDY), task(), i, limit=1)["status"], "unknown")

    def test_paired_prefixes(self):
        p = simple("state k = 0\nchoose k in range(2) where true prefer p[0] * k\nupdate plan[0] = k")
        t = task("fixed", online=True)
        r, s = [run(p, t, jobs(1, x), arrived={"p": 1}) for x in (0, 5)]
        self.assertNotEqual(r["instance"], s["instance"])
        self.assertEqual(r["trace"], s["trace"])
        self.assertEqual(r["actions"], s["actions"])
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            replay(p, t, jobs(1, 0), r, arrived={"p": 2})

    def test_replay_counterexample_and_tampering(self):
        p, t, i = lower(P, load(SRC / "greedy.json")), task(), jobs(1, 1, 2)
        r = json.loads(json.dumps(run(p, t, i)))
        self.assertEqual((r["actions"], r["status"], r["violation"]), ([0, 1, 0], "counterexample", {"rat": [1, 3]}))
        self.assertEqual(replay(compile_text(GREEDY), t, i, r), r)
        for key in ("counts", "trace", "subject", "output", "violation", "exit", "status", "program"):
            with self.subTest(key=key), self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
                replay(p, t, i, {**r, key: None})
        for action in ([0, 0, 0], [0, 1, 0, 1], [False, 1, 0]):
            with self.assertRaisesRegex(Diagnostic, "E_ACTION"):
                replay(p, t, i, dict(r, actions=action))
        for new, host, data in ((p, t, jobs(1, 1, 1)), (p, task("fixed"), i), (compile_text(MOVE), t, i)):
            with self.assertRaises(Diagnostic):
                replay(new, host, data, r)

    def test_scheduling_differential(self):
        t = task()
        greedy, moved = compile_text(GREEDY), compile_text(MOVE)
        original = explore(greedy, t, jobs(1, 1, 2))
        self.assertEqual(len(original["executions"]), 4)
        self.assertTrue(all(x["status"] == "counterexample" for x in original["executions"]))
        for n in range(4):
            for values in product(range(4), repeat=n):
                with self.subTest(jobs=values):
                    data = jobs(*values)
                    r = explore(moved, t, data)
                    self.assertEqual((r["status"], r["family"]), ("instance_checked", "open"))
                    bound = max(max(values, default=0), (sum(values) + 1) // 2)
                    order = list(range(n))
                    first = next((k for k in order if 3 * values[k] > 2 * bound), None)
                    if first is not None:
                        order.insert(0, order.pop(first))
                    outcomes = []
                    for actions in product(range(2), repeat=n):
                        loads, plan = [0, 0], [None] * n
                        for j, a in zip(order, actions):
                            if loads[a] != min(loads):
                                break
                            plan[j] = a
                            loads[a] += values[j]
                        else:
                            outcomes.append((list(actions), plan, max(loads)))
                    self.assertEqual([(x["actions"], x["output"]["point"]["m"], x["exit"]["objective"])
                                      for x in r["executions"]], outcomes)

    def test_recursive_exact_knapsack(self):
        t, (data,) = inputs(EX / "knapsack.json", EX / "contracts/decision.json", SRC / "pack_analysis.json",
                            [EX / "items.json"])
        spec, _ = parse((SRC / "knapsack.orp").read_text(encoding="utf8"))
        p = lower(data.problem, spec)
        r = run(p, t, data)
        self.assertEqual((r["status"], r["exit"]["objective"], r["exit"]["checked_points"]),
                         ("execution_checked", 15, 32))
        self.assertEqual(r["violation"], {"rat": [0, 1]})
        self.assertEqual(replay(p, t, data, r), r)
        for rank in (0, ["-", 0, "i"]):
            altered = deepcopy(spec)
            altered["procedures"][0]["decreases"] = rank
            bad = run(lower(data.problem, altered), t, data)
            self.assertEqual(bad["diagnostic"]["code"], "E_RANK")
        spec["procedures"][0]["decreases"] = None
        with self.assertRaisesRegex(Diagnostic, "E_RANK"):
            lower(data.problem, spec)

    def test_mutual_rank_checked_on_each_edge(self):
        text = """program v1
procedure First(i: Nat) -> Nat
  decreases n - i
  if i < n
    call out = Second(i)
    return out
  return 0
procedure Second(i: Nat) -> Nat
  decreases n - i
  call out = First(i + 1)
  return out
algorithm Test() implements host
  call value = First(0)
  state m = fill(n, value)
  return m = m
"""
        # The First-to-First cycle shrinks, but the intervening call does not.
        bad = run(compile_text(text), task(), jobs(1))
        self.assertEqual(bad["diagnostic"]["code"], "E_RANK")
        good = text.replace("decreases n - i", "decreases 2 * (n - i) + 1", 1).replace(
            "decreases n - i", "decreases 2 * (n - i)")
        self.assertEqual(run(compile_text(good), task(), jobs(1))["status"], "execution_checked")
