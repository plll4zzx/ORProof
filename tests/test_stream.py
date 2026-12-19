"""Online information, stable choice, external-call and cache boundaries."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
from unittest import TestCase
from unittest.mock import patch

from core.analysis import declare_analysis
from core.contracts import declare_contract
from core.math import Diagnostic, load
from core.problem import declare
from core.program import compare_prefixes, lower, replay, run
from frontends.program_text import parse

EX = Path(__file__).resolve().parents[1] / "examples"
BASE = EX / "analysis/stream.json"
MODEL = declare(load(EX / "two_machines.json"))
ONLINE = (EX / "program/online.orp").read_text(encoding="utf8")
WORKER = (EX / "program/online_oracle.orp").read_text(encoding="utf8")


def compile_text(text):
    return lower(MODEL, parse(text)[0])


def jobs(*values):
    return MODEL.bind(dict(n=len(values), p=values))


def task(spec=None, actions="all"):
    host = declare_contract(MODEL, dict(load(EX / "analysis/b01.json"), actions=actions))
    return declare_analysis(host, spec or load(BASE))


def inject(text, line):
    return compile_text(text.replace("    let duration", "    " + line + "\n    let duration"))


class ObservationTests(TestCase):
    def test_prefix_pair_with_different_quality(self):
        p = compile_text(ONLINE)
        for actions, counts in [("all", [2, 2]), ("fixed", [1, 1])]:
            t = task(actions=actions)
            a, b = jobs(1, 1, 1), jobs(1, 1, 2)
            answer = compare_prefixes(p, t, a, b)
            self.assertEqual((answer["common"], answer["status"]), (2, "prefixes_checked"))
            self.assertEqual(answer["history_counts"], counts)
            self.assertEqual(answer["outcomes"], ["instance_checked", "counterexample"])
            self.assertEqual(answer["family"], "open")
            self.assertEqual(compare_prefixes(p, t, a, jobs(2, 1, 1))["status"], "incomparable")
            self.assertEqual(compare_prefixes(p, t, a, jobs(1, 1))["status"], "incomparable")
            self.assertEqual(compare_prefixes(p, t, a, b, fuel=1)["status"], "unknown")
        self.assertEqual(compare_prefixes(p, task(), a, b, paths=1)["status"], "unknown")
        self.assertEqual(run(p, task(), jobs())["commitments"], [])

    def test_skip_rewrite_and_domain(self):
        i, t = jobs(1, 1, 1), task()
        skipped = compile_text(ONLINE.replace("commit m[i] = machine", "assert true"))
        self.assertEqual(run(skipped, t, jobs(1))["diagnostic"]["code"], "E_COMMIT")
        self.assertEqual(run(skipped, t, i)["diagnostic"]["code"], "E_VISIBILITY")
        for replacement, code in (("commit m[i + 1] = machine", "E_COMMIT"),
                                  ("commit m[i] = 2", "E_DOMAIN"), ("commit m[i] = 0", "E_COMMIT")):
            bad = compile_text(ONLINE.replace("commit m[i] = machine", replacement))
            result = run(bad, t, i)
            self.assertEqual(result["diagnostic"]["code"], code)
            self.assertNotIn("output", result)
        with self.assertRaisesRegex(Diagnostic, "E_PROTOCOL"):
            run(compile_text(ONLINE), t, i, arrived={"p": 3})
        spec = load(BASE)
        spec["computation"]["commit_each"] = "other"
        with self.assertRaisesRegex(Diagnostic, "E_PROTOCOL"):
            task(spec)

    def test_leaks_through_preprocessing_calls_or_fallback(self):
        t, data = task(), jobs(1, 1, 2)
        for line in ("let cached = p", "let cached = p[i + 1]", "let w = sum(k, n, p[k])",
                     "phase preprocess\n    let total = maximum(k, n, p[k], 0)",
                     "choose machine in range(2) where true prefer p[i + 1]",
                     "choose machine in range(2) where false\n    else\n      let fallback = p[i + 1]"):
            r = run(inject(ONLINE, line), t, data)
            self.assertEqual(r["diagnostic"]["code"], "E_VISIBILITY", line)
            self.assertEqual(r["commitments"], [])
        helper = "procedure Read(k: Nat) -> Nat\n  return p[k]\n\n"
        p = inject(ONLINE.replace("algorithm", helper + "algorithm"), "call hidden = Read(i + 1)")
        self.assertEqual(run(p, t, data)["diagnostic"]["code"], "E_VISIBILITY")
        self.assertIn("p", p.read_sets()["Read"]["direct"])
        self.assertIn("prefix_check", [x["access"] for x in p.access_sites(t)])
        self.assertIn("forbidden_if_reached", [x["access"] for x in inject(ONLINE, "let a = p").access_sites(t)])
        self.assertEqual(compare_prefixes(p, t, data, jobs(1, 1, 0))["status"], "execution_error")

    def test_stream_scope_and_immutable_projection(self):
        p, t, i = compile_text(ONLINE), task(), jobs(3, 0)
        evidence = run(p, t, i)
        self.assertEqual(evidence["arrived"], {"p": 1})
        self.assertEqual([e["index"] for e in evidence["commitments"]], [0, 1])
        self.assertEqual(replay(p, t, i, json.loads(json.dumps(evidence))), evidence)
        altered = deepcopy(evidence)
        altered["commitments"][0]["visible"] = altered["commitments"][1]["visible"]
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            replay(p, t, i, altered)
        static = task(load(EX / "analysis/online.json"))
        self.assertNotEqual(t.computation.id, static.computation.id)
        with self.assertRaisesRegex(Diagnostic, "E_PROTOCOL"):
            compare_prefixes(p, static, i, i)


class WorkerTests(TestCase):
    def test_real_worker_cache_and_charges(self):
        p, t, i = compile_text(WORKER), task(), jobs(0, 0, 0)
        r = run(p, t, i)
        self.assertEqual(r["status"], "execution_checked")
        calls = [e for e in r["trace"] if e["op"] == "memo"]
        self.assertEqual([c["cache"] for c in calls], ["miss", "hit", "hit"])
        self.assertEqual(r["cost"]["phases"]["query"]["solver_calls"], 1)
        self.assertEqual(r["trace"][calls[2]["origin"]], calls[0])
        self.assertEqual(replay(p, t, i, r), r)
        bad = deepcopy(r)
        next(e for e in bad["trace"] if e.get("cache") == "hit")["origin"] = -1
        with self.assertRaisesRegex(Diagnostic, "E_EVIDENCE"):
            replay(p, t, i, bad)
        direct = run(compile_text(WORKER.replace("memo machine", "query machine")), t, i)
        self.assertEqual(direct["counts"]["solver_calls"], 3)
        self.assertEqual(direct["counts"]["steps"], r["counts"]["steps"] + 4)
        self.assertEqual(direct["output"], r["output"])

    def test_untrusted_answer_and_timeout(self):
        p, t, i = compile_text(WORKER), task(), jobs(1)
        for response in (1, True, -1, "0"):
            with patch("core.program.oracles._invoke", return_value=response):
                r = run(p, t, i)
                self.assertEqual(r["diagnostic"]["code"], "E_ORACLE_ANSWER")
                self.assertEqual(r["status"], "blocked")
                self.assertNotIn("output", r)
        with patch("core.program.oracles.subprocess.run", side_effect=subprocess.TimeoutExpired("call", 5)):
            result = run(p, t, i)
            self.assertEqual(result["diagnostic"]["code"], "E_ORACLE_TIMEOUT")
            self.assertEqual(result["status"], "unknown")
            self.assertEqual(result["counts"]["solver_calls"], 1)

    def test_recheck_inputs_and_authority_on_every_query(self):
        p = compile_text(WORKER.replace("load[0], load[1]", "p[i + 1], load[1]"))
        with patch("core.program.oracles._invoke", side_effect=AssertionError("worker received future input")):
            r = run(p, task(), jobs(0, 0))
            self.assertEqual(r["diagnostic"]["code"], "E_VISIBILITY")
            spec = load(BASE)
            spec["computation"]["oracles"]["Least"]["readable_inputs"] = ["n"]
            r = run(compile_text(WORKER), task(spec), jobs(1))
            self.assertEqual(r["diagnostic"]["code"], "E_ORACLE_READ")
            spec["computation"]["oracles"] = {}
            r = run(compile_text(WORKER), task(spec), jobs(1))
            self.assertEqual(r["status"], "blocked")
            self.assertEqual(r["diagnostic"]["code"], "E_ORACLE")
        # Same score vector, new provenance. A previous hit cannot authorize the second read.
        text = WORKER.replace("  while", "  memo initial = Least(0, 0)\n  while")
        spec = load(BASE)
        spec["computation"]["oracles"]["Least"]["readable_inputs"] = ["n"]
        r = run(compile_text(text), task(spec), jobs(0))
        self.assertEqual((r["diagnostic"]["code"], r["counts"]["solver_calls"]), ("E_ORACLE_READ", 1))

    def test_private_payload_and_no_free_precomputation(self):
        captured = []

        def solve(payload, path):
            captured.append(payload)
            return 0

        p = compile_text(WORKER.replace("phase query", "phase preprocess"))
        with patch("core.program.oracles._invoke", side_effect=solve):
            r = run(p, task(), jobs(1))
            self.assertEqual(captured, [{"signature": "argmin.v1", "scores": [[0, 1], [0, 1]]}])
            self.assertEqual(r["cost"]["phases"]["preprocess"]["solver_calls"], 1)
            spec = load(BASE)
            spec["computation"]["limits"]["solver_calls"] = 0
            self.assertEqual(run(p, task(spec), jobs(1))["diagnostic"]["code"], "E_RESOURCE")
            spec["computation"]["oracles"]["Least"]["charges"] = {"steps": 1}
            self.assertEqual(run(p, task(spec), jobs(1))["diagnostic"]["code"], "E_CHARGES")
            self.assertEqual(len(captured), 1)

    def test_exact_rational_max_and_template_binding(self):
        spec = load(BASE)
        spec["computation"]["oracles"]["Least"]["signature"] = "argmax.v1"
        p = compile_text(WORKER.replace("Least(load[0], load[1])", "Least(rat(1,3), rat(1,2))"))
        t = task(spec)
        result = run(p, t, jobs(1))
        self.assertEqual(result["output"]["point"], {"m": [1]})
        self.assertNotEqual(task().id, t.id)
        self.assertEqual(next(e for e in p.access_sites(t) if "oracle" in e)["access"], "check_dependencies")
