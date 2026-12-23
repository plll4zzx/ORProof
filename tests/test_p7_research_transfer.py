"""Check actual Lean closure, feedback, scope and denial of unsupported reuse."""
from copy import deepcopy
import json
from unittest import TestCase
from unittest.mock import patch

from core.math import Diagnostic, load
from core.synthesis.research import replay
from formal import kernel
from frontends import research_transfer as transfer
from tests.p7.unweighted import PIN, ROOT

REQUEST = load(ROOT/"examples/p7/session/transfer.json")


class Transfer(TestCase):
    def test_original_theorems_use_one_discovery(self):
        report = transfer.research(REQUEST, PIN)
        self.assertEqual(report["acceptance"], "open")
        self.assertEqual(report["spent"], 18)
        first, second, lemma = report["conjectures"]
        self.assertEqual([first["status"], second["status"], lemma["status"]], ["open", "open", "accepted"])
        self.assertIn("omega could not", first["log"])
        self.assertEqual(second["feedback"], first["id"])
        self.assertEqual(lemma["feedback"], second["id"])
        self.assertEqual(lemma["dependencies"], [])
        self.assertEqual(kernel.digest(lemma["source"]), lemma["id"])
        self.assertTrue(kernel.valid_audit([transfer.NAME], lemma["axioms"]))
        modules = set()
        for index, (before, after, width) in enumerate([(28, 13, 4), (21, 18, 3)]):
            row = report["tasks"][index]
            self.assertEqual(row["status"], "proved")
            self.assertEqual(row["reused"], bool(index))
            self.assertEqual(row["retrieval"][1-index]["status"], "incompatible")
            seed = row["retrieval"][index]
            self.assertEqual(seed["counts"]["steps"], before)
            trial, = [t for t in row["trials"] if t["task"] == row["selected"]]
            self.assertEqual(trial["seed"], seed["task"])
            self.assertEqual(trial["counts"]["steps"], after)
            self.assertEqual(trial["output"], seed["output"])
            self.assertEqual(trial["substitution"]["k"], width)
            self.assertEqual(trial["lemma"], lemma["id"])
            loop = trial["program"]["body"][trial["site"]["position"]]
            self.assertEqual(loop[4][0][0], "if")
            graph = trial["evidence"]["graph"]
            self.assertEqual(graph["task"], trial["task"])
            self.assertEqual(graph["scope"], "typed_stack_family")
            self.assertEqual(graph["kernel"], "accepted")
            self.assertIn(transfer.NAME, graph["dependencies"][graph["theorem"]])
            self.assertNotIn(transfer.NAME, graph["dependencies"]["ORProof.Auto.translation"])
            modules.add(graph["module"])
        self.assertEqual(len(modules), 2)
        forged = deepcopy(report)
        forged["conjectures"].pop(0)
        with self.assertRaisesRegex(Diagnostic, "E_REPLAY"):
            replay(forged, report)

    def test_withdrawal_blocks_both_even_in_reverse_order(self):
        request = dict(REQUEST, goals=REQUEST["goals"][::-1], library=REQUEST["library"][::-1])
        _, _, _, p = transfer.compile_seed(request["goals"][0], request["library"][0])
        lemma = transfer.propose(next(transfer.sites(p)), lambda: True, [])
        with patch.object(transfer, "rewrite", side_effect=AssertionError):
            result = transfer.research(request, PIN, withdraw=lemma["id"])
            self.assertEqual([r["status"] for r in result["tasks"]], ["withdrawn", "withdrawn"])
            self.assertTrue(all(r["retrieval"] and not r["trials"] for r in result["tasks"]))
            with self.assertRaisesRegex(Diagnostic, "E_VERSION"):
                transfer.research(request, PIN, withdraw="unrelated")

    def test_no_budget_or_authority(self):
        with patch.object(kernel, "build", side_effect=AssertionError):
            for limit in (0, 1):
                report = transfer.research(dict(REQUEST, budget=limit), PIN)
                self.assertEqual(report["spent"], limit)
                self.assertFalse(report["conjectures"])
                self.assertEqual([r["status"] for r in report["tasks"]], ["budget", "budget"])
            for permission in REQUEST["allow"]:
                request = dict(REQUEST, allow=[a for a in REQUEST["allow"] if a != permission])
                with self.assertRaisesRegex(Diagnostic, "E_AUTHORITY"):
                    transfer.research(request, PIN)
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                transfer.research(dict(REQUEST, budget=True), PIN)
            wrong = deepcopy(REQUEST)
            wrong["goals"][0]["imports"]["program"] = REQUEST["library"][0]
            with self.assertRaisesRegex(Diagnostic, "E_UNKNOWN"):
                transfer.research(wrong, PIN)

    def test_unproved_or_unused_lemma_cannot_authorize_transfer(self):
        with patch.object(transfer, "prove", side_effect=AssertionError):
            limited = transfer.research(dict(REQUEST, budget=3), PIN)
            self.assertEqual([c["status"] for c in limited["conjectures"]], ["open", "open"])
            self.assertFalse(any(r["trials"] for r in limited["tasks"]))
        unused = dict(graph=dict(status="proved", theorem="other", dependencies={"other": []}))
        with patch.object(transfer, "prove", return_value=unused):
            result = transfer.research(dict(REQUEST, budget=32), PIN)
            self.assertEqual([r["status"] for r in result["tasks"]], ["unproved", "unproved"])
            self.assertFalse(any("selected" in r for r in result["tasks"]))

    def test_alpha_renaming_and_rejected_shapes(self):
        _, _, _, p = transfer.compile_seed(REQUEST["goals"][0], REQUEST["library"][0])
        site = next(transfer.sites(p))
        first = list(transfer.conjectures(site))
        moved = json.loads(json.dumps(p).replace('"hired"', '"quantity"'))
        moved["body"] = moved["body"][:2]
        self.assertEqual(list(transfer.conjectures(next(transfer.sites(moved)))), first)
        moved["body"][1][2] = []
        self.assertFalse(list(transfer.sites(moved)))

    def test_same_weak_guard_can_pass_one_sample_and_break_another(self):
        for index in (0, 1):
            manifest, docs, _, p = transfer.compile_seed(REQUEST["goals"][index], REQUEST["library"][index])
            site = next(transfer.sites(p))
            _, weak, safe, *_ = transfer.conjectures(site)
            edited, _ = transfer.rewrite(p, site, weak["guard"], 4)
            trial = transfer.candidate(manifest, docs, edited)[-1]
            if index == 0:
                self.assertEqual(trial["status"], "execution_checked")
            else:
                self.assertEqual(trial["diagnostic"]["code"], "E_INVARIANT")
            edited, _ = transfer.rewrite(p, site, safe["guard"], 4)
            checked = transfer.candidate(manifest, docs, edited)[-1]
            self.assertEqual(checked["status"], "execution_checked")
            taken = [x["taken"] for x in checked["trace"] if x["op"] == "if"]
            self.assertEqual(taken, [index == 0] * 3)
