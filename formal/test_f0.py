"""F0 acceptance suite. Every proof attempt uses a fresh temporary Lean module."""
from copy import deepcopy
from pathlib import Path
import shutil
import tempfile
import unittest

import f0
from program import Invalid, read, translate


class Replay(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.p = read(f0.EXAMPLES / "prefix.json", "/program")
        cls.c = read(f0.EXAMPLES / "sum.json", "/contract")
        cls.version = f0.build(f0.ROOT)

    def check(self, p, c):
        result = f0.check(p, c, version=self.version)
        self.assertTrue(all(s["lean"] == s["python"] for s in result["samples"]), result["log"])
        return result

    def test_clean_build(self):
        original = self.check(self.p, self.c)
        self.assertEqual(original["status"], "accepted", original["log"])
        self.assertEqual(set(original["axioms"]), set(f0.DECLS))
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name in original["sources"]:
                (root / name).parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(f0.ROOT / name, root / name)
            self.assertFalse((root / ".lake").exists())
            replay = f0.check(self.p, self.c, root=root)
            self.assertEqual(original, replay)

    def test_mutations(self):
        for path, replacement, goal in [
            ("/program/update/i", "i", "strict_progress_and_bound"),
            ("/program/update/acc", "acc", "prefix_sum"),
            ("/program/while", "i <= n", "index_in_bounds"),
            ("/program/while", "false", "postcondition"),
            ("/contract/ensures", "length", "postcondition"),
            ("/program/return", 0, "postcondition"),
            ("/program/return", "xs[i]", "defined"),
        ]:
            with self.subTest(path=path, replacement=replacement):
                doc = {"program": deepcopy(self.p), "contract": deepcopy(self.c)}
                parts = path.split("/")[1:]
                parent = doc
                for key in parts[:-1]:
                    parent = parent[key]
                parent[parts[-1]] = replacement
                report = self.check(doc["program"], doc["contract"])
                self.assertEqual(report["status"], "open", report["log"])
                self.assertIn("type mismatch", report["log"])
                self.assertEqual(report["diagnostic"]["path"], path)
                self.assertEqual(report["diagnostic"]["goal"], goal)

    def test_equivalent_edit_is_open_without_counterexample(self):
        p = deepcopy(self.p)
        p["update"]["acc"] = ["+", "xs[i]", "acc"]
        report = self.check(p, self.c)
        self.assertEqual(report["status"], "open")
        self.assertIsNone(report["diagnostic"]["witness"])

    def test_repair_from_diagnostic(self):
        report = self.check(read(f0.EXAMPLES / "broken.json", "/program"), self.c)
        issue = report["diagnostic"]
        self.assertEqual((issue["xs"], issue["goal"]), ([1], "prefix_sum"))
        edited = deepcopy(report["program"])
        _, _, field, key = issue["path"].split("/")
        edited[field][key] = ["+", "acc", "xs[i]"]
        fixed = self.check(edited, report["contract"])
        self.assertEqual(fixed["status"], "accepted")
        self.assertNotEqual(fixed["target_sha256"], report["target_sha256"])

    def test_untrusted_proofs(self):
        src = f0.lean_source(*translate(self.p, self.c))
        for declaration, proof, expected, clue in [
            ("", "by sorry", "forbidden_axiom", "sorryAx"),
            ("axiom fake : Certificate submitted requested", "fake", "forbidden_axiom", "fake"),
            ("theorem Fake.certifiedPrefix : True := True.intro",
             "Fake.certifiedPrefix", "open", "type mismatch"),
            ("", "by intro xs; constructor; simp [start, invariant]", "open", "unsolved goals"),
        ]:
            with self.subTest(proof=proof):
                # Deliberately corrupt the proof in a test-only module. No such CLI option.
                altered = src.replace(":= ORProof.certifiedPrefix", ":= " + proof)
                self.assertNotEqual(altered, src)
                altered = altered.replace("theorem checked :", declaration + "\ntheorem checked :")
                result = f0.verify(f0.ROOT, altered)
                self.assertEqual(result["status"], expected, result["log"])
                self.assertIn(clue, result["log"])

    def test_closed_syntax(self):
        for value in [False, 0.5, -1, ["?", 0, 1], "acc\n#eval 0"]:
            with self.subTest(value=value), self.assertRaises(Invalid):
                translate({**self.p, "return": value}, self.c)
        for key in ["return", "while", "update"]:
            with self.subTest(key=key), self.assertRaises(Invalid) as err:
                translate({k: v for k, v in self.p.items() if k != key}, self.c)
            self.assertEqual(err.exception.path, "/program/" + key)
        with self.assertRaises(Invalid):
            translate(self.p, {**self.c, "assume": "xs = []"})
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "duplicate.json"
            path.write_text('{"update":{"i":0,"i":1}}', encoding="utf-8")
            with self.assertRaises(Invalid) as err:
                read(path, "/program")
            self.assertEqual(err.exception.path, "/program/update/i")


if __name__ == "__main__":
    unittest.main(verbosity=2)
