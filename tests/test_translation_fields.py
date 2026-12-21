"""Distinguish a proof for another problem from a proof for the supplied input."""
from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from core.semantics import TranslationMismatch, inspect, lower, read
from formal import kernel
from formal.semantics import certify
from frontends import semantics, task
from tests.test_revision import ROOT, example
from tests.test_semantics import BASE, D, EXPANDED, encode


class TranslationFields(TestCase):
    def difference(self, raw, candidate):
        with self.assertRaises(TranslationMismatch) as caught:
            inspect(raw, lower(encode(candidate)))
        return caught.exception

    def test_opposite_inequality_proves_only_the_other_task(self):
        data = read(BASE)
        data["scenarios"][0]["rows"][0]["sense"] = "le"
        other = certify(encode(data))
        self.assertEqual(other["status"], "instance_optimal")
        self.assertEqual(other["result"]["best"], dict(point=[0, 0], value=0))
        error = self.difference(BASE, data)
        self.assertEqual(error.expected["point"], dict(x=0, y=0))
        self.assertTrue(error.actual["feasible"])
        self.assertEqual(error.expected["failed"][0]["sense"], "ge")
        self.assertEqual(error.public, dict(code="E_WITNESS", path="/scenarios/0/rows/0/sense",
                         redacted=True, reason="value", target="/constraints/0", relation="reversed"))
        with TemporaryDirectory() as root, patch.object(kernel, "build", side_effect=AssertionError):
            candidate = Path(root)/"other.json"
            candidate.write_bytes(encode(data))
            with redirect_stdout(StringIO()) as out:
                self.assertEqual(semantics.main([str(D/"production.json"), "--candidate", str(candidate)]), 1)
            self.assertEqual(json.loads(out.getvalue()), dict(status="rejected", diagnostic=error.public))

    def test_first_structural_change_and_best_counterexample_are_separate(self):
        data = read(EXPANDED)
        data["scenarios"][1]["rows"][0]["coefficients"][1] = 7
        data["objective"][0] = 0
        exc = self.difference(EXPANDED, data)
        self.assertEqual(exc.path, "/objective")
        self.assertEqual(exc.public["path"], "/scenarios/1/rows/0/coefficients/1")
        self.assertEqual(exc.public["target"], "/constraints/1")
        self.assertNotIn("relation", exc.public)

    def test_redundant_row_and_missing_scenario(self):
        missing = self.difference(EXPANDED, read(BASE))
        self.assertEqual(missing.public, dict(code="E_WITNESS", path="/scenarios/1",
                                               redacted=True, reason="missing"))
        data = read(BASE)
        rows = data["scenarios"][0]["rows"]
        rows.append(dict(rows[0], rule="private_label"))
        for raw, model, reason in [(BASE,data,"extra"), (encode(data),read(BASE),"missing")]:
            with self.subTest(reason=reason):
                error = self.difference(raw, model)
                self.assertEqual(error.public, dict(code="E_PROVENANCE", path="/scenarios/0/rows/1",
                                                    redacted=True, reason=reason))

    def test_header_and_target_changes_hide_names_and_costs(self):
        for field, value, path in [
                ("variables",[dict(name="private_label", lo=0, hi=10), read(BASE)["variables"][1]],
                 "/variables/0/name"), ("direction","maximize","/direction"), ("unit","private_label","/unit"),
                ("guarantee","feasible","/guarantee"), ("constant",87542,"/constant"),
                ("objective",[3,87542],"/objective/1")]:
            with self.subTest(field=field):
                exc = self.difference(BASE, dict(read(BASE), **{field:value}))
                self.assertEqual(exc.public["path"],path)
                self.assertNotIn("private_label",json.dumps(exc.public))
                self.assertNotIn("87542",json.dumps(exc.public))

    def test_projection_cli_locates_reidentified_rule(self):
        manifest = example("periods-bc")
        model = json.loads((ROOT/manifest["imports"]["problem"]["path"]).read_bytes())
        rows = model["scenarios"][1]["rows"]
        rows[0]["rule"] = "private_label"
        index = len(model["scenarios"][0]["rows"])
        with TemporaryDirectory(dir=ROOT) as directory:
            path = Path(directory)/"problem.json"
            text = encode(model).decode()
            path.write_bytes(text.encode())
            manifest["imports"]["problem"] = dict(path=path.relative_to(ROOT).as_posix(), sha256=kernel.digest(text))
            entry = path.with_name("task.json")
            entry.write_bytes(encode(manifest))
            with redirect_stdout(StringIO()) as out:
                self.assertEqual(task.main(["compile",str(entry),"--root",str(ROOT)]), 1)
            self.assertEqual(json.loads(out.getvalue())["diagnostic"], dict(
                code="E_PROVENANCE", path="/scenarios/1/rows/0/rule", redacted=True,
                target=f"/constraints/{index}", reason="value"))
