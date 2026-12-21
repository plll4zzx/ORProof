"""A source build must ignore the Lake cache and account for each actual import."""
from copy import deepcopy
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
from unittest import TestCase
from unittest.mock import patch

from checks import source_order as review
from core.math import load


class SourceOrder(TestCase):
    def test_module_names_have_exact_registered_locations(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            project = root/"formal"
            package = project/"bridge/.lake/packages/lib"
            path = package/"B/C.lean"
            path.parent.mkdir(parents=True)
            path.write_bytes(b"")
            roots = dict(project=project, library=package)
            self.assertEqual(review.module_path(path, roots), ("library", "B.C"))
            for name in ("B.C.lean", "Outside.lean", "D.olean"):
                file = (package if name != "Outside.lean" else root)/name
                file.write_bytes(b"")
                with self.assertRaises(ValueError):
                    review.module_path(file, roots)
            with self.assertRaises(ValueError):
                review.module_path(Path("B/C.lean"), roots)

    def test_compare_sources_to_orproof_and_package_pins(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/"Example.lean"
            path.write_bytes(b"original\r\n")
            data = b"original\n"
            pins = dict(lib="a"*40)
            files = {"formal/Example.lean": review.sha256(data).hexdigest()}
            with patch.object(review.subprocess, "run", return_value=SimpleNamespace(stdout=data)) as git:
                for owner in ("ORProofF0", "lib"):
                    self.assertEqual(review.source_bytes(owner, "Example", path, pins, files), data)
                self.assertEqual(git.call_args.args[0][-1], pins["lib"]+":Example.lean")
                path.write_bytes(b"later")
                for owner in ("ORProofF0", "lib"):
                    with self.assertRaises(ValueError):
                        review.source_bytes(owner, "Example", path, pins, files)

    def test_transitive_closure_and_artifacts(self):
        built = dict(A=dict(package="lib", imports=["Init"], sha256="rebuilt"))
        actual = dict(A=dict(package="lib", sha256="rebuilt"), Init=dict(package="lean", sha256="toolchain"))
        review.verify_imports(built, actual)
        for wrong in (dict(A=actual["A"]), dict(Init=actual["Init"]), dict(actual, B=actual["A"]),
                      dict(actual, A=dict(package="lib", sha256="cached")),
                      dict(actual, A=dict(package="other", sha256="rebuilt"))):
            with self.assertRaises(ValueError):
                review.verify_imports(built, wrong)

    def test_clean_lean_build_without_cached_project_modules(self):
        with TemporaryDirectory() as tmp:
            work = Path(tmp).resolve()
            source = work/"Sample.lean"
            source.write_text("import ORProof.Audit\n")
            files = load(review.ROOT/review.LOCK)["files"]
            with patch.dict(os.environ, LEAN_PATH="unrelated", LEAN_SRC_PATH="unrelated"):
                compiler = review.Rebuild(work, {}, files)
            self.assertEqual(compiler.env["LEAN_PATH"], str(work/"out/ORProofF0"))
            compiler.build([source])
            self.assertEqual(list(compiler.modules), ["ORProof.Audit"])
            output = work/"out/ORProofF0/ORProof/Audit.olean"
            self.assertEqual(compiler.modules["ORProof.Audit"]["sha256"], review.sha256(output.read_bytes()).hexdigest())
            with self.assertRaisesRegex(ValueError, "existing"):
                compiler.build_module("ORProof.Audit")
            output.rename(work/"Previous.olean")
            (work/"src/ORProof/Audit.lean").write_text("different")
            with self.assertRaisesRegex(ValueError, "staged source drift"):
                compiler.build_module("ORProof.Audit")
            with self.assertRaisesRegex(ValueError, "changed proof"):
                compiler.check("Sample.lean", ["missing"], dict(module="wrong"))

    def test_receipt_does_not_transfer_between_builds(self):
        row = dict(id="a", environment=dict(sources=dict(A=dict(imports=["B"], source="x", sha256="y"))))
        review.match(row, row, "a")
        with self.assertRaises(ValueError):
            review.match(row, row, "b")
        for k in ("source", "sha256", "imports"):
            saved = deepcopy(row)
            del saved["environment"]["sources"]["A"][k]
            with self.assertRaises(ValueError):
                review.match(row, saved, "a")
