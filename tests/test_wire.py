"""M1 S16. Exercise actual command boundaries and check failure before side effects."""
from contextlib import redirect_stderr, redirect_stdout
from hashlib import sha256
from io import BytesIO, StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from checks.trace import ROOT
from core import admission
from core.math import Diagnostic, identity, load
from core.wire import Bounds, FRAME, INTEGER_DIGITS, MODULE, REPORT
from frontends import task
from frontends.agent import serve
from frontends.program_text import parse


def nested(n):
    return "["*n+"0"+"]"*n


class Boundary(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.src = ROOT/"examples/tasks/pack-95.json"
        self.out = self.root/"record.json"

    def command(self, op, *options, source=None, ok=False):
        stdout = StringIO()
        with redirect_stdout(stdout):
            rc = task.main([op, str(source or self.src), "--root", str(ROOT), *map(str, options)])
        self.assertEqual(rc, 0 if ok else 1, stdout.getvalue()[:300])
        row = json.loads(stdout.getvalue())
        if ok:
            return row
        self.assertEqual(row["status"], "rejected")
        self.assertEqual(row["diagnostic"]["code"], "E_BUDGET", row)
        return row["diagnostic"]["path"]

    def test_exact_limits_and_escaped_strings(self):
        self.assertEqual(Bounds(5, 1, 1).parse('"数"', "/x"), "数")
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            Bounds(4, 1, 1).parse('"数"', "/x")
        for b in (FRAME, MODULE, REPORT):
            with self.subTest(depth=b.depth):
                b.check(b.parse(nested(b.depth-1), "/x"), "/x")
                with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                    b.parse(nested(b.depth), "/x")
        # Only value nodes count. Quotes, escapes, brackets and colons inside strings are data.
        value = {'a\\"[}': ['a"\\:', "[{"*512, {"b": None}]}
        text = json.dumps(value, indent=1)
        tiny = Bounds(len(text), 4, 6)
        self.assertEqual(tiny.parse(text, "/x"), value)
        tiny.check(value, "/x")
        for over in (Bounds(len(text), 3, 6), Bounds(len(text), 4, 5)):
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                over.parse(text, "/x")
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                over.check(value, "/x")
        for text, code in [('{"x":1,"x":0}', "E_DUPLICATE"), ('[0.1]', "E_EXACT"),
                           ('["missing]', "E_JSON"), ('"\\ud800"', "E_JSON")]:
            with self.assertRaisesRegex(Diagnostic, code):
                MODULE.parse(text, "/x")
        self.assertLess(MODULE.parse("-"+"1"*INTEGER_DIGITS, "/x"), 0)
        with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
            MODULE.parse("-"+"1"*(INTEGER_DIGITS+1), "/x")

    def test_task_rejections_hide_input_paths_and_fields(self):
        marker = "ORProof_Source_Private_58240"
        private = self.root/(marker+".json")

        def observe(*args, exit_code=1):
            out, err = StringIO(), StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                if exit_code == 2:
                    with self.assertRaises(SystemExit) as failure:
                        task.main(args)
                    self.assertEqual(failure.exception.code, exit_code)
                else:
                    self.assertEqual(task.main(args), exit_code)
            raw = err.getvalue() if exit_code == 2 else out.getvalue()
            self.assertEqual(out.getvalue() if exit_code == 2 else err.getvalue(), "")
            self.assertNotIn(marker, raw)
            self.assertNotIn(str(self.root).replace("\\","\\\\"), raw)
            self.assertFalse(self.out.exists())
            return json.loads(raw)

        command = ["run",str(private),"--report",str(self.out),"--root",str(ROOT)]
        self.assertEqual(observe(*command),dict(status="open",error="FileNotFoundError"))
        self.assertEqual(observe(*command,"--"+marker,exit_code=2)["diagnostic"]["code"],"E_ARGUMENT")
        original = load(self.src)
        for data, code, path in (
                (json.dumps(dict(original, **{marker:42})), "E_UNKNOWN", "/"),
                (json.dumps(dict(original, schema=marker)), "E_SCHEMA", "/schema"),
                ('{"'+marker+'":0,"'+marker+'":1}', "E_DUPLICATE", "/task"),
                (json.dumps(dict(original,imports=dict(original["imports"], **{marker:1}))),
                 "E_UNKNOWN", "/imports")):
            private.write_text(data, encoding="utf8")
            row = observe(*command)
            self.assertEqual(row, dict(status="rejected",diagnostic=dict(code=code,path=path,redacted=True)))
        private.write_bytes(self.src.read_bytes())
        with patch.object(task, "execute", side_effect=RuntimeError(marker)):
            self.assertEqual(observe(*command), dict(status="open",error="RuntimeError"))
        # A trusted in-process caller still receives the original location.
        with self.assertRaises(Diagnostic) as issue:
            task.compile_task(ROOT,dict(original,**{marker:42}))
        self.assertEqual(issue.exception.path,"/"+marker)

    def test_file_roles_before_dispatch(self):
        data = self.root/"large.json"
        raw = self.src.read_bytes()
        data.write_bytes(raw.ljust(MODULE.size, b" "))
        self.assertEqual(MODULE.load(data, "/task"), load(self.src))
        with data.open("ab") as handle:
            handle.write(b" ")
        with patch.object(task, "execute") as execute, patch.object(task, "compile_task") as compile_task:
            self.assertEqual(self.command("run", "--report", self.out, source=data), "/task")
            self.assertEqual(self.command("run", "--changes", data, "--report", self.out), "/changes")
            self.assertEqual(self.command("inspect", "--candidate", data), "/candidate")
            self.assertEqual(self.command("transfer", "--map", data, "--target", self.src), "/map")
            self.assertEqual(self.command("transfer", "--map", self.src, "--target", data), "/target")
            execute.assert_not_called()
            compile_task.assert_not_called()
        self.assertFalse(self.out.exists())

    def test_bound_model_and_program_imports(self):
        manifest = load(self.src)
        for ref in manifest["imports"].values():
            path = self.root/ref["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((ROOT/ref["path"]).read_bytes())
        prefix = b"program v1\nalgorithm A() implements host\n  if "
        for role, raw, code in (
                ("instance", b" "*(MODULE.size+1), "E_BUDGET"),
                ("analysis", b"\xff", "E_ENCODING"),
                ("problem", b'{"objective":'+nested(1200).encode()+b'}', "E_BUDGET"),
                ("problem", b"[0"+b",0"*(MODULE.nodes-1)+b"]", "E_BUDGET"),
                ("program", prefix+b"("*65+b"1"+b")"*65, "E_BUDGET"),
                ("program", prefix+b"1+"*70+b"0\n    finish q", "E_BUDGET"),
                ("program", prefix+b"1"*4097, "E_BUDGET"),
                ("program", b'{"body":'+nested(100).encode()+b'}', "E_BUDGET")):
            ref = manifest["imports"][role]
            path = self.root/ref["path"]
            original = path.read_bytes()
            ref["sha256"] = sha256(raw).hexdigest()
            path.write_bytes(raw)
            with self.subTest(role=role, size=len(raw)), patch.object(task, "assemble") as assemble:
                with self.assertRaises(Diagnostic) as rejected:
                    task.compile_task(self.root, manifest)
                self.assertEqual(rejected.exception.code, code)
                self.assertTrue(rejected.exception.path.startswith("/imports/"+role))
                assemble.assert_not_called()
            path.write_bytes(original)
            ref["sha256"] = sha256(original.replace(b"\r\n", b"\n")).hexdigest()
        self.assertEqual(task.compile_task(self.root, manifest).id, task.compile_task(ROOT, manifest).id)
        with self.assertRaisesRegex(Diagnostic, "tokens"):
            parse("a "*MODULE.nodes+"a")

    def test_agent_rejects_large_startup_before_workspace(self):
        import sys
        from frontends import agent
        data = self.root/"model.json"
        state = self.root/"state.sqlite"
        data.write_text('{"objective":'+nested(300)+'}', encoding="utf8")
        output = StringIO()
        with patch.object(sys, "argv", ["agent", "--problem", str(data), "--state", str(state)]), \
                patch.object(agent, "bind") as bind, redirect_stdout(output):
            self.assertEqual(agent.main(), 1)
            bind.assert_not_called()
        row = json.loads(output.getvalue())
        self.assertEqual(row["status"], "invalid_host")
        self.assertEqual(row["diagnostic"]["code"], "E_BUDGET")
        self.assertEqual(row["diagnostic"]["path"], "/problem")
        self.assertFalse(state.exists())

    def test_report_limit_and_cold_replay(self):
        with patch.object(task, "execute") as execute:
            for text in ('{"proof":{"certificate":'+nested(REPORT.depth)+'}}', "{}"):
                self.out.write_text(text, encoding="utf8")
                if text == "{}":
                    with self.out.open("ab") as handle:
                        handle.truncate(REPORT.size+1)
                self.assertEqual(self.command("replay", "--report", self.out, "--expect", "0"*64), "/report")
            execute.assert_not_called()
        self.out.unlink()
        with patch.object(task, "REPORT_LIMITS", Bounds(1024, REPORT.depth, REPORT.nodes)):
            self.assertEqual(self.command("run", "--report", self.out), "/report")
            self.assertFalse(self.out.exists())
        row = self.command("run", "--report", self.out, ok=True)
        before = self.out.read_bytes()
        replay = self.command("replay", "--report", self.out, "--expect", row["digest"], ok=True)
        self.assertEqual(replay["digest"], row["digest"])
        self.assertEqual(replay["status"], "replayed")
        self.assertEqual(before, self.out.read_bytes())

    def test_embedded_edits_and_object_inputs(self):
        # Valid report digest cannot widen the standalone edit budget.
        with patch.object(task, "compile_task") as compile_task:
            for edit in ("x"*MODULE.size, json.loads(nested(MODULE.depth))):
                obj = dict(changes=[edit])
                self.out.write_bytes(REPORT.encode(obj, "/report"))
                self.assertEqual(self.command("replay", "--report", self.out, "--expect",
                                              identity(task.REPORT, obj)), "/changes")
            cycle = []
            cycle.append(cycle)
            with self.assertRaisesRegex(Diagnostic, "E_BUDGET"):
                task.execute(ROOT, load(self.src), [], saved=dict(proof=cycle), prove=True)
            compile_task.assert_not_called()

    def test_stream_and_guard_recover(self):
        from core.agent import Workspace
        from library.schedule_search import schedule_space
        from tests.test_agent import message
        from tests.test_synthesis import TASK, SEED
        ws = Workspace(schedule_space(TASK, SEED))
        initial = ws.handle(message("inspect"))
        good = json.dumps(message("inspect")).encode()+b"\n"
        bad = [nested(2000).encode(), b"1"*(INTEGER_DIGITS+1), b"[0"+b",0"*(FRAME.nodes-1)+b"]"]
        output = StringIO()
        serve(ws, BytesIO(b"".join(raw+b"\n"+good for raw in bad)), output)
        rows = [json.loads(row) for row in output.getvalue().splitlines()]
        self.assertEqual(len(rows), 6)
        for rejected, accepted in zip(rows[::2], rows[1::2]):
            self.assertEqual(rejected["result"]["diagnostic"]["code"], "E_BUDGET")
            self.assertEqual(accepted["status"], "ok")
            for key in ("cursor", "remaining", "head"):
                self.assertEqual(accepted[key], initial[key])
        with self.assertRaisesRegex(admission.Denied, "^request$"):
            admission.decode(nested(2000).encode(), 4096, "request")
        self.assertEqual(admission.decode(good, 4096, "request"), message("inspect"))
