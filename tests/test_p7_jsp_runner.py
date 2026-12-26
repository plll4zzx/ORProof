"""Strict historical replay uses its original Python without skipping tests."""
from pathlib import Path
import sys
from unittest import TestCase
from unittest.mock import patch

from checks import regression as r


class Interpreter(TestCase):
    def setUp(self):
        self.exe = Path(sys.executable).resolve()
        self.report = dict(errors=[],suites={})
        self.modules = {key:[key+".Example.test"] for key in (r.JSP_MODULE,"tests.normal")}
        self.signature = dict(engine="cpython",python="original",executable_sha256="1"*64)

    def collect(self, signatures, missing=False):
        def issue(folder,*args,**kwargs):
            if args[-1]=="--inventory":
                self.assertNotIn("executable",kwargs)
                return 0,self.modules
            name = args[-1]
            self.assertEqual(kwargs.get("executable"),self.exe if name == r.JSP_MODULE else None)
            passed = [] if missing and name == r.JSP_MODULE else self.modules[name]
            return 0,dict(ran=len(passed),passed=passed,skipped=[],errors=[],unexpected=[],
                          expected_failures=[])
        with patch.object(r,"invoke",side_effect=issue), patch.object(r,"jsp_interpreter",side_effect=signatures):
            return r.run_modules(self.report,None,"tests","test*.py",jsp_python=self.exe)

    def test_only_archived_module(self):
        code,rows = self.collect([self.signature]*2)
        self.assertEqual((code,rows["ran"],self.report["errors"]),(0,2,[]))
        self.assertEqual(self.report["module_interpreters"],{r.JSP_MODULE:self.signature})

    def test_missing_case(self):
        self.collect([self.signature]*2,missing=True)
        self.assertTrue(any(r.JSP_MODULE in e for e in self.report["errors"]))

    def test_wrong_runtime(self):
        with patch.object(r,"invoke",return_value=(0,["cpython","changed"])):
            with self.assertRaisesRegex(ValueError,"exact archived"):
                r.jsp_interpreter(self.exe)
        with self.assertRaisesRegex(ValueError,"changed during replay"):
            self.collect([self.signature,dict(self.signature,executable_sha256="0"*64)])

    def test_missing_module(self):
        del self.modules[r.JSP_MODULE]
        with self.assertRaisesRegex(ValueError,"missing JSP"):
            self.collect([])
