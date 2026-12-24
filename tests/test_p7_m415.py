"""Supplied program and proof controls, without any agent decision."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from tests.p7 import m415_audit as audit


class LanguageAudit(unittest.TestCase):
    def setUp(self):
        base = audit.ROOT/"examples/p7/audit"
        self.source = (base/"memory.orp").read_text(encoding="utf8")
        self.fixture = audit.load(base/"memory.json")

    def probe(self, source):
        with TemporaryDirectory() as tmp:
            return audit.probe(source,self.fixture,Path(tmp))

    def test_supplied_family_and_missing_input(self):
        with TemporaryDirectory() as tmp:
            report = audit.known_family("initialize",dict(n=3),Path(tmp))
        self.assertEqual(report["family"],"proved")
        self.assertEqual(report["without_library"]["path"],"/library")

    def test_memory(self):
        r = self.probe(self.source)
        self.assertEqual(r["status"],"trace_checked",r)
        self.assertEqual(r["moves"],[1,3,2,0])
        self.assertEqual(r["family"],"open")

    def test_parallel_swap_and_copy(self):
        source = self.source.replace("fill(loaded, 0)","""fill(2, 0)
  update seen[0] = 4, seen[1] = 1
  update seen[0] = seen[1], seen[1] = seen[0]
  let snapshot = seen
  update seen[0] = 0, seen[1] = 0
  update seen = snapshot""")
        self.fixture = dict(frames=self.fixture["frames"][1:2],moves=[1,2])
        r = self.probe(source)
        self.assertEqual(r["status"],"trace_checked",r)

    def test_locations_and_native_rejections(self):
        for old,new,code,line,exit_code in (
            ("loaded, 0","1, 0","E_INDEX",11,-2),
            ("gaps[i],","gaps[i], seen[0] = 1,","E_ALIAS",13,-8),
            ("n - i","2","E_RANK",10,-5),
        ):
            with self.subTest(code=code):
                source = self.source.replace(old,new)
                issue = self.probe(source)["issue"]
                self.assertEqual(issue["diagnostic"]["code"],code)
                self.assertEqual(issue["source"]["line"],line)
                self.assertTrue(issue["obligations"])
                session = audit.native.Native(source).session(2)
                self.assertEqual(session.send(None),1)
                with self.assertRaisesRegex(ValueError,f"native exit {exit_code}"):
                    session.send(self.fixture["frames"][0])

    def test_backend_limit_after_reference(self):
        r = self.probe(self.source.replace("loaded, 0","65, 0"))
        self.assertEqual(r["prefixes"],4)
        self.assertEqual(r["issue"]["classification"],"backend_difference")
        self.assertEqual(r["issue"]["source"]["line"],6)

    def test_wrong_expectation(self):
        self.fixture["moves"][1] = 2
        r = self.probe(self.source)
        self.assertEqual(r["issue"]["classification"],"undetermined")
        self.assertEqual(r["issue"]["prefix"],1)
        self.assertNotIn("native",r)

    def test_static_paths(self):
        c = audit.census()
        self.assertIn("library.cover_discovery",c["paths"]["frontends.research_session"])
        self.assertIn("formal.selection",c["library_imports"])
        self.assertEqual(c["programs"]["examples/p7/audit/memory.orp"]["operations"]["let"],1)
