"""Higher-order selection and capacity invariants use the same object interface."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from orproof.driver import ROOT, study


class Selection(TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        src = ROOT/"examples/p7/construction"
        self.entry = src/"SelectRun.orp"
        self.module = (src/"Select.orp").read_text()
        self.data = src/"select.json"

    def test_predicate_dependency(self):
        source = self.entry.read_text()
        first = study(None,source,self.root/"first",action="evaluate",entry=self.entry,data_path=self.data)
        self.assertEqual(first.get("output"),dict(first=[7],selected=[7,3,8],
                        pending=dict(entries=[3,7],room=0)),first.get("issue"))
        changed = source.replace("0 < x","x < 0")
        second = study(None,changed,self.root/"second",action="evaluate",entry=self.entry,
                       data_path=self.data,previous=self.root/"first")
        self.assertEqual(second.get("output"),dict(first=[-2],selected=[-2,-1],
                         pending=dict(entries=[-1,-2],room=0)),second.get("issue"))
        uses = {d["name"]:d["dependencies"] for d in second["declarations"]}
        for key in ("first","selected","pending"):
            self.assertIn("positive",uses[key])

    def test_capacity_failure(self):
        bad = self.module.replace("room(tmp) - 1","room(tmp)")
        report = study(None,bad,self.root/"bad",action="lemmas")
        self.assertEqual(report["status"],"open")
        self.assertEqual(report["issue"]["lemma"],"preserved")

    def test_empty_selection(self):
        path = self.root/"zero.json"
        path.write_text('{"capacity":0,"values":[0,-1]}')
        r = study(None,self.entry.read_text(),self.root/"empty",action="evaluate",
                  entry=self.entry,data_path=path)
        self.assertEqual(r.get("output"),dict(first=[],selected=[],pending=dict(entries=[],room=0)),
                         r.get("issue"))
