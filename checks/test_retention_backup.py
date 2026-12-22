"""The S25 drill only supports scoped observations for the frozen, synthetic guest."""
from copy import deepcopy
import sys
from unittest import TestCase

from . import retention_backup as review
from .acceptance import decision


class IdleInspection(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = decision._read(review.rc.BASE/"backup.json",review.BACKUP)
        checkout = review.rc.checkout()
        cls.root,_ = checkout.__enter__()
        cls.addClassCleanup(checkout.__exit__,None,None,None)

    def test_actual_linux_sequence(self):
        result = review.verify(self.root,self.record)
        self.assertEqual((result["acceptance"],result["verifier"]),("open","substituted"))
        self.assertEqual(result["ticks"],56)
        self.assertLess(result["cleared_ns"],result["deadline_ns"])
        self.assertEqual(result["delays_ns"],[241709292,214294417,64365750])

    def test_changed_archive_stale_source_or_missing_removal(self):
        for path,value in [(("archive",),"0"*64),(("guest","observed","archive"),"0"*64),
                           (("guest","collector"),"0"*64),(("removed",),False),
                           (("guest","version","baseline"),review.rc.migration.PINS[review.rc.migration.CLIENT_FIX]),
                           (("guest","verifier"),"native"),(("guest","acceptance"),"passed")]:
            data = deepcopy(self.record)
            row = data
            for key in path[:-1]:
                row = row[key]
            row[path[-1]] = value
            with self.subTest(path=path),self.assertRaises(ValueError):
                review.verify(self.root,data)

    def test_missed_check_bad_stop_and_wrong_order(self):
        for change in ("busy","gap","clock","timer","stop","late","reset","count","withdraw","exit"):
            data = deepcopy(self.record)
            obs = data["guest"]["observed"]
            first = obs["first"]
            if change=="busy":
                obs["busy"][-1] = "running"
            elif change=="gap":
                del obs["ticks"][10:18]
            elif change=="clock":
                obs["ticks"][12][0] = obs["ticks"][12][1]+1
            elif change=="timer":
                obs["ticks"].remove([first[k] for k in ("start","end","status")])
            elif change=="stop":
                first["status"] = "ready"
            elif change=="late":
                first["cleared"] = obs["deadline"]+1
            elif change=="reset":
                obs["restores"][1]["inspection"]["restored"] = 1
            elif change=="count":
                obs["copies"] = 1
            elif change=="withdraw":
                obs["withdrawn"] = obs["deadline"]
            else:
                obs["exit"] = 0
            with self.subTest(change=change),self.assertRaises(ValueError):
                review.verify(self.root,data)

    def test_restored_inputs_are_never_consumed(self):
        for index in (0,1):
            for key,value in (("denied","stopped"),("snapshots",1),("verifications",1),("checked",0)):
                data = deepcopy(self.record)
                data["guest"]["observed"]["restores"][index][key] = value
                with self.subTest(index=index,key=key),self.assertRaises(ValueError):
                    review.verify(self.root,data)

    def test_unrecognized_payload_is_refused_before_backup(self):
        with self.assertRaisesRegex(ValueError,"unexpected snapshot"):
            review.capture([sys.executable,"-I","-B","-c","print('{}')"])
