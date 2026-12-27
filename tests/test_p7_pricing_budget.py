"""Budget enforcement tests for search. LP ranks are not proof receipts."""
from importlib.util import find_spec
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, skipUnless
from unittest.mock import patch

from tests.p7 import pricing_budget as budget
from tests.test_p7_local_pricing import propose


class PricingBudget(TestCase):
    def test_overrun_during_write_not_credited(self):
        def simulated(*args,checkpoint,**kwargs):
            checkpoint(0,(3,2.5),dict(proposal="ready"))
            checkpoint(1,(9,8.5),dict(proposal="late"))
            self.fail("search continued after deadline")

        options = dict(seed=17,passes=0,local_rounds=1,refinements=2,seconds=5)
        with TemporaryDirectory() as tmp,patch.object(budget.search,"propose",simulated):
            clock = iter([100,102,103,106,107,108])
            path = Path(tmp)/"trial"
            result = budget.run(b"",b"",options,path,True,lambda:next(clock))
            self.assertEqual(result["state"],"deadline")
            self.assertEqual(result["best"]["epoch"],0)
            self.assertEqual(result["events"],{"checkpoint":1})
            self.assertTrue((path/"epoch-1.json").is_file())
            log = (path/"history.jsonl").read_text(encoding="utf8")
            self.assertEqual([json.loads(line)["late"] for line in log.splitlines()],[False,True])

    def test_no_completion_no_candidate(self):
        def unfinished(raw,warm,seed,passes,record,**kwargs):
            record(dict(event="trial",rank=(10,9.9)))
        with TemporaryDirectory() as tmp,patch.object(budget.search,"propose",unfinished):
            clock = iter([0,2,3])
            result = budget.run(b"",b"",dict(seed=17,passes=0,local_rounds=1,refinements=2,seconds=1),
                                Path(tmp)/"trial",False,lambda:next(clock))
            self.assertIsNone(result["best"])
            self.assertEqual(result["checkpoints"],[])

    @skipUnless(find_spec("highspy"),"requires HiGHS")
    def test_checkpoints_do_not_change_completed_search(self):
        for fixed in (True,False):
            options = dict(local_rounds=4,refinements=2,hold_prices=fixed)
            previous,events = propose(**options)
            saved = []
            current,now = propose(**options,checkpoint=lambda i,r,p:saved.append((i,r,p)))
            self.assertEqual((previous,events),(current,now))
            self.assertEqual([i for i,r,p in saved],[0,1,2])
            self.assertEqual(saved[-1][2],current)
