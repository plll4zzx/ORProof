"""Structural replay must inspect unused options and both directions."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from unittest import TestCase

from tests.test_p7_point_replay import SOURCE

MODEL = """NAME pair
ROWS
 N z
 E B2
 L ba
 E A1
 G choice
 E B1
 L ab
 E A2
COLUMNS
    m 'MARKER' 'INTORG'
    x z 1.25 ab -6
    x ba -6 choice -1
    y choice -1 z 1
    y ba -4 ab -4
    m 'MARKER' 'INTEND'
    g ba 1 A2 -1
    g B2 1
    f A1 1 B1 -1
    f ab 1
RHS
    rhs A1 3 B1 -3
    rhs A2 -5 B2 5
    rhs choice -1
BOUNDS
 UP b x 1
 UP b y 1
ENDATA
"""
POINT = "=obj= 1.25\nx 1\nf 3\ng 5\n"


class NetworkTree(TestCase):
    def replay(self, model, expected, mode="network", failure=False):
        with TemporaryDirectory() as tmp:
            p = Path(tmp)
            (p/"pair.mps").write_bytes(model.encode())
            (p/"pair.sol").write_bytes(POINT.encode())
            r = subprocess.run(["lean","--run",str(SOURCE),"pair.mps","pair.sol",mode,"100","120"],
                               cwd=p,capture_output=True,encoding="utf8",timeout=180)
            self.assertEqual(r.returncode,int(failure),r.stderr+r.stdout)
            self.assertIn(expected,r.stderr if failure else r.stdout)
            if failure:
                self.assertNotIn("point_checked",r.stdout)
            else:
                self.assertIn("objective=5/4 optimality=open",r.stdout)

    def test_reverse_demand_and_unselected_offer(self):
        self.replay(MODEL,"nodes=2 treeCosts=#[125, 125]")
        cheaper = MODEL.replace("-4","-5").replace("ab","left").replace("ba","right")
        self.replay(cheaper,"nodes=2 treeCosts=#[100, 100]")

    def test_asymmetric_unselected_option(self):
        bad = MODEL.replace("ba -4","ba -5")
        self.replay(bad,"binary=2 opened=1","opening")
        self.replay(bad,"invalid design column",failure=True)

    def test_cut_bound(self):
        source = SOURCE.with_name("TreeCover.lean")
        root = SOURCE.parents[2]
        with TemporaryDirectory() as tmp:
            for valid in (True,False):
                text = source.read_text(encoding="utf8")
                if not valid:
                    # Dropping the price threshold leaves a true tree lemma but
                    # no bound for a design with at least as many edges as cities.
                    text = text.replace("(threshold : p U r + deficit ≤ k * U.card)", "")
                path = Path(tmp)/"Check.lean"
                path.write_bytes(text.encode())
                r = subprocess.run(["lake","env","lean",str(path)],cwd=root/"formal/bridge",
                                   capture_output=True,encoding="utf8",timeout=180)
                if valid:
                    self.assertEqual(r.returncode,0,r.stdout+r.stderr)
                    self.assertIn("'ORProof.TreeCover.designLower' depends on axioms: "
                                  "[propext, Classical.choice, Quot.sound]",r.stdout)
                else:
                    self.assertNotEqual(r.returncode,0)
                    self.assertIn("omega",r.stdout)
