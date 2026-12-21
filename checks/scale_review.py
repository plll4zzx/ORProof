"""Independently account for every scheduled Q06 observation, including timeouts."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys

from . import criteria_review
from .acceptance import candidate, migration
from .acceptance.oracle import identity, require
from .layer_review import same

ITEMS = ("Q06",)
PROBE = Path(__file__).with_name("scale_observations.py")
REVIEWER = "checks.scale_review"
TRUST = ("限冻结版的单机、单线程、整数试验。复算 Windows 归档的分母、阶段耗时和计分，"
         "信任原主机硬件与时钟记录，未重新测量硬件或证明跨机性能。")
ARCHIVE = "ff7d7c42e617e3eba580a8971390ba18b560512c906a536ac80c104458669c7d"
SCHEDULE = "855993a3c45591162d5d5ecc7ecd9cb7fa818f2cd480cdd7ca9bb04cd538ed2a"


def recount(archive):
    matrix = archive["manifest"]
    plan = matrix["plan"]
    cases = {(c["tier"],c["seed"]):c["input"] for c in matrix["cases"]}
    expected = set(product(range(len(plan["tiers"])),plan["seeds"],range(plan["repeats"]),plan["modes"]))
    rows, runs = archive["rows"],archive["runs"]
    same([len(rows),len(runs),len(matrix["schedule"]),len(expected)],[162]*4,"scheduled denominator")
    require(len(cases)==len(set(cases.values()))==9,"case inventory")
    outcomes = Counter()
    paired = {}
    for i,(row,run,slot) in enumerate(zip(rows,runs,matrix["schedule"])):
        tier,seed,rep,mode = (row[k] for k in ("tier","seed","repeat","mode"))
        key = tier,seed,rep,mode
        require(key in expected,"duplicated or unknown slot")
        expected.remove(key)
        same({k:row[k] for k in slot},slot,"order")
        same([row["input"],row["tag"]],[cases[tier,seed],identity("allocation.slot.v2",[SCHEDULE,i])],"identity")
        worker = run["worker"]
        total = worker["elapsed_ns"]
        parts = [row[k+"_ns"] for k in ("startup_and_transfer","conversion","model","build","solve",
                                         "recheck","recovery_and_verify","unassigned")]
        require(all(n is None or type(n) is int and n>=0 for n in parts),"timing")
        same([row["elapsed_ns"],sum(n for n in parts if n is not None)],[total,total],"phase sum")
        limit = plan["budget"]["wall_ms"]*1000000
        summary = run["summary"]
        status = worker["interruption"] or ("timeout" if total>limit else summary["stop"])
        admitted = status in ("optimal","quality")
        same([row["outcome"],row["admitted"],row["score"]],[status,admitted,summary["upper_pair"]],"outcome")
        if admitted:
            require(summary["first_feasible_ns"]<limit and summary["quality"]["reached"] is True,"late or unverified")
        if tier==0 and mode in ("flow","direct"):
            require(status=="optimal","calibration outcome")
            paired.setdefault((seed,rep),[]).append(row["score"])
        outcomes[status] += 1
    calibrated = len(paired)==9 and all(len(pair)==2 and pair[0]==pair[1] for pair in paired.values())
    same(dict(outcomes),dict(optimal=75,quality=60,timeout=27),"retained outcomes")
    return [len(rows),outcomes["optimal"]+outcomes["quality"],outcomes["timeout"],calibrated]


def assess(facts):
    with candidate.checkout(migration.CLIENT_FIX) as root:
        archive = json.loads((root/"examples/portfolio/repeated-results.json").read_bytes())
        plan = json.loads((root/"examples/portfolio/repeated.json").read_bytes())
    matrix = archive["manifest"]
    same(matrix["plan"],plan,"declared budget and tolerance")
    same(identity("allocation.repetitions",{k:v for k,v in archive.items() if k!="digest"}),ARCHIVE,"original trials")
    same(identity("allocation.schedule.v2",{k:v for k,v in matrix.items() if k!="id"}),SCHEDULE,"original schedule")
    same([matrix["threads"],archive["environment"]["threads"]],[1,1],"threads")
    checks = dict(positive=([ARCHIVE,SCHEDULE,archive["environment"]],[facts["digest"],facts["schedule"],facts["environment"]]),
                  negative=([["missing","E_STUDY","/schedule"],["substitution","E_SCOPE","/task"],
                             ["tolerance","E_STUDY","/schedule"],["budget","E_STUDY","/schedule"]],facts["errors"]),
                  independent=(recount(archive),[facts[k] for k in ("trials","admitted","timeouts","calibrated")]))
    for k,(target,value) in checks.items():
        same(value,target,"Q06/"+k)
    return dict(Q06=dict(reason="复算六种配置、九个输入和三次重复的计时与判定，保留超时并核对小档配对",
                          checks=checks))


if __name__ == "__main__":
    criteria_review.main(sys.modules[__name__])
