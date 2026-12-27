"""Freeze an explicit local M4.16 roster. No safety or independent sign-off."""
import argparse
import json
import os
from pathlib import Path
import platform
import sys
from time import perf_counter_ns
import unittest

from checks import reference_docs
from core.math import identity, load
from formal import kernel
from . import freeze, m1
from .m1 import require

SCHEMA = "orproof.m416.v1"
GROUPS = {
    "domains": ("m4_domains",),
    "extensions": ("m4_extensions",),
    "targeted": ("g123","g456","g789","research_api","unified","integer","cut_feedback","math_modules","isolation","revisions","construction","object_state","external_objects","dispatch","solve_fold","selection","recursive","fold_agreement","scalar_call","update_plan","universal_domain","conjunction","abstraction","cohort"),
}


def methods(suite):
    for test in suite:
        if isinstance(test,unittest.TestSuite):
            yield from methods(test)
        else:
            yield test.id()


def prepare(pin):
    import z3
    snapshot = freeze.verify(expect=pin)
    require(snapshot["status"]=="unchanged" and pin,"baseline mismatch")
    text = reference_docs.text(freeze.ROOT/"docs/implementation-plan.md")
    domains = m1.table(text,"6-6-1",3)
    extensions = m1.table(text,"6-7-1",4)
    require(len(domains)==5 and len(extensions)==7,"scope changed")
    groups = {}
    for name,modules in GROUPS.items():
        group = []
        for module in modules:
            key = "tests.test_p7_"+module
            suite = unittest.defaultTestLoader.loadTestsFromName(key)
            tests = list(methods(suite))
            require(tests and all(t.startswith(key+".") for t in tests),"invalid roster "+key)
            group.extend(tests)
        require(len(set(group))==len(group),"duplicate tests")
        groups[name] = group
    version = dict(baseline=pin,inventory=snapshot["current"],lean=kernel.build(kernel.ROOT),
                   z3=z3.get_version_string(),python=platform.python_version(),platform=sys.platform)
    return dict(schema=SCHEMA,version=version,groups=groups,domains=domains,extensions=extensions,
                budget=dict(runs_per_test=1,retries=0,tests=sum(map(len,groups.values())),
                            limits="source_bound_test_parameters"))


def summarize(plan,records):
    require(set(records)==set(plan["groups"]),"missing or extra group")
    result = {}
    for key,names in plan["groups"].items():
        run = records[key]
        tests = m1.check_run(plan["version"],names,"portable",run,identity(m1.RUN,run))
        require(run["runtime"]==dict(system=platform.system(),machine=platform.machine(),
                                     python=platform.python_version()),"different host")
        result[key] = dict(status=run["status"],ran=run["ran"],passed=list(tests.values()).count("passed"),
                           outstanding={k:v for k,v in tests.items() if v!="passed"},
                           incidents=run["incidents"],receipt=identity(m1.RUN,run))
    pending = ["full_regression","independent_selection","independent_replay","nine_layer_scores",
               "safety_signoff","M4.7","M4.8"]
    pending.extend(k for k,r in result.items() if r["status"]!="observed")
    coverage = {k:[dict(item=line[0],group_receipt=result[k]["receipt"],
                        group_status=result[k]["status"],independent="pending") for line in plan[k]]
                for k in ("domains","extensions")}
    return dict(schema=SCHEMA,plan=identity(SCHEMA,plan),groups=result,coverage=coverage,
                pending=pending,acceptance="open",S17="paused")


def write(path,obj):
    with path.open("x",encoding="utf8") as f:
        json.dump(obj,f,sort_keys=True,ensure_ascii=False)
        f.write("\n")


def collect(plan,out):
    out.mkdir(parents=True)
    write(out/"plan.json",plan)
    records = {}
    elapsed = {}
    for key,names in plan["groups"].items():
        start = perf_counter_ns()
        records[key] = m1.collect(plan["version"],names,"portable")
        elapsed[key] = perf_counter_ns()-start
        write(out/(key+".json"),records[key])
        print(key,records[key]["status"],records[key]["ran"],flush=True)
    write(out/"cost.json",elapsed)
    require(prepare(plan["version"]["baseline"])==plan,"source or plan drift")
    result = summarize(plan,records)
    write(out/"report.json",result)
    return result


def verify(plan,folder,digest):
    require(identity(SCHEMA,load(folder/"plan.json"))==identity(SCHEMA,plan),"stale plan")
    result = summarize(plan,{k:load(folder/(k+".json")) for k in plan["groups"]})
    require(identity(SCHEMA,result)==digest==identity(SCHEMA,load(folder/"report.json")),
            "receipt mismatch")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--plan",action="store_true")
    mode.add_argument("--output",type=Path)
    mode.add_argument("--verify",type=Path)
    parser.add_argument("--expect")
    parser.add_argument("--digest")
    a = parser.parse_args()
    try:
        plan = prepare(os.environ.get("ORPROOF_BASELINE"))
        key = identity(SCHEMA,plan)
        if a.plan:
            print(key)
            return 0
        require(key==a.expect,"plan mismatch")
        if a.output:
            root = freeze.ROOT
            require(root not in a.output.resolve().parents or root/".tools" in a.output.resolve().parents,
                    "use .tools or external output")
            result = collect(plan,a.output)
        else:
            result = verify(plan,a.verify,a.digest)
        print(json.dumps(dict(digest=identity(SCHEMA,result),pending=result["pending"],acceptance="open")))
        return 0 if all(r["status"]=="observed" for r in result["groups"].values()) else 2
    except (ValueError,KeyError,TypeError,OSError,RuntimeError) as error:
        parser.error(str(error))


if __name__=="__main__":
    raise SystemExit(main())
