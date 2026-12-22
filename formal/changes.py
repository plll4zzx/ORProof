"""Compare program changes without promoting a selected run to a family proof."""
from collections import Counter

from core.dependencies import compare_graphs, compare_local
from core.math import Diagnostic, identity
from core.program import explore, replay, run
from formal import kernel
from formal.local_proofs import LocalSession, environment
from formal.revision import verifier


def check(ok, path, expected):
    if not ok:
        raise Diagnostic("E_COMPARISON", path, expected, "mismatch")


def same(a, b):
    return identity("revision-comparison.v1",a)==identity("revision-comparison.v1",b)


def costs(execution):
    """Reconcile observed counts. These are not symbolic complexity bounds."""
    counts, phases = execution["counts"], execution["cost"]["phases"]
    totals = {k:sum(p[k] for p in phases.values()) for k in counts}
    check(same(counts,totals) and counts["steps"]==len(execution["trace"]), "/cost", "phase totals")
    visits = Counter((e["procedure"],e["block"]) for e in execution["trace"]
                     if e["op"]=="while" and e.get("taken") is True)
    loops = {(x["procedure"],x["block"]):x["iterations"] for x in execution["cost"]["loop_iterations"]}
    check(dict(visits)==loops, "/cost", "taken loop counts")
    return dict(total=counts, peaks={k:execution["cost"][k] for k in ("peak_frames","peak_local_vector_cells")},
                loops=execution["cost"]["loop_iterations"], complexity="open")


def cover(leaves, quantifier):
    """Every observed fork must have exactly its declared children in the prefix tree."""
    check(quantifier in ("all","fixed") and leaves, "/paths", "known action domain")
    next_actions, ends, observed = {}, set(), set()
    for leaf in leaves:
        execution = leaf["execution"]
        prefix = ()
        observed.add(prefix)
        for event in execution["trace"]:
            if event["op"]!="choose" or not event.get("allowed"):
                continue
            allowed, preferred = event["allowed"],event["preferred"]
            domain = allowed if quantifier=="all" else [preferred]
            check(preferred in allowed and event["action"] in domain and len(domain)==len(set(domain)),
                  "/paths", "valid allowed action and preferred choice")
            signature = (tuple(allowed),preferred)
            check(next_actions.setdefault(prefix,signature)==signature, "/paths", "consistent fork")
            prefix += (event["action"],)
            observed.add(prefix)
        check(prefix==tuple(execution["actions"]) and prefix not in ends, "/paths","unique action sequence")
        ends.add(prefix)
    check(not ends.intersection(next_actions),"/paths","no truncated paths")
    for prefix,(allowed,preferred) in next_actions.items():
        domain = allowed if quantifier=="all" else [preferred]
        check(all(prefix+(action,) in observed for action in domain),"/paths","no omitted successor")


def scope(current, record, execution, proof):
    """A non-returning path has no decision, no decision theorem and no reference value."""
    if execution["status"]=="execution_error":
        check(proof is None and "output" not in execution, "/exit", "no decision after failure")
        return "failed"
    check(execution["status"] in ("execution_checked","counterexample") and proof is not None,
          "/exit", "complete proof or refutation")
    expected = "proved" if execution["status"]=="execution_checked" else "refuted"
    check(proof["status"]==expected and proof["scope"]=="instance_decision" and proof["family"]=="open"
          and proof["subject"]==record["subject_ref"] and proof["revision"]==current.id
          and proof["contract"]==record["contract_ref"] and proof["instance"]==record["instance_ref"]
          and proof["reference"]==record["reference_ref"] and same(proof["point"],execution["output"]["point"]),
          "/exit", "point and guarantee bound to the current revision")
    return expected


class Study:
    """A host-owned sequence. The only shared state is the positive in-process cache."""
    def __init__(self, *, cold=False):
        self.cold = cold
        self.work = []
        self.local = LocalSession(cold=cold,work=self.work)
        # Each path gets an instance check. Program-local lemmas are checked once per revision.
        self.decision = verifier(cold=cold,include_local=False)
        self.env = environment(kernel.build(kernel.ROOT))

    def observe(self, current, *, paths=64):
        check(not current.projection and not current.analysis.computation.oracles, "/task", "direct local task")
        record = current.index()
        program = current.revision.program
        args = (program, current.analysis, current.instance)
        selected = run(*args)
        tree = explore(*args, paths=paths)
        check(not tree["frontier"] and tree["executions"], "/paths", "all prefixes explored within budget")
        leaves = []
        preferred = []
        for execution in tree["executions"]:
            replay(*args,execution)
            if same(execution,selected):
                preferred.append(len(leaves))
            proof = None if execution["status"]=="execution_error" else self.decision(current,execution)
            verdict = scope(current, record, execution, proof)
            leaves.append(dict(execution=execution, proof=proof, verdict=verdict, cost=costs(execution)))
        cover(leaves,record["actions"])
        check(len(preferred)==1, "/selector", "one independently reconstructed default path")
        verdicts = {leaf["verdict"] for leaf in leaves}
        if "failed" in verdicts:
            aggregate = "failed"
        else:
            check(tree["coverage"]=="complete", "/coverage", "complete instance paths")
            aggregate = "refuted" if "refuted" in verdicts else "proved"
        start = len(self.work)
        local = self.local.check(current,self.env)
        work = self.work[start:]
        if local["status"] in ("unsupported","no_local_goals"):
            check(not work and not local["goals"], "/local", "no evidence from missing local backend")
            effort = dict(cold=self.cold, revision=current.id, reused=[], rechecked=[], modules=[])
        else:
            effort, = work
        sites = [n["site"] for n in local["goals"]]
        check(sorted(sites)==sorted(effort["reused"]+effort["rechecked"])
              and len(set(sites))==len(sites) and not (self.cold and effort["reused"]),
              "/work", "disjoint complete local work")
        return dict(compiled=record, local=local, paths=leaves, selected=preferred[0],
                    scope="single_instance", actions=tree["actions"], coverage=tree["coverage"],
                    verdict=aggregate, family="open", runtime="trusted_interpreter",
                    cost_theorem="open"), effort


def choice(row):
    return row["paths"][row["selected"]]


def compare_obligations(left,right):
    a,b = left["compiled"],right["compiled"]
    for field in ("problem_ref","instance_ref","contract_ref","analysis_ref","reference_ref",
                  "actions","scope","units","direction","transform_refs","semantics"):
        check(same(a[field],b[field]), "/"+field, "unchanged mathematical context")
    check(a["subject_ref"]!=b["subject_ref"] and a["program_ref"]!=b["program_ref"],
          "/subject","distinct programs")
    same_task = a["task_ref"]==b["task_ref"]
    if same_task:
        check(b["parent"]==a["revision_ref"], "/parent", "direct authorized child")
    else:
        check(b["parent"] is None, "/parent", "fresh replacement declaration")
    old, new = set(a["goal_refs"]), set(b["goal_refs"])
    for row in (left,right):
        idx = row["compiled"]
        ids = set(idx["goal_refs"])
        check(row["local"]["subject"]==idx["subject_ref"] and row["local"]["revision"]==idx["revision_ref"]
              and ids=={g["id"] for g in idx["goals"]} and len(ids)==len(idx["goals"])
              and all(n["obligation"] in ids for n in row["local"]["goals"]),
              "/goals", "current subject and complete obligation links")
    local = compare_local(left["local"],right["local"])
    before = {n["site"]:n for n in left["local"]["goals"]}
    after = {n["site"]:n for n in right["local"]["goals"]}
    for site in local["reusable"]:
        check(same_task and all(same(before[site][k],after[site][k]) for k in
              ("proposition","uses","key","axioms","theorem","kind","strides")),
              "/reuse", "identical approved implications within the same task")
    return dict(change="revision" if same_task else "replacement",
                obligations=dict(retired=sorted(old-new), introduced=sorted(new-old), retained=sorted(old&new)),
                dependencies=compare_graphs(a["dependencies"],b["dependencies"]), local=local,
                contract=a["contract_ref"], actions=a["actions"], scope=a["scope"])


def compare(left,right):
    edge = compare_obligations(left,right)
    x,y = choice(left),choice(right)
    diff = {k:y["cost"]["total"][k]-v for k,v in x["cost"]["total"].items()}
    return dict(edge,selected_cost_delta=diff, same_selected_module=bool(x["proof"] and y["proof"]
                and x["proof"]["module"]==y["proof"]["module"]),
                same_selected_point=bool(x["proof"] and y["proof"] and same(x["proof"]["point"],y["proof"]["point"])))


def local_work(index, local, work):
    """Account for failed batches too. Distinguish an audited implication
    from a proof of the complete obligation it was generated from."""
    sites = [g["site"] for g in local["goals"]]
    check(work["revision"] == local["revision"] == index["revision_ref"] and
          local["subject"] == index["subject_ref"] and len(set(sites)) == len(sites)
          and not work["reused"] and sites == work["rechecked"], "/work", "fresh local obligations")
    modules = work["modules"]
    check(all(m["status"] != "reused" for m in modules), "/work", "fresh module audits")
    accepted = {name for m in modules if m["status"] == "accepted" for name in m["declarations"]}
    links = {key:[] for key in index["goal_refs"]}
    for goal in local["goals"]:
        check(goal["obligation"] in links and
              (goal["status"] != "proved" or goal["theorem"] in accepted),
              "/work", "current goal and successful proof module")
        links[goal["obligation"]].append(goal["site"])
    for binding in local.get("frontier",{}).get("bindings",[]):
        check(binding["obligation"] in links and binding["theorem"] in accepted,
              "/frontier", "current conditional rule")
    return dict(links=links, rechecked=sites, reused=work["reused"], modules=modules,
                attempts=len(modules), rejected=sum(m["status"] != "accepted" for m in modules),
                declaration_attempts=sum(len(m["declarations"]) for m in modules),
                distinct_accepted=len(accepted))


def replacement(before, after, version, *, cold):
    """Use a shared session on first observation. Replay starts without
    a cache and has to reproduce even the per-module attempt records."""
    work = []
    session = LocalSession(cold=cold,work=work)
    env = environment(version)
    rows = []
    for current,index,execution in (before,after):
        check(same(current.index(),index) and all(execution[k] == index[ref] for k,ref in
              (("subject","subject_ref"),("task","analysis_ref"),("instance","instance_ref"),
               ("program","program_ref"))), "/execution", "current program, subject and instance")
        local = session.check(current,env)
        check(len(work) == 1 and work[0]["cold"] is cold, "/work", "one local proof run")
        verified = local_work(index,local,work.pop())
        rows.append(dict(compiled=index,local=local,verification=verified,execution=costs(execution)))
    edge = compare_obligations(*rows)
    check(edge["change"] == "replacement" and not edge["obligations"]["retained"] and
          not edge["local"]["reusable"], "/replacement", "fresh algorithm obligations")
    for row in rows:
        del row["compiled"]
    return dict(edge=edge,before=rows[0],after=rows[1])
