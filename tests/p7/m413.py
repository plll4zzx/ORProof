"""Untrusted structural search over feedback folds and contiguous row partitions."""
from itertools import product
from tests.p7 import m411 as lab, m412_native as native
from tests.p7.research_matrix import check
from tests.p7 import m414_control as control


def program(plan):
    """Build a loop nest from a strip size, register encoding and reduction."""
    if control.bands(plan["score"]):
        return control.program(plan)
    lanes, nested, offset, score = (plan[k] for k in ("lanes","nested","offset","score"))
    check(lanes in (1,2,4) and offset in (1,2) and score in (0,1,"positive"),"invalid plan")
    short = score == "positive"
    lines = ["program v1","algorithm Fold() implements host"]
    def add(depth, text):
        lines.append("  "*depth+text)
    add(1,"if n == 0")
    add(2,"return move = 1")
    registers = ["column","selected"] + ([] if short else ["best"])
    for name in ["i",*registers]:
        add(1,f"state {name} = 0")
    if short:
        add(1,"state bound = loaded")
    add(1,"while i < n invariant i <= n decreases n - i")
    if nested:
        add(2,"while column < loaded invariant column <= loaded decreases loaded - column")
    level = 2+int(nested)
    for k in range(lanes):
        if k:
            add(level,"if column < loaded")
        d = level+int(k>0)
        read = "gaps[i]" if score == 1 else "hits[i]"
        write = f"selected = column + {offset}"
        if short:
            add(d,"if 0 < "+read)
            add(d+1,"update "+write+", i = bound, column = loaded")
            add(d,"else")
            add(d+1,"update i = i + 1, column = column + 1")
        else:
            add(d,"if best < "+read)
            add(d+1,"update "+write+", best = "+read)
            add(d,"update i = i + 1, column = column + 1")
    if not nested:
        add(2,"if column == loaded")
    d = 2 if nested else 3
    add(d,"if selected == 0")
    add(d+1,"return move = 0")
    add(d,"if i == n")
    add(d+1,"return move = selected"+(" + 1" if offset == 1 else ""))
    add(d,"update "+", ".join(k+" = 0" for k in registers)+(", bound = bound + loaded" if short else ""))
    add(1,"return move = 0")
    return "\n".join(lines)+"\n"


def regroup(model, cap):
    if not cap:
        return model
    check(model["quantifier"]=="fixed_all" and model["coverage"]=="complete","need universal coverage")
    rows = [dict(r,rule=f"r{i}_{j}") for i,s in enumerate(model["scenarios"])
            for j,r in enumerate(s["rows"])]
    check(1 <= cap <= 64 and len(rows)<=64*cap,"group budget")
    return dict(model,scenarios=[dict(name=f"b{i}",rows=rows[i:i+cap])
                                 for i in range(0,len(rows),cap)])


def train(models):
    """Score all programs on identical tasks. Cache only identical ordered solve requests."""
    cache, results = {}, []
    sizes = {0,1}
    for m in models:
        count = sum(len(s["rows"]) for s in m["scenarios"])
        sizes.update((count+k-1)//k for k in range(1,count+1))
    for nested,lanes,offset,score in product((False,True),(1,2,4),(1,2),(0,1,"positive")):
        plan = dict(nested=nested,lanes=lanes,offset=offset,score=score)
        engine = native.Native(program(plan))
        for cap in sorted(sizes):
            trials = []
            for j,m in enumerate(models):
                def ask(problem,active,cmd,ms):
                    key = j,cap,tuple(s["name"] for s in active or []),cmd
                    if key not in cache:
                        cache[key] = lab.port(problem,active,cmd,ms)
                    return cache[key]
                try:
                    task = regroup(m,cap)
                    run = native.execute(task,engine,serve=ask)
                    native.reference(engine,run)
                    check(not lab.semantics.source_value(m,run["history"][-1]["point"])[0],"unfinished")
                    size = {s["name"]:len(s["rows"]) for s in task["scenarios"]}
                    rows = sum(size[name] for step in run["history"] for name in step["active"])
                    trials.append(dict(steps=run["steps"],moves=run["moves"],rows=rows))
                except ValueError as e:
                    trials.append(dict(error=str(e)))
            results.append(dict(plan=dict(plan,cap=cap),trials=trials,
                                failed=sum("error" in t for t in trials),
                                rows=sum(t.get("rows",0) for t in trials),
                                calls=sum(len(t["moves"])-2 for t in trials if "moves" in t),
                                steps=sum(t.get("steps",0) for t in trials)))
    return sorted(results,key=lambda r:(r["failed"],r["rows"]+r["calls"],r["steps"]))


def transfer(model, ratio, point):
    """Relate universal safety and cost at *every* point, not only the incumbent."""
    from formal.semantics import _literal
    large = len(model["variables"])>6
    host = "host0" if large else "input"
    solution = "optimal0" if large else "solution"
    names = ["sameSafety","sameObjective","sourceRatio"]
    src = f"""
set_option maxHeartbeats 20000000
def beforeGrouping : Task := readTask {_literal(lab.encode(model).decode())}
theorem sameSafety (p : Point) : safe beforeGrouping p = safe original p := by
  simp only [safe, accepts, beforeGrouping, original, {host}, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_assoc]
theorem sameObjective (p : Point) : cost beforeGrouping p = cost original p := rfl
theorem sourceRatio : Gap.Ratio beforeGrouping {point} {ratio.numerator} {ratio.denominator} := by
  obtain ⟨_,pos,fac,⟨_,insideP,ok⟩,lower⟩ := {solution}
  refine ⟨rfl,pos,fac,⟨by change valid beforeGrouping = true; decide +kernel,insideP,?_⟩,?_⟩
  · change safe beforeGrouping _ = true
    rw [sameSafety]
    exact ok
  · rintro y ⟨mem,hy⟩
    change safe beforeGrouping y = true at hy
    rw [sameSafety] at hy
    exact lower y ⟨mem,hy⟩
"""
    return src+"".join(f"run_cmd ORProof.audit `{k}\n" for k in names),names
