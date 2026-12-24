"""Propose exact rational bounds. Only audited Lean declarations certify the input."""
from math import ceil, lcm
from time import perf_counter_ns

import z3

from core.backends import discrete
from core.math import scalar
from core.semantics import lower_witness
from formal import kernel
from tests.p7 import sparse_fixed as sf
from tests.p7.m4_symbolic import encode
from tests.p7.research_matrix import check, save


def dual(model, ms=60000):
    lp = discrete.prepare(lower_witness(encode(model)).instance)
    info, weights = discrete._run(z3, lp, True, perf_counter_ns()+ms*10**6)
    check(weights is not None, "dual "+info["status"])
    count = sum(len(s["rows"]) for s in model["scenarios"])
    check([r["path"] for r in lp.mapping["rows"][:count]] ==
          [f"/constraints/{i}" for i in range(count)], "unexpected mapping")
    values = [scalar("Rat", r, "/dual") for r in weights[:count]]
    d = lcm(*(q.denominator for q in values))
    return dict(d=d, weights=[int(q*d) for q in values], bound=ceil(scalar("Rat",info["objective"],"/lb")))


def theorem(task, name, cert):
    d, z, w = cert["d"], cert["bound"], cert["weights"]
    check(all(type(x) is int for x in [d,z,*w]),"integer data")
    return (f"theorem {name} : ORProof.Transform.Bound (ORProof.FixedMap.norm {task}) ({z}) :=\n"
            f"  ORProof.SymbolicMap.bound {task} {d} ({z}) {w} (by decide) "
            "(by decide +kernel) (by decide +kernel)")


def audit(out, code, names):
    source = "\n".join(code+[f"run_cmd ORProof.audit `{k}" for k in names])+"\n"
    (out/"certificate.lean").write_text(source,encoding="utf8")
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    (out/"audit.log").write_text(log,encoding="utf8")
    return dict(status=status,proof=kernel.digest(source),axioms=axioms,names=names)


def sparse(p, proposal, cert, out, *, witness=None):
    code, names, facts = sf.emit(p, proposal)
    libs = [(sf.box.ROOT/f"library/p7/{k}.lean").read_text(encoding="utf8")
            for k in (*sf.box.LIBS, "SparseFixed")]
    code = ["import ORProof.SymbolicMap", *libs, *code, theorem("fixed","fixedLower",cert)]
    z = cert["bound"]
    code.append(f"""
theorem lowerOriginal (x : Point) (hx : allowed original x) :
    denom original.cost.2 * ({z} : Int) ≤ original.cost.1 * numerator x original.cost.2 := by
  have hd : 0 ≤ denom original.cost.2 := by decide +kernel
  have hs : 0 ≤ original.cost.1 := by decide +kernel
  have scale (v : List Nat) (ok : (ORProof.Semantics.problem fixed).feasible () (pack v)) :
      denom original.cost.2 * ({z} : Int) ≤ original.cost.1 * numerator (vec 1 v) original.cost.2 := by
    rw [originalCostAt]
    exact Int.mul_le_mul_of_nonneg_left (fixedLower _ ok) hd
  by_cases c : numerator x original.cost.2 ≤ numerator z original.cost.2
  · obtain ⟨v, hv, hi, hf, _, eq⟩ := finiteVector ((sameDomain x).mp hx) (.inr c)
    have ok : (ORProof.Semantics.problem fixed).feasible () (pack v) := by
      rw [sameFixed]
      exact (packed checked _ _).mpr ⟨⟨hv.trans (by decide +kernel), hi⟩, hf⟩
    change numerator (vec 1 v) original.cost.2 = numerator x original.cost.2 at eq
    exact Int.le_trans (scale v ok) (Int.mul_le_mul_of_nonneg_left (by rw [eq]; exact Int.le_refl _) hs)
  · exact Int.le_trans (scale chosen chosenFeasible.2)
      (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (Int.lt_of_not_ge c)) hs)
""")
    names += ["fixedLower","lowerOriginal"]
    extra = {}
    if witness is not None:
        value = witness["value"]
        extra["initial"] = facts["scaled_value"]
        facts["scaled_value"] = value
        code.append(f"""def improved : List Nat := {witness['point'][1:]}
theorem improvedAllowed : allowed original (vec 1 improved) :=
  (originalRows improved).mp (by decide +kernel)
theorem improvedCost :
    original.cost.1 * numerator (vec 1 improved) original.cost.2 =
    denom original.cost.2 * ({value} : Int) := by
  rw [originalCostAt]
  exact congrArg (fun x : Int => denom original.cost.2 * x)
    (show ORProof.Semantics.cost fixed (pack improved) = ({value} : Int) by decide +kernel)
theorem improvedInterval :
    ({z} : Int) ≤ {value} ∧ ({value} : Int) ≤ {extra['initial']} := by decide +kernel""")
        names.extend(["improvedAllowed","improvedCost","improvedInterval"])
    return dict(audit(out,code,names),source=facts["source"],scale=p.cost[0],
                lower=z,upper=facts["scaled_value"],scope="all_original_feasible",**extra)


def split_prices(model, cap, limit=12):
    """Explore weakest open leaves first. Keep both subproblems and the parent bound."""
    from copy import deepcopy
    nodes, frontier = [], []
    solves = 0

    def price(task):
        nonlocal solves
        solves += 1
        ir = lower_witness(encode(task))
        lp = discrete.prepare(ir.instance)
        opt,vs,obj,_ = discrete._build(z3,lp.lp,True)
        opt.set(timeout=3000)
        opt.add(obj<=cap)
        check(opt.check()==z3.sat,"missing bounded dual")
        result = opt.model()
        # The verifier independently computes the residual from the original rows.
        count = sum(len(s["rows"]) for s in task["scenarios"])
        ws = [discrete._rational(z3,result.eval(x,model_completion=True)) for x in vs[:count]]
        d = lcm(*(x.denominator for x in ws))
        return dict(weights=[int(x*d) for x in ws],d=d,bound=ceil(discrete._rational(z3,result.eval(obj))))

    def insert(task,cert):
        k = len(nodes)
        nodes.append(cert)
        frontier.append((cert["bound"],k,task))
        return k

    insert(model,price(model))
    for _ in range(limit):
        if not frontier:
            break
        low,index,task = min(frontier)
        if low >= cap:
            break
        frontier.remove((low,index,task))
        choices = []
        for j,var in enumerate(task["variables"]):
            if var["lo"] != var["hi"]:
                children = []
                cut = (var["lo"]+var["hi"])//2
                for key,value in (("hi",cut),("lo",cut+1)):
                    child = deepcopy(task)
                    child["variables"][j][key] = value
                    children.append((child,price(child)))
                bounds = sorted(c["bound"] for _,c in children)
                choices.append((bounds,j,cut,children))
        if not choices:
            break
        _,j,cut,children = max(choices)
        nodes[index].update(column=j,cut=cut,children=[insert(*c) for c in children])
    return dict(nodes=nodes,solves=solves)


def binary(raw, point, value, tree, out):
    from formal import mps
    from core.mps import translate, fingerprint
    header,names = mps.generate(raw,translate(raw),dict(point=point,value=value))
    prior = len(names)
    lines = ["import ORProof.BranchBound",header,"open ORProof.BranchBound ORProof.FixedMap",
             "set_option maxHeartbeats 40000000", "abbrev task0 := projected"]
    nodes = tree["nodes"]
    for i,r in enumerate(nodes):
        if "children" in r:
            for k,left in zip(r["children"],("true","false"),strict=True):
                lines.append(f"def task{k} := child task{i} {r['column']} ({r['cut']}) {left}")
        lines.append(theorem(f"task{i}",f"price{i}",r))
        names.append(f"price{i}")
    proof = {}
    for i in reversed(range(len(nodes))):
        row = nodes[i]
        if "children" not in row:
            proof[i] = row["bound"],f"price{i}"
            continue
        (a,l),(b,r) = (proof[k] for k in row["children"])
        z = max(row["bound"],min(a,b))
        proof[i] = z,f"merged{i}"
        lines.append(f"theorem merged{i} : Transform.Bound (norm task{i}) ({z}) :=\n"
                     f"  ORProof.BranchBound.join task{i} {row['column']} ({row['cut']}) "
                     f"_ _ _ _ (by decide +kernel) price{i} {l} {r} (by decide)")
        names.append(f"merged{i}")
    lower,label = proof[0]
    lines.append(f"theorem globalLower : Transform.Bound (minimum original) ({lower}) := by\n"
                 f"  rw [sameModel]; exact {label}\nrun_cmd ORProof.audit `globalLower")
    extra = names[prior:]
    lines.extend(f"run_cmd ORProof.audit `{k}" for k in extra)
    names.append("globalLower")
    source = "\n".join(lines)+"\n"
    (out/"certificate.lean").write_text(source,encoding="utf8")
    status,axioms,log = kernel.audited_module(kernel.ROOT,source,names)
    (out/"audit.log").write_text(log,encoding="utf8")
    return dict(status=status,proof=kernel.digest(source),axioms=axioms,names=names,
                source=fingerprint(raw),lower=lower,upper=value,scale=1,root=nodes[0]["bound"])


def incidence(raw, out):
    """Count incidences on a projection. The MPS-to-support map remains unproved."""
    from core.mps import fingerprint
    from tests.p7.sparse_rows import read
    import json
    columns, bounds, rows = read(raw)
    check(all(flag and bounds.get(k)==("UP","1") for k,(_,flag) in columns.items()),"binary only")
    costs, = [t for tag,t in rows.values() if tag=="N"]
    directions = {tag for tag,_ in rows.values() if tag!="N"}
    check(directions in ({"L"},{"G"}),"mixed constraints")
    cover = directions=={"G"}
    check(costs[0]==0 and all(costs.get(j)==(1 if cover else -1)
          for j in range(1,len(columns)+1)),"nonuniform objective")
    supports = []
    for tag,t in rows.values():
        if tag=="N":
            continue
        check(t[0]==-1 and all(a==1 for j,a in t.items() if j),"nonunit row")
        supports.append({j-1 for j in t if j})
    used, selected = set(), []
    for i in sorted(range(len(supports)),key=lambda k:len(supports[k])):
        if not cover or not used.intersection(supports[i]):
            selected.append(i)
            used.update(supports[i])
    cols = [[] for _ in columns]
    for i,key in enumerate(selected):
        for j in supports[key]:
            cols[j].append(i)
    n = len(selected)
    width = (max if cover else min)(map(len,cols))
    check(width>0,"zero support")
    lower = (n+width-1)//width if cover else -(n//width)
    save(out/"projection.json",dict(columns=cols,rows=selected))
    code = ["import Lean","import ORProof.Audit",
            (sf.box.ROOT/"library/p7/Incidence.lean").read_text(encoding="utf8"),
            """open ORProof.Incidence Lean
set_option maxRecDepth 16000
set_option maxHeartbeats 40000000
elab "readColumns " raw:str : term => do
  match Json.parse raw.getString >>= (fromJson? (α := Columns)) with
  | .ok cs => return toExpr cs
  | .error msg => throwError "bad columns: {msg}"
"""]
    parts = []
    for i in range(0,len(cols),64):
        part = f"block{i}"
        literal = json.dumps(json.dumps(cols[i:i+64],separators=(",",":")))
        code.append(f"def {part} : Columns := readColumns {literal}")
        parts.append(part)
    code.extend(["def cols : Columns := ["+",".join(parts)+"].flatten",
                 f"theorem countColumns : cols.length = {len(cols)} := by decide +kernel"])
    if cover:
        code.append(f"""theorem estimate (p : Columns) (sub : p ⊆ cols) (hit : List.range {n} ⊆ p.flatten) :
    {lower} ≤ p.length := by
  have h := cover cols {n} {width} (by decide +kernel) p sub hit
  omega""")
    else:
        code.append(f"""theorem estimate (p : Columns) (sub : p ⊆ cols) (disjoint : p.flatten.Nodup)
    (inside : p.flatten ⊆ List.range {n}) : ({lower} : Int) ≤ -(p.length : Int) := by
  have h := pack cols {n} {width} (by decide +kernel) p sub disjoint inside
  omega""")
    names = ["ORProof.Incidence.size","ORProof.Incidence.cover","ORProof.Incidence.pack",
             "countColumns","estimate"]
    return dict(audit(out,code,names),source=fingerprint(raw),columns=len(cols),rows=len(supports),
                retained=n,width=width,lower=lower,scope="incidence_projection_only")
