"""Pilot translator for goal-directed sparse linear proof obligations.

The caller supplies a model and goal separately from the proposed forms,
point and witnesses. Only Lean establishes any inequalities or feasibility.
"""
import json
from pathlib import Path
import re
from time import perf_counter

from formal import kernel
from orproof import packed, packing, sparse_bytes
from orproof.packing_search import encoded, write

CHECK = "(by decide +kernel)"


def number(n, natural=False):
    if type(n) is not int or (natural and n < 0):
        raise ValueError("expected natural number" if natural else "expected integer")
    return n


def pairs(items, natural=False):
    if type(items) is not list or any(type(p) is not list or len(p)!=2 for p in items):
        raise ValueError("expected a list of index/value pairs")
    return [(number(j, True), number(a, natural)) for j,a in items]


def fields(d, names):
    if type(d) is not dict or set(d) != set(names):
        raise ValueError("expected fields "+", ".join(names))


def library():
    return sparse_bytes.library()+"".join((packed.LIB/f"{name}.lean").read_text(encoding="utf8")
                                         for name in ("SparseNeighborhood","SparsePricing"))


def protocol():
    return dict(generator=packing.digest(Path(__file__).read_bytes().replace(b"\r\n",b"\n")),
                library=kernel.digest(library()))


def statement(raw, goal, program):
    """Generate the obligation graph before receiving any proof witnesses."""
    fields(goal,["model","kind","value"])
    if goal["model"] != packing.digest(raw):
        raise ValueError("different source model")
    kind = goal["kind"]
    if kind not in ("upper","lower","optimal"):
        raise ValueError("unsupported guarantee")
    value = number(goal["value"])
    exchange = isinstance(program,dict) and "exchange" in program
    fields(program,["point","parts","exchange"] if exchange else ["point","parts"])
    if type(program["parts"]) is not list:
        raise ValueError("expected a sequence of linear forms")
    rows = []
    consumed = set()
    for i,part in enumerate(program["parts"]):
        split = isinstance(part,dict) and "split" in part
        reuse = isinstance(part,dict) and "uses" in part
        fields(part,["form","bound"]+(["split"] if split else [])+(["uses"] if reuse else []))
        uses = part.get("uses",[])
        if (type(uses) is not list or any(type(j) is not int or not 0<=j<i for j in uses)
                or len(set(uses))!=len(uses)):
            raise ValueError(f"part{i} requires distinct earlier part indices")
        consumed.update(uses)
        rows.append((pairs(part["form"]),number(part["bound"]),
                     pairs(part["split"]) if split else None,uses))
    point = program["point"]
    if type(point) is not list:
        raise ValueError("expected a point vector")
    for v in point:
        number(v)
    goals = [dict(name="mapping",depends=[],claim="decode bytesIn = .ok inputModel")]
    required = ["mapping"]
    edits = []
    if exchange:
        if kind=="lower":
            raise ValueError("a restricted edit cannot establish a global lower bound")
        edit = program["exchange"]
        fields(edit,["free","old","local","before"])
        for key in ("free","old","local"):
            if type(edit[key]) is not list:
                raise ValueError("expected vector")
            for v in edit[key]:
                number(v,key=="free")
        old,free,ys = edit["old"],edit["free"],edit["local"]
        before = number(edit["before"])
        edits = [
            ("columnMap",f"correctMap MODEL.names.length {free} {old} {ys}"),
            ("improvement",f"Exchange MODEL {free} (vec {old}) (vec {ys}) ({before}) ({value})"),
            ("restoration",f"ORProof.Neighborhood.values MODEL.names.length "
             f"(ORProof.Neighborhood.lift (routeOf {free}) (vec {old}) (vec {ys})) = {point}")]
        for name,claim in edits:
            goals.append(dict(name=name,depends=["mapping"],claim=claim.replace("MODEL","inputModel")))
            required.append(name)
    if kind in ("upper","optimal"):
        goals.append(dict(name="candidate",depends=["mapping"],
                          claim=f"primal inputModel {point} ({value}) = true"))
        required.append("candidate")
    if kind in ("lower","optimal"):
        for i,(form,b,guard,uses) in enumerate(rows):
            name = f"part{i}"
            # Only a proved global Lower can be reused. Neither child of a
            # conditional is a permissible reference until both are covered.
            sources = ["mapping",*[f"part{j}" for j in uses]]
            deps = sources
            if guard is not None:
                deps = [name+"Left",name+"Right"]
                for branch,g in zip(deps,[str(guard),f"(opposite {guard})"],strict=True):
                    goals.append(dict(name=branch,depends=sources.copy(),rule="conditional",
                                      claim=f"Conditional inputModel {g} {form} ({b})"))
            goals.append(dict(name=name,depends=deps,rule="cover" if guard is not None else "combine",
                              claim=f"Lower inputModel {form} ({b})"))
        roots = [f"part{i}" for i in range(len(rows)) if i not in consumed]
        goals.append(dict(name="globalBound",depends=["mapping",*roots],
                          claim=f"Lower inputModel inputModel.objective ({value})"))
        required.append("globalBound")
    conclusion = ["decode bytesIn = .ok original"]
    conclusion.extend(claim.replace("MODEL","original") for _,claim in edits)
    if "candidate" in required:
        conclusion.extend([f"Feasible original (point {point})",
                           f"dot (point {point}) original.objective = ({value})"])
    if "globalBound" in required:
        conclusion.append(f"Lower original original.objective ({value})")
    goals.append(dict(name="resultFromBytes",depends=required,claim="∃ original, "+" ∧ ".join(conclusion)))
    return goals


def generate(raw, goal, program, witnesses):
    goals = statement(raw,goal,program)
    allowed = {g["name"] for g in goals if g.get("rule") in ("conditional","combine")
               or g["name"]=="globalBound"}
    if type(witnesses) is not dict or not set(witnesses) <= allowed:
        raise ValueError("unexpected proof witness")
    missing = [g["name"] for g in goals if g["name"] in allowed and g["name"] not in witnesses]
    if missing:
        return goals,missing,None,{}
    if any(c not in (10,13) and not 32 <= c <= 126 for c in raw):
        raise ValueError("expected ASCII MPS")
    source = library()+f"""
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
open ORProof.SparseDual ORProof.SparseBytes ORProof.SparsePricing ORProof.Neighborhood
def bytesIn : List Nat := {list(raw)}
noncomputable def inputModel : Model := readSparse {json.dumps(raw.decode("ascii"))}
"""
    lines = {}
    for g in goals:
        name = g["name"]
        if name=="mapping":
            proof = "checkedEq _ _ "+CHECK
        elif name in ("candidate","columnMap","restoration"):
            proof = CHECK
        elif name=="improvement":
            proof = "ORProof.Neighborhood.exchange _ _ _ _ _ _ "+" ".join([CHECK]*5)
        elif g.get("rule")=="cover":
            proof = f"ORProof.SparsePricing.cover {CHECK} {name}Left {name}Right"
        elif name=="resultFromBytes":
            args = ["inputModel","mapping"]
            if "columnMap" in g["depends"]:
                args.extend(["columnMap","improvement","restoration"])
            if "candidate" in g["depends"]:
                args.extend(["(recover candidate).1","(recover candidate).2"])
            if "globalBound" in g["depends"]:
                args.append("globalBound")
            proof = "⟨"+",".join(args)+"⟩"
        else:
            w = witnesses[name]
            branch = g.get("rule")=="conditional"
            fields(w,["rows","scale","numerator","weights"]+(["multiplier"] if branch else []))
            ids = pairs(w["rows"],True)
            k = number(w["scale"])
            num = number(w["numerator"])
            deps = g["depends"][1:]
            if type(w["weights"]) is not list or len(w["weights"])!=len(deps):
                raise ValueError("supply one weight per dependency")
            src = f"(ORProof.SparsePricing.source inputModel {ids} {CHECK})"
            for dep,v in reversed(list(zip(deps,w["weights"],strict=True))):
                if number(v,True)==0:
                    raise ValueError("unused dependence")
                src = f"(includeBound {v} {dep} {src})"
            if branch:
                op = f"ORProof.SparsePricing.conditional _ _ ({k}) ({num}) _ {number(w['multiplier'],True)}"
            else:
                op = f"combine _ ({k}) ({num}) _"
            proof = f"{op} {src} {CHECK} {CHECK} {CHECK}"
        line = source.count("\n")+1
        source += f"theorem {name} : {g['claim']} :=\n  {proof}\n"
        lines[line] = lines[line+1] = name
    source += "".join(f"run_cmd ORProof.audit `{g['name']}\n" for g in goals)
    return goals,[],source,lines


def audit(raw,goal,program,witnesses,out,*,parent=None):
    out = Path(out)
    out.mkdir(parents=True,exist_ok=False)
    start = perf_counter()
    request = dict(goal=goal,program=program,witnesses=witnesses,parent=parent,protocol=protocol())
    write(out/"input.mps",raw)
    write(out/"request.json",encoded(request))
    goals,missing,src,lines = generate(raw,goal,program,witnesses)
    report = dict(scope="sparse_integer_instance",goal=goal,obligations=goals,parent=parent,
                  request=packing.digest(encoded(request)),missing=missing,status="open",
                  program_correspondence="open")
    if src is not None:
        write(out/"Generated.lean",src.encode())
        version = kernel.build(kernel.ROOT)
        built = kernel.lake(kernel.ROOT,"build","ORProof.Mps")
        if built.returncode:
            raise RuntimeError(built.stdout[-1000:])
        names = [g["name"] for g in goals]
        status,ax,log = kernel.audited_module(kernel.ROOT,src,names)
        write(out/"audit.log",log.encode())
        report.update(status=status,kernel_status=status,source=kernel.digest(src),toolchain=version)
        if status=="accepted":
            report.update(axioms=ax)
        else:
            err = re.search(r"Replay\.lean:(\d+):\d+: error: ([^\n]*)",log)
            if err:
                report.update(first_failure=lines.get(int(err[1]),"translation"),diagnostic=err[2])
                if (report["first_failure"]!="translation" and
                        err[2]=="tactic 'decide' proved that the proposition" and
                        re.match(r"\n(?:  [^\n]*\n)+is false\r?\n",log[err.end():])):
                    report["status"] = "invalid_witness"
    for i,item in enumerate(goals):
        name = item["name"]
        if report["status"]=="accepted":
            state = "accepted"
        elif name in missing:
            state = "missing"
        elif name==report.get("first_failure"):
            state = report["status"]
        else:
            state = "unverified"
        item.update(index=i,status=state,revision=report["request"],model=goal["model"])
        if name in witnesses:
            item["witness"] = packing.digest(encoded(witnesses[name]))
    report["seconds"] = perf_counter()-start
    write(out/"report.json",encoded(report))
    return report


def replay(path,out,expected_request):
    """Rebuild from pinned inputs, ignoring delivered Lean and receipts."""
    path = Path(path)
    payload = (path/"request.json").read_bytes()
    if packing.digest(payload) != expected_request:
        raise ValueError("different revision")
    request = json.loads(payload,object_pairs_hook=packing.unique)
    fields(request,["goal","program","witnesses","parent","protocol"])
    if request.pop("protocol") != protocol():
        raise ValueError("generator or proof library changed")
    return audit((path/"input.mps").read_bytes(),out=out,**request)
