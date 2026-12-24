"""Emit concrete execution obligations from a restricted typed CFG, never source strings."""
from core.math import Vector
from tests.p7.m415_inline import flatten
from tests.p7.research_matrix import check


def machine(program):
    proc = flatten(program)
    slots = {k:f"v{i}" for i,(k,kind,_) in enumerate(proc.layout)}
    inputs = {k:k for k in ("n","loaded","hits","gaps","costs")}
    heads = {i:f"rank{i}" for i,b in enumerate(proc.blocks) if b.op == "while"}
    check(heads, "expected a loop")
    args = [*heads.values(), *slots.values()]
    types = ["Int"]*len(heads)
    for _,kind,_ in proc.layout:
        scalar = kind.element if isinstance(kind,Vector) else kind
        check(kind=="Bool" or scalar in ("Int","Nat"),"integer state required")
        types.append("Bool" if kind=="Bool" else "List Int" if isinstance(kind,Vector) else "Int")
    code = ["def drive (n loaded : Int) (hits gaps costs : List Int) : Nat → Nat → "
            + "".join(t+" → " for t in types) + "Option Int", "  | 0, _, " + ", ".join("_" for _ in args) + " => none",
            "  | fuel+1, pc, " + ", ".join(args) + " => match pc with"]
    for pc, b in enumerate(proc.blocks):
        checks = []
        env = {**inputs, **slots}

        def expr(t):
            if t.op == "literal" and type(t.value) is bool:
                return str(t.value).lower()
            if t.op == "literal" and type(t.value) is int:
                return f"({t.value} : Int)"
            if t.op == "global":
                return env[t.value]
            if t.op == "at":
                a, i = map(expr, t.args)
                checks.append(f"0 ≤ {i} ∧ {i} < Int.ofNat {a}.length")
                return f"({a}.getD {i}.toNat 0)"
            if t.op in ("and","or"):
                left = expr(t.args[0])
                start = len(checks)
                right = expr(t.args[1])
                active = "true" if t.op=="and" else "false"
                for j in range(start,len(checks)):
                    checks[j] = f"({left} = {active} → ({checks[j]}))"
                sign = "&&" if t.op=="and" else "||"
                return f"({left} {sign} {right})"
            signs = {"+":"+", "-":"-", "*":"*", "<":"<", "<=":"≤", "==":"="}
            check(t.op in signs, "unsupported expression "+t.op)
            sign = signs[t.op]
            x, y = map(expr, t.args)
            term = f"({x} {sign} {y})"
            return f"(decide {term})" if t.kind=="Bool" else term

        def go(target, rank=None, writes=None):
            ranks = " ".join(rank if i == pc and rank else v for i,v in heads.items())
            values = " ".join((writes or {}).get(k,v) for k,v in slots.items())
            return f"drive n loaded hits gaps costs fuel {target} {ranks} {values}"

        if b.op in ("let","state"):
            slot, t, size = b.args
            value = expr(t)
            if size is not None:
                extent = expr(size)
                checks.append(f"0 ≤ {extent}")
                value = f"(List.replicate {extent}.toNat {value})"
            body = go(b.next, writes={slot:value})
        elif b.op == "update":
            # Read every address and RHS in the old environment, then commit.
            writes,indices = {},{}
            for slot,index,t in b.args:
                value = expr(t)
                if index is not None:
                    i = expr(index)
                    checks.append(f"0 ≤ {i} ∧ {i} < Int.ofNat {slots[slot]}.length")
                    for previous in indices.setdefault(slot,[]):
                        checks.append(f"{previous} ≠ {i}")
                    indices[slot].append(i)
                    base = writes.get(slot,slots[slot])
                    value = f"({base}.set {i}.toNat {value})"
                writes[slot] = value
            body = go(b.next,writes=writes)
        elif b.op=="assert":
            checks.append(expr(b.args[0]))
            body = go(b.next)
        elif b.op in ("if", "while"):
            rank = None
            if b.op == "while":
                prev = heads[pc]
                rank = expr(b.args[2])
                checks.extend(expr(t) for t in b.args[1])
                checks.append(f"0 ≤ {rank} ∧ ({prev} < 0 ∨ {rank} < {prev})")
            otherwise = go(b.alternate, "(-1)" if b.op == "while" else None)
            body = f"if {expr(b.args[0])} then {go(b.next, rank)} else {otherwise}"
        elif b.op == "return":
            body = "some "+expr(b.args[0][1])
        else:
            raise ValueError("unsupported control block "+b.op)
        if checks:
            body = "if "+" ∧ ".join(checks)+" then ("+body+") else none"
        code.append(f"    | {pc} => {body}")
    return code+["    | _ => none"]


def execution(program, calls):
    lines = machine(program)
    names = []
    proc = flatten(program)
    for i, call in enumerate(calls):
        data = call["data"]
        args = " ".join(str(data[k]) for k in ("n","loaded","hits","gaps","costs"))
        fuel = len(call["record"]["trace"])
        if len(program.procedures)>1:
            # A call expands to parameter bindings, contracts and recursive rank checks.
            fuel *= max(1+len(p.params)+len(p.requires)+len(p.ensures)+2
                        for p in program.procedures[1:])
        name = f"transition{i}"
        names.append(name)
        lines.append(f"theorem {name} : drive {args} {fuel} {proc.entry}"
                     + " (-1)"*sum(b.op == "while" for b in proc.blocks)
                     + "".join(" []" if isinstance(t,Vector) else " false" if t=="Bool" else " 0" for _,t,_ in proc.layout)+f" = some {call['move']} := by decide +kernel")
    lines.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(lines)+"\n", names


def link(host, model, history, calls):
    """Relate actual feedback and chosen actions to source points and scenario indices."""
    lines = ["""def excess (x : Point) (r : Row) : Int :=
  let a := dot r.coefficients x
  max 0 (if r.sense == "ge" then r.rhs - a else a - r.rhs)
def signals (pairs : List (Point × List Row)) : List Int × List Int × List Int :=
  let errors := pairs.map fun (x, rs) => rs.map (excess x)
  (errors.map (fun ds => Int.ofNat (ds.filter (· > 0)).length),
   errors.map List.sum, pairs.map (fun (x, _) => cost """+host+""" x))"""]
    names = []
    indices = {s["name"]:j for j,s in enumerate(model["scenarios"])}
    scan = calls[-1]["data"]["loaded"] == 1
    check(len(calls) == len(history)+int(scan), "feedback length")
    for i, call in enumerate(calls):
        d = call["data"]
        if scan and i == len(history):
            from itertools import product
            axes = [range(v["lo"],v["hi"]+1) for v in model["variables"]]
            points = list(map(list, product(*axes)))
            pairs = f"({points} : List Point).map (fun x => (x, {host}.scenarios.flatMap Scenario.rows))"
            goal = f"({points} : List Point)[{call['move']-2}]? = some {history[-1]['point']}"
            n, loaded = len(points), 1
        else:
            point = history[i]["point"]
            if scan and i == len(history)-1:
                point = call["query"]
                expected = 1
            elif i+1 < len(history):
                expected = indices[history[i+1]["active"][0]]+2
            else:
                expected = 0
            goal = f"({call['move']} : Nat) = {expected}"
            pairs = f"{host}.scenarios.map (fun s => ({point}, s.rows))"
            n, loaded = len(indices), 0
        name = f"feedback{i}"
        names.append(name)
        lines.append(f"theorem {name} : {goal} ∧ ({d['n']}, {d['loaded']}) = ({n}, {loaded}) ∧ "
                     f"signals ({pairs}) = ({d['hits']}, {d['gaps']}, {d['costs']}) := by decide +kernel")
    lines.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(lines)+"\n", names


def wide_cuts(model, history):
    names, lines = [], []
    indices = {s["name"]:i for i,s in enumerate(model["scenarios"])}
    for i, (old, new) in enumerate(zip(history, history[1:])):
        check(new["active"][1:] == old["active"], "invalid revision")
        active = ", ".join(f"host0.scenarios[{indices[k]}]" for k in old["active"])
        added = indices[new["active"][0]]
        names.extend([f"cut{i}", f"progress{i}"])
        lines.extend([f"def a{i} : Separation.Active := [{active}]",
                      f"def s{i} : Scenario := host0.scenarios[{added}]",
                      f"theorem cut{i} : Separation.Cut host0 a{i} "
                      f"(some ({old['point']}, ({old['cost']} : Int))) s{i} := by",
                      "  unfold Separation.Cut; decide +kernel",
                      f"theorem progress{i} : Separation.missing (s{i} :: a{i}) host0.scenarios <",
                      f"    Separation.missing a{i} host0.scenarios :=",
                      f"  Separation.decrease _ _ _ cut{i}.2.1 cut{i}.1"])
    lines.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(lines)+"\n", names
