"""Independent finite M1 checks. No compiler, interpreter or generated proof imports."""
from collections import Counter
from hashlib import sha256
from io import BytesIO
from itertools import product
import json
from zipfile import ZipFile

from .candidate import EVIDENCE
from .replay import TASKS

ARCHIVE = "456a2fc61cd5f1d8aa50705016c8a53057a61adc64498000cb83b955e1c55404"


def require(ok, where):
    if not ok:
        raise ValueError("M1 evidence mismatch: "+where)


def identity(kind, obj):
    data = json.dumps(["orproof.math.v1", kind, obj], sort_keys=True, separators=(",", ":"), allow_nan=False)
    return sha256(data.encode("ascii")).hexdigest()


def read_bundle():
    return pinned_bundle(EVIDENCE/"tasks.zip", ARCHIVE)


def pinned_bundle(path, pin):
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == pin, "task bundle")
    with ZipFile(BytesIO(raw)) as archive:
        expected = [n+s+".json" for n in TASKS for s in ("","-index","-run","-replay")]+["transfer.json"]
        require(sorted(archive.namelist()) == sorted(expected), "task inventory")
        return {p[:-5]: json.loads(archive.read(p)) for p in expected}


def inputs(root, name):
    spec = json.loads((root/"examples/tasks"/(name+".json")).read_bytes())
    data = {}
    for key, ref in spec["imports"].items():
        raw = (root/ref["path"]).read_bytes().replace(b"\r\n", b"\n")
        require(sha256(raw).hexdigest() == ref["sha256"], name+"/"+key)
        if key in ("problem", "instance", "contract"):
            data[key] = json.loads(raw)
    return spec, data


def linkage(root, rows, name, spec):
    idx, row, live, cold = (rows[name+s] for s in ("-index", "", "-run", "-replay"))
    end, proof, execution = row["compiled"], row["proof"], row["execution"]
    require(row["schema"] == "orproof.task-report.v1" and
            identity(row["schema"], row) == live["digest"] == cold["digest"], name+"/digest")
    require(live["status"] == "recorded" and cold["status"] == "replayed" and
            dict(live, status="replayed", local_work=cold["local_work"]) == cold, name+"/replay")
    require(live["proof"] == proof and live["output"] == execution["output"] and
            live["execution"] == execution["status"] and live["exit"] == execution["exit"] and
            live["task"] == proof["task"] == end["task_ref"] == idx["task_ref"] and
            live["revision"] == proof["revision"] == end["revision_ref"], name+"/binding")
    for entry in (idx, end):
        trust = entry["trust_manifest"]
        require(set(spec["imports"]) == {"problem","instance","contract","analysis","program","library"}
                and entry["source_refs"] == spec["imports"] and trust["decoding"] == trust["typing"] == "python"
                and trust["execution"] == "interpreter" and trust["unit_check"] ==
                ("source_schema_and_projection" if spec["transforms"] else "typed_terms"), name+"/sources")
        goals = entry["goal_refs"]
        require(entry["schema"] == "orproof.compiled-revision.v1" and goals and
                [g["id"] for g in entry["goals"]] == goals and
                all({"module", "path"} <= entry["origin_map"].get(g, {}).keys() for g in goals) and
                {k:v["anchor"] for k,v in entry["editable_nodes"].items()} ==
                {e["name"]:e["path"] for e in spec["editable"]}, name+"/origins")
        require(entry["dependencies"] and
                trust["publication"] == "withheld" and trust["program_theorem"] == "open"
                and proof["family"] == live["family"] == "open", name+"/scope")
    work, replay = live["local_work"], cold["local_work"]
    edited = name in ("schedule", "pack")
    if edited:
        changes = json.loads((root/"examples/tasks"/(name+"-changes.json")).read_bytes())
        require(row["changes"] == changes and len(row["history"]) == len(changes) == 1, name+"/edit")
        step = row["history"][0]
        before, after = set(idx["goal_refs"]), set(end["goal_refs"])
        require(step["invalidated"] == sorted(before-after) and step["introduced"] == sorted(after-before)
                and step["unchanged"] == sorted(before & after) and step["dependencies"]
                and sorted(work[-1]["reused"]) == step["local"]["reusable"]
                and sorted(work[-1]["rechecked"]) == [g["site"] for g in step["local"]["changed"]]
                and step["parent"] == idx["revision_ref"] != end["revision_ref"] == step["revision"]
                and step["invalidated"] and step["local"]["changed"] and len(work) == 2
                and work[1]["reused"] and work[1]["rechecked"], name+"/impact")
    else:
        require(idx == end and not row["changes"] and not row["history"], name+"/unmodified")
    require(len(work) == len(replay), name+"/steps")
    for i, (a,b) in enumerate(zip(work,replay)):
        require(not a["cold"] and b["cold"] and not b["reused"] and
                a["revision"] == b["revision"] == (idx if i == 0 else end)["revision_ref"] and
                Counter(a["reused"]+a["rechecked"]) == Counter(b["rechecked"]), name+"/local")
    return dict(digest=live["digest"], status=proof["status"], scope=proof["scope"],
                goals=len(end["goal_refs"]), origins=len(end["origin_map"]), trust=end["trust_manifest"],
                reused=sum(len(a["reused"]) for a in work), rechecked=sum(len(a["rechecked"]) for a in work))


def vectors(spec, src, row, name):
    data, proof = src["instance"], row["proof"]
    schedule = name.startswith("schedule")
    bits = tuple(proof["point"]["m" if schedule else "x"])
    require(len(bits) == data["n"] and all(type(b) is int and b in (0,1) for b in bits), name+"/bits")
    universe = list(product(range(2), repeat=data["n"]))
    if schedule:
        def value(x):
            return max(sum(t for t,m in zip(data["p"],x) if m == j) for j in range(2))
        optimum = min(map(value, universe))
        reference = max(data["p"])
        if name == "schedule":
            reference = max(reference,(sum(data["p"])+1)//2)
        passed = 3*value(bits) <= 4*reference
    else:
        def value(x):
            return sum(v*b for v,b in zip(data["v"],x))
        def feasible(x):
            return sum(w*b for w,b in zip(data["w"],x)) <= data["capacity"]
        require(feasible(bits), name+"/capacity")
        reference = optimum = max(value(x) for x in universe if feasible(x))
        passed = value(bits) == optimum
    source = proof["source_check"]
    require(source["inputs"] == {k:spec["imports"][k]["sha256"] for k in src} and
            [source[k] for k in ("syntax","semantics","exit")] == ["sourceIdentity","sourceMeaning","sourceExit"]
            and proof["translation"] == "lean_vector_instance" and proof["scope"] == "instance_decision"
            and all(proof[key] == row["compiled"][key+"_ref"]
                    for key in ("instance","subject","contract","reference")), name+"/source")
    require(proof["point"] == row["execution"]["output"]["point"] and
            proof["direction"] == ("minimize" if schedule else "maximize") and
            proof["checked_points"] == len(universe) and proof["objective"] == {"rat":[value(bits),1]}
            and proof["benchmark"] == {"rat":[reference,1]} and proof["optimum"] == {"rat":[optimum,1]}
            and proof["status"] == ("proved" if passed else "refuted") and
            passed == (name != "schedule-longest"), name+"/guarantee")
    return dict(points=len(universe), value=value(bits), reference=reference, optimum=optimum)


def allocation(spec, src, row, name):
    model, data = src["problem"], src["instance"]
    transform, = spec["transforms"]
    base = data["scenarios"][transform["base"]]
    # BR05 caps what may be requested. Only approved capacity can be used.
    require(transform["purpose"] == "common_feasibility" and base["authorization"] == "synthetic"
            and base["capacity"][2:] == [0,0], name+"/purchase_authorization")
    rules = {role:dict(key=k, revision=data["rules"][k]["revision"],
                      digest=identity("rule",dict(key=k, **data["rules"][k]))) for role,k in data["roles"].items()}
    clauses = row["compiled"]["projection"]["clauses"]
    require(set(clauses) == {s["name"]+"/"+role for s in transform["scenarios"] for role in rules}
            and all(k.split("/")[1] == c["role"] for k,c in clauses.items()), name+"/coverage")
    require(transform["rules"] == rules and transform["revision"] == data["revision"] and
            model["unit"] == data["units"]["capacity"] == data["units"]["demand"] == "piece"
            and set(spec["units"]["decisions"].values()) == {"piece"} and model["quantifier"] == "fixed_all"
            and model["coverage"] == "complete", name+"/rules")
    # Enumerate four actual buckets per order, independently of the projected two-period formulation.
    options = [[v for v in product(range(q+1), repeat=4) if sum(v)==q] for q in data["demand"]]
    plans = list(product(*options))
    common, individual = set(plans), {}
    projected = {s["name"]:s["rows"] for s in model["scenarios"]}
    for scenario in transform["scenarios"]:
        label = scenario["name"]
        capacity = scenario["capacity"]+base["capacity"][2:]
        feasible = {x for x in plans if all(sum(col)<=cap for col,cap in zip(zip(*x),capacity))
                    and all(q >= data["locked"][i][j] and (not q or shift <= data["deadlines"][i])
                            for i, alloc in enumerate(x) for j,(q,shift) in enumerate(zip(alloc,data["shifts"])))}
        individual[label] = len(feasible)
        common &= feasible
        def holds(point, rule):
            v = sum(a*b for a,b in zip(rule["coefficients"], point))
            return {"le":v<=rule["rhs"], "ge":v>=rule["rhs"]}[rule["sense"]]
        points = {p for p in product(*(range(q+1) for q in data["demand"]))
                  if all(holds(p,r) for r in projected[label])}
        require(points == {tuple(v[0] for v in x) for x in feasible}, name+"/projection/"+label)
    proof, summary = row["proof"], row["execution"]["projection"]
    original = proof["original"]
    require(set(individual) == set(projected) and len(common) == (0 if name=="periods-ab" else 1)
            and summary["individual"] == individual and summary["checked"] == len(plans)
            and summary["common"] == len(common), name+"/domain")
    decision = [q for allocation in next(iter(common)) for q in allocation] if common else None
    point = dict(zip(data["orders"],decision[::4])) if common else None
    require(original["decision"] == summary["decision"] == decision and
            original["point"] == proof["point"] == point and
            original["conclusion"] == ("common_witness" if common else "no_common_decision") and
            original["quantifier"] == summary["quantifier"] == "exists_fixed_forall" and
            original["exit"] == "originalExit" and proof["source_relation"] == "lean_exact_projection"
            and proof["scope"] == "original_common_feasibility" and proof["status"] == original["status"] == "proved"
            and proof["publication"] == summary["publication"] == "withheld"
            and proof["business_optimality"] == "open", name+"/original")
    return dict(points=len(plans), individual=individual, common=len(common), rules=sorted(rules))


def verify_tasks(root, rows):
    result = {}
    for name in TASKS:
        spec, data = inputs(root, name)
        entry = linkage(root, rows, name, spec)
        checker = allocation if name.startswith("periods") else vectors
        entry.update(checker(spec, data, rows[name], name))
        result[name] = entry
    original, changed = rows["schedule-index"], rows["schedule-longest-index"]
    require(original["program_ref"] == changed["program_ref"] and
            original["contract_ref"] != changed["contract_ref"] and
            rows["schedule"]["history"][0]["prior_exit"]["point"] == rows["schedule-longest"]["proof"]["point"],
            "B01 paired control")
    transfer = rows["transfer"]
    mapping = json.loads((root/"examples/tasks/columns.json").read_bytes())
    order = mapping["order"]
    a,b = [inputs(root,n)[1]["instance"] for n in ("pack","pack-swapped")]
    x = rows["pack"]["history"][0]["prior_exit"]["point"]["x"]
    require(transfer["source"] == rows["pack-index"]["revision_ref"] and
            transfer["target"] == rows["pack-swapped-index"]["revision_ref"] and
            transfer["mapping"] == mapping and sorted(order) == list(range(len(x))) and
            all([a[k][i] for i in order] == b[k] for k in ("w","v")) and
            transfer["point"] == rows["pack-swapped"]["proof"]["point"] == {"x":[x[i] for i in order]} and
            sum(w*z for w,z in zip(b["w"],x)) > b["capacity"] and transfer["unchanged_feasible"] is False,
            "B02 paired control")
    return result
