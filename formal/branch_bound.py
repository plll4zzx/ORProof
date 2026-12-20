"""Proof replay for goal-directed branch edits. Solver calls only propose multipliers."""
from time import perf_counter_ns

from core.math import Diagnostic, identity
from core.mps import fingerprint
from core.synthesis.branch_bound import explore, validate, ensure
from core.transforms.symbolic import endpoints, check
from formal import kernel, symbolic_map
from formal.branch_cache import IMPORTS, Session
from formal.semantics import _literal


def generate(raw, src, dst, recipe, proposal, root, request, tree, *, parts=None, rule="bound.v1"):
    base, names = symbolic_map.generate(raw, src, dst, recipe, proposal, root, parts=parts)
    lines = ["import ORProof.BranchBound", base, "open ORProof.BranchBound"]
    extra = ["ORProof.BranchBound."+n for n in ("cover", "join", "threshold", "meet")]
    ensure(rule in ("bound.v1", "ceiling.v2"), "/rule", "supported row certificate rule", rule)
    begin, audit = len(lines), len(extra)
    if parts is not None:
        parts.append(("rules", (), "", extra.copy()))

    def emit(key, *deps):
        nonlocal begin, audit
        if parts is not None:
            parts.append((key, tuple(dict.fromkeys(deps)), "\n".join(lines[begin:]), extra[audit:]))
        begin, audit = len(lines), len(extra)

    def lemma(name, claim, proof="by decide +kernel"):
        extra.append(name)
        lines.append(f"theorem {name} : {claim} := {proof}")

    goal = request["goal"]["value"]
    need = tree["normalized_need"]
    target = tree["required_target"]["value"]
    for model, kind in (("original", request["goal"]["kind"]), ("dest", tree["required_target"]["kind"])):
        direction = {"lower": "minimize", "upper": "maximize"}[kind]
        lemma(model+"Sense", f"{model}.direction = {_literal(direction)}")
    lemma("thresholdLink", f"∀ v, oriented original.direction ({goal}) ≤ convert plan v ↔ ({need} : Int) ≤ v",
          f"BranchBound.threshold plan (oriented original.direction ({goal})) ({need}) "
          "(by decide +kernel) (by decide +kernel) (by decide +kernel)")
    lemma("targetUnits", f"oriented dest.direction ({target}) = ({need} : Int)")
    emit("threshold", "model", "rules")
    tasks, facts, branches = {"": "dest"}, {"": "targetNormalized"}, {}
    evidence = {"": "root"}
    boxes = {"": "model"}
    for j, step in enumerate(tree["steps"]):
        path = step["action"]["path"]
        axis, cut = step["axis"], step["action"]["cut"]
        parent = tasks[path]
        args = f"{parent} {axis} ({cut})"
        lemma(f"legal{j}", f"legal {args} = true")
        label = _literal(step["action"]["variable"])
        lemma(f"axis{j}", f"({parent}.variables.map Semantics.Variable.name)[{axis}]? = some {label}")
        emit("cut/"+path, boxes[path], "rules")
        for tag, part in zip("LR", step["children"]):
            child, name = path+tag, "sub"+path+tag
            tasks[child] = name
            left = "true" if tag == "L" else "false"
            lines.append(f"def {name} : Task := child {args} {left}")
            lo, hi = part["interval"]
            lemma(name+"Box", f"{name}.variables[{axis}]? = some ⟨{label}, ({lo}), ({hi})⟩")
            boxes[child] = "box/"+child
            emit(boxes[child], boxes[path], "cut/"+path)
            cert = part["certificate"]
            d, z, w = cert["denominator"], cert["normalized"], cert["weights"]
            lemma(name+"Value", f"residual {name} {d} {w} = ({cert['residual']} : Int)")
            if rule == "ceiling.v2":
                lemma(name+"Rounded", f"residual {name} {d} {w} ≤ {d} * ({z} : Int)",
                      f"by rw [{name}Value]; decide +kernel")
            facts[child] = name+"Bound"
            lemma(facts[child], f"Transform.Bound (norm {name}) ({z} : Int)",
                  f"SymbolicMap.bound {name} {d} ({z}) {w} (by decide +kernel) (by decide +kernel) "
                  f"(by rw [{name}Value]; decide +kernel)")
            evidence[child] = "leaf/"+child
            emit(evidence[child], boxes[child])
        branches[path] = j
        for i, update in enumerate(step["updates"]):
            key = update["path"]
            name = f"merged{j}_{i}"
            idx = branches[key]
            split = tree["steps"][idx]
            a, k = split["axis"], split["action"]["cut"]
            z = update["normalized"]
            values = " ".join(f"({update[n]})" for n in ("previous", "left", "right", "normalized"))
            lemma(name, f"Transform.Bound (norm {tasks[key]}) ({z} : Int)",
                  f"BranchBound.join {tasks[key]} {a} ({k}) {values} legal{idx} "
                  f"{facts[key]} {facts[key+'L']} {facts[key+'R']} (by decide +kernel)")
            emit(name, boxes[key], "cut/"+key, evidence[key], evidence[key+"L"], evidence[key+"R"])
            facts[key], evidence[key] = name, name

    z = tree["normalized"]
    lemma("treeTarget", f"Transform.Bound (norm dest) ({z} : Int)", facts[""])
    lemma("treeOriginal", f"Transform.Bound (norm original) (convert plan ({z}))",
          "Transform.liftBound forwardRule (monotone plan (by decide +kernel)) treeTarget")
    for t, key, proof in [("dest", "target", "treeTarget"), ("original", "original", "treeOriginal")]:
        b = tree[key+"_bound"]
        val = f"({b['value']} : Int)"
        lemma(key+"Improved", f"IsBound {t} {val}", f"rawBound {t} {val} {proof}")
        pred = {"lower": f"{val} ≤ cost {t} x", "upper": f"cost {t} x ≤ {val}"}[b["kind"]]
        lemma(key+"Inequality", f"∀ x, (problem {t}).feasible () x → {pred}",
              f"fun x hx => of_decide_eq_true ({key}Improved x hx)")
    emit("bounds", "model", evidence[""])
    if tree["met"]:
        lemma("requestedGoal", f"IsBound original ({goal})",
              f"BranchBound.meet plan original ({goal}) ({need}) ({z}) thresholdLink "
              "(by decide +kernel) treeOriginal")
    else:
        lemma("remainingThreshold", f"({z} : Int) < ({need} : Int)")
    emit("guarantee", "model", "threshold", "bounds")
    if tree["gap"] is not None:
        point, cost = root["recovered"]["point"], root["recovered"]["value"]
        lemma("treeGap", f"(norm original).cost {point} - convert plan ({z}) = ({tree['gap']} : Int)")
        if tree["gap"] == 0:
            lemma("treeOptimum", f"Claim original {point} ({cost} : Int)",
                  "attain original _ _ originalPoint originalImproved")
        emit("gap", "model", "root", "bounds")
    lines.extend("run_cmd ORProof.audit `"+name for name in extra)
    return "\n".join(lines)+"\n", names+extra


def certify(raw, proposal, request, *, recipe=None, replay=None, resume=None, timing=None,
            session=None, rule="bound.v1"):
    """Restore an exact prefix or extend it under the original immutable split budget."""
    start = perf_counter_ns()
    ensure(session is None or type(session) is Session, "/session", "local proof session", "invalid")
    ensure(rule in ("bound.v1", "ceiling.v2"), "/rule", "supported row certificate rule", rule)
    validate(request)
    src, dst, p, trace, recipe = endpoints(raw, recipe)
    root = check(src, dst, p, proposal)
    scope = identity("branch-scope.v1", [fingerprint(raw), src.id, dst.id, fingerprint(recipe),
                                         proposal, request["goal"], request["budget"]])
    ensure(replay is None or resume is None, "/archive", "resume or replay", "both")
    saved = resume if resume is not None else replay
    prefix = ()
    if saved is not None:
        ensure(type(saved) is dict and saved.get("scope") == scope and type(saved.get("tree")) is dict
               and type(saved["tree"].get("steps")) is list, "/archive", "matching scope and tree", "invalid")
        prefix = saved["tree"]["steps"]
    if resume is not None:
        prior = resume.get("request")
        ensure(type(prior) is dict and prior.get("actions") == request["actions"][:len(prefix)]
               and len(prefix) < len(request["actions"]), "/resume", "strict extension", "mismatch")
        certify(raw, proposal, prior, recipe=recipe, replay=resume, rule=rule)
    ready = perf_counter_ns()
    tree = explore(src, dst, p, root, proposal, request, scope, prefix=prefix, replay=replay is not None)
    searched = perf_counter_ns()
    parts = [] if session is not None else None
    code, names = generate(raw, src, dst, recipe, proposal, root, request, tree, parts=parts, rule=rule)
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Mps", "ORProof.BranchBound")
    if built.returncode:
        raise RuntimeError(built.stdout[-1200:])
    checking = perf_counter_ns()
    if session is None:
        status, axioms, log = kernel.audited_module(kernel.ROOT, code, names)
        if status != "accepted":
            raise Diagnostic("E_KERNEL", "/branch", "audited goal and global bounds", log[-1800:])
    else:
        axioms, commit, stats = session._stage(parts, names, version)
    done = perf_counter_ns()
    libs = {n: kernel.digest((kernel.ROOT/"ORProof"/(n+".lean")).read_text(encoding="utf8"))
            for n in IMPORTS}
    receipt = dict(schema="orproof.branch-receipt.v1", scope=scope, source=fingerprint(raw),
                   recipe=fingerprint(recipe), original=src.id, target=dst.id, request=request,
                   proposal=proposal, initial=root, clauses=trace, tree=tree, toolchain=version,
                   module=kernel.digest(code), libraries=libs, axioms=axioms,
                   trust=dict(input="host_bytes_and_lean_decoders", extraction="python_reification",
                              solver="none", execution="open", release="withheld"))
    if rule != "bound.v1":
        receipt["rule"] = rule
    receipt["id"] = identity("branch-receipt.v1", receipt)
    if replay is not None:
        ensure(identity("archive", replay) == identity("archive", receipt),
               "/replay", "identical regenerated receipt", "changed")
    if session is not None:
        if session.compare:
            cold = {}
            certify(raw, proposal, request, recipe=recipe, replay=receipt, rule=rule, timing=cold)
            stats.update(cold_match=True, cold=cold)
        commit()
    if timing is not None:
        timing.update(input_and_resume_ns=ready-start, search_and_check_ns=searched-ready,
                      generation_and_build_ns=checking-searched, lean_ns=done-checking,
                      module_bytes=len(code.encode()), declarations=len(names), reused_splits=len(prefix))
    return receipt
