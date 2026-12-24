"""Development protocol. ORProof requests a box point, a solve or a return on each prefix."""
from subprocess import TimeoutExpired
from time import monotonic

from core import backends, semantics
from core.math import identity
from formal import kernel
from tests.p7 import m4_control as ctl, m4_codegen, m4_scale, m4_symbolic
from tests.p7.m4_symbolic import encode
from tests.p7.research_matrix import check, save

SESSION = ctl.SOURCE/"session.orp"
SCHEMA = "orproof.session.feedback.v1"


def port(model, active, request, ms):
    """Serve one request. No algorithm identifier, stopping rule or scenario preference."""
    check(ms > 0, "solver deadline")
    scenarios = model["scenarios"]
    if request == 1:
        check(active is None, "box already requested")
        point = [v["lo"] if c >= 0 else v["hi"]
                 for c, v in zip(model["objective"], model["variables"], strict=True)]
        return [], point, None
    check(active is not None and 2 <= request < len(scenarios)+2, "invalid request")
    added = scenarios[request-2]
    check(added not in active, "duplicate request")
    updated = [added, *active]
    ir = semantics.lower_witness(encode(dict(model, scenarios=updated)))
    reply = backends.solve(ir.instance, unit=ir.unit, dual=False, timeout_ms=ms)
    answer = backends.audit(ir.instance, reply, unit=ir.unit)
    check(answer["point"] is not None, "no candidate: "+reply["status"])
    return updated, [answer["point"][k] for k in ir.order], reply


def execute(model, policy, budget_ms=10000, *, serve=port):
    width = len(model["scenarios"])
    packet = dict(n=0, loaded=width, hits=[], gaps=[], costs=[])
    deadline = monotonic()+budget_ms/1000
    active, history, calls = None, [], []
    # A bounded request pump. State and choice are recomputed by the original program.
    for _ in range(width+2):
        call = ctl.step(policy, packet)
        calls.append(call)
        move = call["move"]
        left = int((deadline-monotonic())*1000)
        check(left > 0, "session deadline")
        if move == 0:
            check(history, "empty return")
            return history, calls
        active, point, reply = serve(model, active, move, left)
        data = ctl.feedback(model, point)
        history.append(dict(point=point, cost=data["costs"][0],
                            active=[s["name"] for s in active], reply=reply))
        packet = dict(n=packet["n"]+width, loaded=width,
                      **{k:packet[k]+data[k] for k in ("hits","gaps","costs")})
    raise ValueError("request budget")


def feasibility(model, point):
    from formal.semantics import _literal
    return f"""import ORProof.Gap
open ORProof Semantics
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
def host0 : Task := readTask {_literal(encode(model).decode())}
theorem feasibleOnly : Possible host0 {point} :=
  ⟨by change valid host0 = true; decide +kernel, by simp [host0, inside], by decide +kernel⟩
run_cmd ORProof.audit `feasibleOnly
""", ["feasibleOnly"]


def generate(model, ratio, tree, history, calls, *, method="omega", used=None, algorithm=None):
    from tests.p7 import m411_search as search
    check(len(calls) == len(history)+1 and history, "missing prefix")
    if type(tree) is dict:
        from tests.p7 import m412_search as circuits
        native_source, _, nodes = circuits.compile_term(tree)
        score_source = circuits.family(tree, circuits.derive(tree)["used"] if used is None else used)
        names_extra = ["zero_"+k for k,_,_ in nodes]
    else:
        native_source = search.program(tree) if algorithm is None else algorithm
        learned = search.learn(tree) if used is None else dict(used=used)
        score_source = search.family(tree, learned["used"])
        names_extra = []
    program, _ = ctl.compile_policy(native_source if algorithm is None else algorithm)
    host = "host0"
    last = history[-1]
    if ratio is None:
        source, names = feasibility(model, last["point"])
    elif len(model["variables"]) <= 6:
        host = "input"
        source, names = m4_symbolic.render(model, ratio, history, method)
    else:
        prices = m4_scale.prices(model, last["point"], last["cost"], "cooperative", {})
        source, names = m4_scale.render([model], [dict(last, prices=prices)])
    if host == "host0":
        cuts, labels = m4_codegen.wide_cuts(model, history)
        source += cuts
        names.extend(labels)
    body, transitions = m4_codegen.execution(program, calls)
    source += body
    names.extend(transitions)
    library = (ctl.ROOT/"library/p7/Feedback.lean").read_text(encoding="utf8")
    names.extend(names_extra)
    lines = [library, score_source,
             f"abbrev original := {host}",
             """def observed (ps : List Point) : List Nat × List Nat × List Int :=
  (ps.flatMap fun p => original.scenarios.map fun s => hits p s.rows,
   ps.flatMap fun p => original.scenarios.map fun s => mass p s.rows,
   ps.flatMap fun p => original.scenarios.map fun _ => cost original p)""",
             "def endpoint := original.variables.map Variable.lo" if ratio is None else
             """def endpoint := (original.variables.zip original.objective).map
  (fun (v,c) => if c < 0 then v.hi else v.lo)"""]
    labels = ["ORProof.Feedback."+k for k in ("chosen","summary","bounded","launch")]
    labels += ["detected", "faithfulScore", "familyRun"]
    indices = {s["name"]:i for i,s in enumerate(model["scenarios"])}
    points = []
    check(history[0]["active"] == [], "initial active set")
    for i, call in enumerate(calls):
        d, move = call["data"], call["move"]
        goals = []
        if i == 0:
            goals.extend([f"({move} : Nat) = 1", f"endpoint = {history[0]['point']}"])
        else:
            step = history[i-1]
            p = step["point"]
            points.append(p)
            goals.append(f"cost original {p} = ({step['cost']} : Int)")
            if i < len(history):
                following = history[i]["active"]
                check(following and following[1:] == step["active"], "changed active set")
                index = indices[following[0]]
                goals.append(f"({move} : Nat) = {index+2}")
                chosen = f"some original.scenarios[{index}]"
            else:
                goals.append(f"({move} : Nat) = 0")
                chosen = "none"
            goals.append(f"select (weight score (some ({p}, ({step['cost']} : Int)))) "
                         f"original.scenarios = {chosen}")
            for name in step["active"]:
                goals.append(f"accepts original.scenarios[{indices[name]}] {p} = true")
        goals.extend([f"({d['loaded']} : Nat) = original.scenarios.length",
                      f"({d['n']} : Nat) = {i} * original.scenarios.length",
                      f"observed {points} = ({d['hits']}, {d['gaps']}, {d['costs']})"])
        labels.append(f"prefixGoal{i}")
        lines.append(f"theorem prefixGoal{i} : "+" ∧ ".join(goals)+" := by decide +kernel")
    lines.extend(f"run_cmd ORProof.audit `{name}" for name in labels)
    return source+"\n".join(lines)+"\n", names+labels


def feasible_port(model, active, request, ms):
    """The feasible-only contract allows a constant solver objective, never a new host cost."""
    model = dict(model, objective=[0]*len(model["variables"]), constant=0)
    return port(model, active, request, ms)


def trial(model, ratio, tree, out, budget_ms=10000, *, algorithm=None):
    from tests.p7 import m411_search as search
    check(ratio is None or ratio >= 1, "unsupported ratio")
    out.mkdir()
    code = search.program(tree) if algorithm is None else algorithm
    policy = ctl.compile_policy(code)
    (out/"algorithm.orp").write_text(code, encoding="utf8")
    save(out/"model.json", model)
    learned = search.learn(tree)
    result = dict(program=policy[0].id, source=kernel.digest(code), model=identity(SCHEMA, model), tree=tree, lemma=learned,
                  guarantee="feasible" if ratio is None else str(ratio), budget_ms=budget_ms, attempts=[])
    try:
        history, calls = execute(model, policy, budget_ms, serve=feasible_port if ratio is None else port)
        save(out/"execution.json", dict(history=history, calls=calls))
        result.update(moves=[c["move"] for c in calls], cost=history[-1]["cost"],
                      point=history[-1]["point"], execution=identity(SCHEMA,[history,calls]))
        for method in ("omega", "grind"):
            source, names = generate(model, ratio, tree, history, calls, method=method,
                                     used=learned["used"], algorithm=code)
            (out/f"{method}.lean").write_text(source, encoding="utf8")
            attempt = dict(proof=kernel.digest(source), method=method, status="timeout")
            result["attempts"].append(attempt)
            status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
            (out/f"{method}.log").write_text(log, encoding="utf8")
            attempt.update(status=status, axioms=axioms, declarations=names)
            result.update(status=status)
            if not (status == "open" and "omega could not prove the goal" in log):
                break
    except (TimeoutExpired,ValueError) as error:
        result.update(status="timeout" if isinstance(error, TimeoutExpired) else "open", reason=str(error))
    save(out/"report.json", result)
    return result


if __name__ == "__main__":
    import argparse
    from hashlib import sha256
    from pathlib import Path
    from core.math import load
    from tests.p7 import m4_challenge, m4_close

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--digest", required=True)
    parser.add_argument("--program", type=Path, default=SESSION)
    parser.add_argument("--reference", type=Path, help="Use the score tree from a previous trial")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    version = m4_close.inventory()
    algorithm = args.program.read_text(encoding="utf8")
    tree = 1 if args.reference is None else load(args.reference)["tree"]
    raw = args.input.read_bytes()
    model, ratio, key = ctl.admit(raw, args.digest, set())
    lean = m4_challenge.build()
    kernel.lake(kernel.ROOT, "build", "ORProof.SymbolicMap").check_returncode()
    result = trial(model, ratio, tree, args.output, algorithm=algorithm)
    check(version == m4_close.inventory(), "source drift")
    save(args.output/"binding.json", dict(inventory=version, lean=lean, family=key,
         input=sha256(raw).hexdigest(), result=identity(SCHEMA,result), acceptance="open"))
    print(result["status"], result.get("moves"), identity(SCHEMA,result))
    raise SystemExit(0 if result["status"] == "accepted" else 2)
