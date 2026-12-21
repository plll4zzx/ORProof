"""Host obligations built before proof generation, without reading proposed theorem text."""
import json

from core.math import Diagnostic, canonical
from core.problem import declare
from core.semantics import read
from core.wire import MODULE


class Expectations:
    """Only trusted adapters provide declaration names and Lean type expressions."""

    def __init__(self):
        self.body = []
        self.goals = []
        self.library = set()

    def require(self, namespace, *names):
        self.library.update(f"ORProof.{namespace}.{n}" for n in names)

    def data(self, name, kind, expr):
        self.body.append(f"def host_{name} : {kind} := {expr}\n"
                         f"run_cmd ORProof.expectData `{name} `host_{name}\n")

    def theorem(self, name, statement):
        self.goals.append(name)
        self.body.append(f"theorem host_{name} : {statement} := {name}\n"
                         f"run_cmd ORProof.expectTheorem `{name} `host_{name}\n"
                         f"run_cmd ORProof.audit `host_{name}\n")

    def attach(self, source, names):
        if set(self.goals) | self.library != set(names):
            raise Diagnostic("E_EVIDENCE", "/declarations", "every host obligation", "missing")
        module = "import ORProof.Expected\n" + source + "\n" + "".join(self.body)
        return module, [*names, *("host_"+n for n in self.goals)]


def literal(text):
    return json.dumps(text, ensure_ascii=False)


def keyed(problem, data, expansion, visits, outcomes=None):
    checks = Expectations()
    checks.require("Semantics", "coverage")
    checks.require("Keyed", "preserves", "present", "evalDomain", "observeDomain", "bothDomains")
    model = declare(expansion["problem"])
    # Declarations and values come directly from the pinned expansion. Take
    # the term keys from a separate elaboration, not the proposed serialization.
    spec = dict(schema="orproof.keyed-ir.v1", sets=expansion["sets"], layouts=expansion["layouts"],
                params=expansion["problem"]["params"], decisions=expansion["problem"]["decisions"],
                assumptions=[t.key() for t in model.assumptions], constraints=[t.key() for t in model.constraints],
                objective=model.objective.key(), direction=model.direction)
    ir = literal(MODULE.encode(spec, "/model").decode())
    bound = model.bind(expansion["data"])
    values = literal(MODULE.encode({k:canonical(v) for k,v in bound.parameters}, "/data").decode())
    checks.data("src", "Model", f"readKeyed {literal(problem)} {literal(data)}")
    checks.data("ir", "Model", f"readDense {ir} {values}")
    checks.data("termKeys", "TermKeys", f"readTermKeys {ir}")
    checks.theorem("termTypes", "matchesTypes termKeys ir = true")
    checks.data("visitData", "List Visit", "readVisits "+literal(json.dumps(visits, ensure_ascii=False)))
    if outcomes is not None:
        checks.data("results", "List Outcome", "readOutcomes "+literal(json.dumps(outcomes)))
        checks.theorem("exactResults", """outcomes false src = some results ∧
            outcomes true ir = some results""")
    checks.theorem("matchingVisits", "visitTable src = some visitData")
    checks.theorem("allReadsPresent", """∀ r : Visit, r ∈ visitData → ∀ k n : Nat, (k,n) ∈ r.hits →
        ∃ a ks, src.layout.lookup r.field = some (a,ks) ∧ k ∈ ks ∧ 0 < n""")
    checks.theorem("reachedDomains", """∀ p : Point, inside (vars src) p →
        ModelDomain false src p ∧ ModelDomain true ir p""")
    checks.theorem("alignedData", "aligned src ir")
    checks.theorem("decisionBox", "src.choices = ir.choices ∧ (box (vars src)).length = "+str(expansion["decisions"]))
    checks.theorem("sameObservations", "agrees src ir = true")
    checks.theorem("pointwiseTranslation", """∀ p : Point, inside (vars src) p →
        inside (vars ir) p ∧ src.direction = ir.direction ∧
        ∃ flags cost, observe false src p = some (flags, cost) ∧ observe true ir p = some (flags, cost)""")
    return checks


def _affine(task):
    names = [v["name"] for v in task["variables"]]

    def linear(coefficients, offset):
        return dict(offset=offset, columns=list(zip(coefficients, names)))

    def inequality(row):
        lhs, rhs = linear(row["coefficients"], 0), linear([], row["rhs"])
        return (rhs, lhs) if row["sense"] == "ge" else (lhs, rhs)

    rows = [[inequality(r) for r in s["rows"]] for s in task["scenarios"]]
    return json.dumps(dict(rows=rows, objective=linear(task["objective"], task["constant"])))


def fixed(checks, tag, raw, best):
    checks.require("Semantics", "coverage", "bound", "certify", "reuseLower", "runOptimal", "correspondence")
    task = read(raw)
    src, compiled, typed = (base+tag for base in ("source","compiled","typed"))
    text = "readTask "+literal(raw.decode("ascii"))
    checks.data(src, "Task", text)
    checks.data(compiled, "Task", text)
    checks.data(typed, "Typed", "readTyped "+literal(_affine(task)))
    checks.theorem("same"+tag, f"{src} = {compiled}")
    checks.theorem("agrees"+tag, f"{typed} = syntaxOf {src}")
    checks.theorem("meaning"+tag, f"""∀ ρ : Env,
        {typed}.accepts ρ = safe {src} (assignment {src}.variables ρ) ∧
        {typed}.objective.eval ρ = ORProof.Semantics.cost {src} (assignment {src}.variables ρ)""")
    answer = "none"
    if best is None:
        predicate, args = "Impossible", ""
    else:
        p, v = best["point"], best["value"]
        if type(p) is not list or not all(type(x) is int for x in p) or type(v) is not int:
            raise Diagnostic("E_TYPE", "/exit", "integer point and score", "invalid")
        predicate, args = "Possible", f" ({p} : Point)"
        if task["guarantee"] == "optimal":
            predicate, args = "Claim", args+f" ({v} : Int)"
        answer = f"(some ({p}, ({v} : Int)))"
    target = f"{predicate} {src}{args}"
    checks.theorem("original"+tag, target)
    checks.theorem("proposal"+tag, f"{predicate} {compiled}{args}")
    checks.theorem("requested"+tag, f"Requested {src} {answer}")
    return target


def keyed_optimum(checks, answer):
    checks.require("Keyed", "exactAnswer")
    if answer == {"status":"infeasible"}:
        target = "none"
    else:
        n, d = answer["numerator"], answer["denominator"]
        if answer["status"] != "optimal" or type(n) is not int or type(d) is not int or d < 1:
            raise Diagnostic("E_TYPE", "/answer", "exact objective", "invalid")
        target = f'(some ({_coords(answer["point"])}, ({n} : Int), ({d} : Nat)))'
    checks.theorem("sourceAnswer", "Exact false src "+target)
    checks.theorem("denseAnswer", "Exact true ir "+target)


def _coords(p):
    if type(p) is not list or not all(type(x) is int for x in p):
        raise Diagnostic("E_TYPE", "/point", "integer list", "invalid")
    return json.dumps(p)


def conflict(checks, report):
    checks.require("Conflict", "downward", "check")
    rows = []
    for item in report["members"]:
        key = literal(item["scenario"])+", "+literal(item["rule"])
        rows.append(f"(({key}), {_coords(item['point'])})")
    checks.data("conflictRows", "List Conflict.Entry", "["+",".join(rows)+"]")
    checks.theorem("conflictNow", "Conflict.Irreducible sourceNow conflictRows")


def transition(checks, raw, comparison, current):
    from core.semantics import source_value

    checks.require("Transition", "includeBox", "outsideBox", "passBound", "passEmpty", "recheck",
                   "tied", "displaced", "invalid")
    (original, _, best), report = comparison
    for key, name, endpoints in (("lost","oldToNew","sourceOld sourceNow"),
                                  ("gained","newToOld","sourceNow sourceOld")):
        witness = report[key]
        statement = ("Transition.Included "+endpoints if witness is None else
                     "Transition.Outside "+endpoints+" ("+_coords(witness)+" : Point)")
        checks.theorem(name, statement)
    if best is None:
        status = dict(status="unavailable")
        checks.theorem("priorStatus", "Impossible sourceOld")
    else:
        point = "("+_coords(best["point"])+" : Point)"
        violations, value = source_value(read(raw), best["point"])
        truth = "false" if violations else "true"
        checks.theorem("checkedPrior", f"""{point} = {point} ∧
            Claim sourceOld {point} ({best["value"]} : Int) ∧
            ((problem sourceNow).feasible () {point} ↔ {truth} = true) ∧
            ORProof.Semantics.cost sourceNow {point} = ({value} : Int)""")
        if violations:
            status = dict(status="infeasible")
            checks.theorem("priorStatus", f"""¬ (problem sourceNow).feasible () {point} ∧
                ¬ (problem sourceNow).Optimal () {point}""")
        elif current is None:
            raise Diagnostic("E_EVIDENCE", "/transition", "feasible optimum", "missing")
        elif current["value"] == value:
            status = dict(status="still_optimal")
            checks.theorem("priorStatus", f"Claim sourceNow {point} ({value} : Int)")
        else:
            gap = abs(value-current["value"])
            status = dict(status="dominated", witness=current, gap=gap)
            checks.theorem("priorStatus", f"""Transition.Displaced sourceNow {point}
                ({_coords(current["point"])} : Point) ({current["value"]} : Int) ({gap} : Int)""")
    if MODULE.encode(report.get("prior_status"), "/transition") != MODULE.encode(status, "/transition"):
        raise Diagnostic("E_EVIDENCE", "/transition/prior_status", "current optimum comparison", "different")
    if report["retained"] is not None:
        if best is None:
            checks.theorem("retained", "Impossible sourceNow")
        else:
            direction = literal(read(original)["direction"])
            checks.theorem("retained", f"""sourceNow.direction = {direction} ∧
                sourceNow.unit = sourceOld.unit ∧ Transition.Preserved sourceNow ({best["value"]} : Int)""")


def information(checks, raw, timing):
    from hashlib import sha256

    checks.require("Semantics", "canDecide_iff", "blocked", "works_mono", "beforeObservation", "checkActions")
    signals, policy, result = timing
    horizon, stage, first = result["horizon"], result["decision_stage"], result["earliest"]
    cutoff = horizon+1 if first is None else first
    vs = "sourceNow.variables observations"
    checks.data("signals", "Information", "readInformation "+literal(signals.decode("ascii")))
    checks.data("observations", "Cases", "casesOf sourceNow signals")
    checks.theorem("linkedNow", f'linked sourceNow signals "{sha256(raw).hexdigest()}" {horizon} = true')
    checks.theorem("stageNow", f"signals.decision_stage = {stage}")
    checks.theorem("zeroNow", f"Works {vs} 0 ↔ ∃ p, (problem sourceNow).feasible () p")

    def actions(name, source, k):
        checks.data(name+"Table", "List Action", "readActions "+literal(source))
        checks.theorem(name+"Now", f"∃ π, Admissible {vs} {k} π ∧ outputs observations {k} π = {name}Table")

    if policy is not None:
        actions("submitted", policy.decode("ascii"), "signals.decision_stage")
        checks.theorem("actionsNow", "submittedTable = readActions "+literal(json.dumps(result["actions"])))
    if first is not None:
        actions("earliest", json.dumps(result["witness"]), first)
        checks.theorem("attainableNow", f"Works {vs} {first}")
    if cutoff:
        checks.theorem("excludedNow", f"¬ Works {vs} {cutoff-1}")
    checks.theorem("thresholdNow", f"∀ k : Nat, k ≤ {horizon} → (Works {vs} k ↔ {cutoff} ≤ k)")
    checks.theorem("decisionNow", ("" if result["feasible"] else "¬ ")+f"Works {vs} signals.decision_stage")


def recourse(checks, signals, staged):
    from hashlib import sha256
    from core.wire import FRAME

    commitments, submitted, result = staged
    spec = FRAME.parse(commitments.decode("ascii"), "/commitments")
    stages = [v["stage"] for v in spec["variables"]]
    checks.data("scheduleNowData", "ORProof.Recourse.Schedule", "readSchedule "+literal(commitments.decode("ascii")))
    checks.theorem("scheduleNow", f"""ORProof.Recourse.aligned sourceNow scheduleNowData
        "{sha256(signals).hexdigest()}" ((signals.scenarios.head?.map fun r => r.history.length).getD 0) = true""")
    checks.theorem("commitmentsNow", f"""scheduleNowData.variables.map Slot.stage = {_coords(stages)} ∧
        scheduleNowData.max_reads = {spec["max_reads"]}""")
    claim = "Realizable sourceNow.variables observations scheduleNowData.variables"
    if result["status"] == "infeasible":
        checks.require("Recourse", "preserved", "impossible")
        checks.theorem("recourseNow", "¬ "+claim)
        return
    checks.require("Recourse", "charged", "samePrefix", "nonanticipative", "authorized", "withinBudget", "realizes")
    text = FRAME.encode(result["program"], "/program").decode()
    raw = text if submitted is None else submitted.decode("ascii")
    checks.data("selectorsData", "ORProof.Recourse.Program", "readSelectors "+literal(raw))
    checks.theorem("selectorsNow", "selectorsData = readSelectors "+literal(text))
    checks.theorem("permissionsNow", "checked scheduleNowData selectorsData = true")
    checks.theorem("allowedNow", "Allowed scheduleNowData selectorsData")
    checks.theorem("boundNow", f'ORProof.Recourse.cost selectorsData = {result["static_reads"]}')
    checks.theorem("meteredNow", """∀ x : History,
        totalReads (run selectorsData.probes scheduleNowData.variables selectorsData.selectors x)
          ≤ scheduleNowData.max_reads""")
    checks.theorem("eventsNow", "execute scheduleNowData selectorsData observations = readEvents "+
                   literal(json.dumps(result["events"])))
    checks.theorem("causalNow", """Causal scheduleNowData.variables
        (output selectorsData.probes scheduleNowData.variables selectorsData.selectors)""")
    checks.theorem("recourseNow", claim)
