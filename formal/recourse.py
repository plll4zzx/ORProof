"""Generate recourse obligations in the module that already binds the source task and histories."""
from hashlib import sha256
import json

from core.semantics import require
from core.wire import FRAME


def declarations(information, commitments, program, report):
    def literal(raw):
        return json.dumps(raw.decode("ascii"))

    stages = report["stages"]
    budget = report["max_reads"]
    require(report["commitments"] == sha256(commitments).hexdigest() and
            report["origin"] == ("submitted" if program is not None else "synthesized") and
            report["status"] in ("feasible", "infeasible"),
            "/commitments", "bound recourse claim", "invalid")
    require(all(type(k) is int and 0 <= k <= 16 for k in stages) and type(budget) is int,
            "/commitments", "natural stages and budget", "invalid")
    names = ["scheduleNow","commitmentsNow"]
    body = f"""
open ORProof.Recourse
def scheduleNowData := readSchedule {literal(commitments)}
theorem scheduleNow : aligned sourceNow scheduleNowData "{sha256(information).hexdigest()}"
    ((signals.scenarios.head?.map fun r => r.history.length).getD 0) = true := by decide +kernel
theorem commitmentsNow : scheduleNowData.variables.map Slot.stage = {stages} ∧
    scheduleNowData.max_reads = {budget} := by decide +kernel
"""
    goal = "Realizable sourceNow.variables observations scheduleNowData.variables"
    if report["status"] == "infeasible":
        rounds = report["search"]["rounds"]
        require(program is None and type(rounds) is int and 0 <= rounds <= len(stages),
                "/commitments", "bounded search refutation", "invalid")
        names.extend(["ORProof.Recourse.preserved","ORProof.Recourse.impossible","recourseNow"])
        body += f"""
theorem recourseNow : ¬ {goal} :=
  ORProof.Recourse.impossible _ _ _ {rounds} (by decide +kernel)
"""
        return body,names
    compiled = bytes(FRAME.encode(report["program"],"/program"))
    raw = compiled if program is None else program
    bound = report["static_reads"]
    require(type(bound) is int and sha256(raw).hexdigest()==report["program_sha256"],
            "/program", "bound original selectors", "different")
    names.extend("ORProof.Recourse."+s for s in
                 ["charged","samePrefix","nonanticipative","authorized","withinBudget","realizes"])
    names.extend(["selectorsNow","permissionsNow","allowedNow","boundNow","meteredNow","eventsNow",
                  "causalNow","recourseNow"])
    body += f"""
def selectorsData := readSelectors {literal(raw)}
theorem selectorsNow : selectorsData = readSelectors {literal(compiled)} := by decide +kernel
theorem permissionsNow : checked scheduleNowData selectorsData = true := by decide +kernel
theorem allowedNow : Allowed scheduleNowData selectorsData :=
  authorized _ _ permissionsNow
theorem boundNow : ORProof.Recourse.cost selectorsData = {bound} := by decide +kernel
theorem meteredNow (x : History) :
    totalReads (run selectorsData.probes scheduleNowData.variables selectorsData.selectors x)
      ≤ scheduleNowData.max_reads := withinBudget _ _ permissionsNow x
theorem eventsNow : execute scheduleNowData selectorsData observations =
    readEvents {literal(json.dumps(report["events"],separators=(",",":")).encode())} := by decide +kernel
theorem causalNow : Causal scheduleNowData.variables
    (output selectorsData.probes scheduleNowData.variables selectorsData.selectors) :=
  nonanticipative _ _ _ (by decide +kernel)
theorem recourseNow : {goal} :=
  realizes _ _ _ selectorsData (by decide +kernel) (by decide +kernel)
"""
    return body,names
