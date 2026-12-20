"""Persistent, budgeted research plans over the host's original ratio task."""
from copy import deepcopy
from dataclasses import dataclass
import json
from pathlib import Path
from subprocess import TimeoutExpired
from threading import RLock
from time import perf_counter_ns

from core.agent import MAX_BYTES, SCHEMA, Workspace, _decode
from core.math import Diagnostic, fields, identity
from core.synthesis.gap import Study
from core.synthesis.progress import Progress
from core.verified_journal import VerifiedJournal, checkpoint
from formal import kernel
from formal.gap import _certify

PATCH = "orproof.gap-patch.v1"
TICKET = "orproof.gap-resume.v1"
REQUESTS = {
    "inspect": ((), ("revision",)),
    "history": ((), ()),
    "apply": (("cursor","patch"), ()),
    "undo": (("cursor","task","base"), ()),
    "check": (("cursor","revision"), ("limits",)),
    "resume": (("cursor","ticket"), ("limits",)),
    "report": (("index",), ()),
    "compare": (("base","revision"), ()),
    "explain": (("index","goal"), ()),
    "replay": (("cursor","index","digest"), ()),
}
WRITES = ("apply","undo","check","resume","replay")


def _sources():
    root = Path(__file__).resolve().parents[1]
    names = ["formal/ORProof/"+s+".lean" for s in
             ("Gap","Separation","Semantics","Optimization","Transform","Loop","Audit")]
    names += ["core/"+s+".py" for s in ("agent","derivation","semantics","journal","verified_journal",
                                         "synthesis/patches","synthesis/progress","synthesis/research","synthesis/gap")]
    names += ["formal/gap.py","formal/semantics.py","formal/lean-toolchain","formal/lakefile.toml",
              "formal/lake-manifest.json","formal/kernel.py","frontends/agent.py","frontends/gap_session.py"]
    return {name:kernel.digest((root/name).read_text(encoding="utf8")) for name in names}


@dataclass(frozen=True)
class Plan:
    id: str
    parent: object
    program: object
    actions: tuple

    def record(self):
        return dict(id=self.id,parent=self.parent,base_program=self.program.id,actions=list(self.actions))


def _summary(row):
    r = row["report"]
    return dict(index=row["index"],revision=row["revision"],digest=r["id"],status=r["status"],
                frontier=r["graph"]["frontier"],ticket=row["ticket"],cost=row["cost"],
                reused=row["reused"],resumed_from=row["resumed_from"],replayed=row["replayed"])


class GapWorkspace(Workspace):
    """An edit appends alternatives to a plan. The original program is always retained."""
    def __init__(self, spec, *, budget=64, policy="ordered-v1", state=None, expected=None,
                 writable=None, revisions=128, submissions=512, checks=64):
        if type(budget) is not int or budget < 1:
            raise Diagnostic("E_BUDGET","/budget","positive rule budget",budget)
        if type(policy) is not str or not policy.strip():
            raise Diagnostic("E_VERSION","/policy","nonempty policy version",policy)
        if expected is not None and state is None:
            raise Diagnostic("E_SCOPE","/state","persistent journal for external checkpoint",None)
        self.spec = deepcopy(spec)
        self.study = Study(self.spec)
        slots = ["improve"] if "change_program" in self.study.allow else []
        if writable is not None and not set(writable)<=set(slots):
            raise Diagnostic("E_PERMISSION","/writable",slots,writable)
        self.limit = budget
        evaluation = dict(schema="orproof.gap-session.v1",parent=self.study.parent,host=self.study.host,
                          source=identity("gap.input.v1",self.spec),policy=policy,rules=budget,sources=_sources())
        super().__init__(self.study.space,writable=slots if writable is None else writable,
                         revisions=revisions,submissions=submissions,checks=checks,evaluation=evaluation)
        self._lock = RLock()
        self._head = identity("gap.plan.v1",[self._id,[]])
        self._versions = {self._head:Plan(self._head,None,self._space.seed.program,())}
        self._checkpoint = self._id
        self._prefixes = {}
        self._ticket = None
        self._used = 0
        self._times = []
        self._restored = dict(rules=0,checks=0,elapsed_ns=0)
        if state is not None:
            start = perf_counter_ns()
            store = VerifiedJournal(state,self._manifest)
            token = store.rebuild(2*submissions+checks,MAX_BYTES,self._restore,expected)
            if token!=self._checkpoint:
                raise Diagnostic("E_EVIDENCE","/state","reconstructed checkpoint",token)
            self._journal = store
            self._restored = dict(rules=self._used,checks=len(self._checks),elapsed_ns=perf_counter_ns()-start)

    @property
    def _cursor(self):
        return identity("gap.cursor.v1",[self._session,self._checkpoint])

    def _restore(self, command):
        if command.get("op") not in WRITES:
            raise Diagnostic("E_JOURNAL","/state/command","known transition",command.get("op"))
        restored = dict(command)
        deferred = restored.pop("_deferred",None)
        if deferred is not None and (deferred not in ("kernel_timeout","kernel_unavailable","kernel_error")
                                     or command["op"] not in ("check","resume","replay")):
            raise Diagnostic("E_JOURNAL","/state","known interruption",deferred)
        raw = json.dumps(dict(restored,cursor=self._cursor),ensure_ascii=False,separators=(",",":"))
        result = self._dispatch(_decode(raw.encode("utf8")),deferred=deferred)
        return self._head,result

    def _commit(self, data, head, result):
        command = {k:v for k,v in data.items() if k!="cursor"}
        token = checkpoint(self._checkpoint,command,head,result)
        if self._journal:
            self._journal.commit(command,head,result,token)
        self._checkpoint = token

    def handle(self, request):
        with self._lock:
            reply = super().handle(request)
            reply["remaining"].update(rules=self.limit-self._used,checks=self._manifest["checks"]-len(self._checks))
            reply["checkpoint"] = self._checkpoint
            return reply

    def _allowed(self):
        return [a for a in self.study.actions() if a["kind"]=="provide_proof" or "improve" in self._writable]

    def _edit(self, data):
        current = self._versions[self._head]
        undo = data["op"]=="undo"
        patch = data if undo else data["patch"]
        if not undo:
            fields(patch,"/patch",("schema","task","base","edits"))
            if patch["schema"]!=PATCH:
                raise Diagnostic("E_SCHEMA","/patch/schema",PATCH,patch["schema"])
        if patch["task"]!=self._task.id or patch["base"]!=current.id:
            raise Diagnostic("E_STALE","/base",current.id,patch["base"])
        if undo:
            if current.parent is None:
                raise Diagnostic("E_ROOT","/base","plan with a parent",current.id)
            target = self._versions[current.parent]
        else:
            edits = patch["edits"]
            if type(edits) is not list or not edits or len(edits)+len(current.actions)>128:
                raise Diagnostic("E_BUDGET","/patch/edits","1..128 actions in a plan","size")
            if self._submitted >= self._manifest["submissions"]:
                raise Diagnostic("E_BUDGET","/submissions",self._manifest["submissions"],self._submitted+1)
            for i,action in enumerate(edits):
                try:
                    self.study.authorize(action)
                    if action["kind"]!="provide_proof" and "improve" not in self._writable:
                        raise Diagnostic("E_PERMISSION","/writable","writable improve slot",[])
                    if "body" in action:
                        self.study.compile_patch(action["body"])
                except Diagnostic as exc:
                    exc.patch_path = "/patch/edits/"+str(i)
                    raise
            key = identity("gap.plan.v1",[self._id,current.id,edits])
            if key not in self._versions and len(self._versions)>=self._manifest["revisions"]:
                raise Diagnostic("E_BUDGET","/revisions",self._manifest["revisions"],len(self._versions)+1)
            target = Plan(key,current.id,current.program,(*current.actions,*edits))
        result = dict(revision=target.record(),validation="authorized",program_theorem="open")
        self._commit(data,target.id,result)
        self._move(data["op"],target)
        self._ticket = None
        return result

    def _latest(self, key):
        return next((r for r in reversed(self._checks) if r["revision"]==key and r["replayed"] is None),None)

    def _prefix(self, plan):
        while plan.id not in self._prefixes and plan.parent is not None:
            plan = self._versions[plan.parent]
        return self._prefixes.get(plan.id,())

    def _advance(self, data, deferred=None):
        if len(self._checks)>=self._manifest["checks"]:
            raise Diagnostic("E_BUDGET","/checks",self._manifest["checks"],len(self._checks)+1)
        op = data["op"]
        plan = self._versions[self._head]
        replay = prior = None
        remaining = self.limit-self._used
        retry = op=="resume" and self._ticket and self._ticket["pending"]=="verification"
        if op=="replay":
            if self._ticket:
                raise Diagnostic("E_PENDING","/ticket","resume before replay",self._ticket)
            replay = self._report(data["index"])
            if "proof" not in replay["report"] or data["digest"]!=replay["report"]["id"]:
                raise Diagnostic("E_EVIDENCE","/digest","recorded report",data["digest"])
            plan = self._versions[replay["revision"]]
            allowance = replay["report"]["graph"]["spent"]
            prefix = ()
        else:
            if op=="resume":
                if not self._ticket or identity(TICKET,data["ticket"])!=identity(TICKET,self._ticket):
                    raise Diagnostic("E_STALE","/ticket","current unused ticket","mismatch")
                prior = self._ticket["index"]
            elif data["revision"]!=plan.id:
                raise Diagnostic("E_STALE","/revision",plan.id,data["revision"])
            elif self._ticket:
                raise Diagnostic("E_PENDING","/ticket","resume the current slice",self._ticket)
            limits = data.get("limits",{})
            fields(limits,"/limits",("rules",) if isinstance(limits,dict) and "rules" in limits else ())
            allowance = limits.get("rules",0 if retry else remaining)
            prefix = self._prefix(plan)
        if type(allowance) is not int or (allowance!=0 if retry else not 0 < allowance <= remaining):
            raise Diagnostic("E_BUDGET","/limits/rules",remaining,allowance)
        if _sources()!=self._manifest["evaluation"]["sources"]:
            raise Diagnostic("E_SCOPE","/sources","pinned session implementation","changed")
        start = perf_counter_ns()
        report,steps,cost = Progress(prefix).advance(self.spec,list(plan.actions),allowance)
        spent = cost["rule_attempts"]
        if not spent and not retry:
            raise Diagnostic("E_COMPLETE","/revision","new work or explicit replay",plan.id)
        # A failed verification still consumes the work already done. On journal
        # replay such a command only reconstructs its finite prefix. A fresh
        # verification is required to turn it into an accepted result.
        if deferred is None:
            try:
                report = _certify(self.spec,report)
            except TimeoutExpired:
                deferred = "kernel_timeout"
            except (OSError,RuntimeError):
                deferred = "kernel_unavailable"
            except Diagnostic as exc:
                if exc.code!="E_KERNEL":
                    raise
                deferred = "kernel_error"
        if deferred:
            data = dict(data,_deferred=deferred)
            report.update(status="open",outcome=deferred,needs=["lean_verification"])
            report["id"] = identity("gap.unverified.v1",report)
        if replay and not deferred and report!=replay["report"]:
            raise Diagnostic("E_EVIDENCE","/replay","identical cold report",report["id"])
        index = len(self._checks)
        ticket = None
        can_check = index+1 < self._manifest["checks"]
        if not replay and can_check and (deferred or (report["graph"]["frontier"] and spent<remaining)):
            ticket = dict(schema=TICKET,workspace=self._id,revision=plan.id,index=index,
                          pending="verification" if deferred else "rules",
                          digest=report["id"],after=self._used+spent)
        row = dict(index=index,revision=plan.id,report=report,ticket=ticket,cost=cost,
                   reused=len(prefix),resumed_from=prior,replayed=replay["index"] if replay else None)
        self._commit(data,self._head,row)
        self._used += spent
        self._checks.append(row)
        self._times.append(perf_counter_ns()-start)
        if not replay:
            self._ticket = ticket
            self._prefixes[plan.id] = steps
        return row

    def _comparison(self, key):
        plan = self._revision(key)
        row = self._latest(key)
        if not row:
            return dict(revision=plan.id,status="unchecked")
        return dict(**_summary(row),baseline=row["report"]["baseline"],routes=row["report"]["routes"],
                    selected=row["report"]["graph"]["result"] if row["report"]["status"]=="proved" else None)

    def _dispatch(self, data, *, deferred=None):
        if type(data) is not dict or data.get("schema")!=SCHEMA:
            raise Diagnostic("E_SCHEMA","/schema",SCHEMA,"unknown")
        op = data.get("op")
        if type(op) is not str or op not in REQUESTS:
            raise Diagnostic("E_OPERATION","/op",list(REQUESTS),op)
        required,optional = REQUESTS[op]
        fields(data,"",("schema","op",*required,*(k for k in optional if k in data)))
        if op in WRITES and data["cursor"]!=self._cursor:
            raise Diagnostic("E_STALE","/cursor",self._cursor,data["cursor"])
        if op in ("apply","undo"):
            return self._edit(data)
        if op in ("check","resume","replay"):
            return self._advance(data,deferred)
        if op=="report":
            return self._report(data["index"])
        if op=="explain":
            graph = self._report(data["index"])["report"]["graph"]
            goal = data["goal"]
            if type(goal) is not str or goal not in graph["nodes"]:
                raise Diagnostic("E_GOAL","/goal","node in report",goal)
            return dict(goal=goal,node=graph["nodes"][goal])
        if op=="compare":
            return dict(base=self._comparison(data["base"]),revision=self._comparison(data["revision"]))
        if op=="history":
            return dict(revisions=[r.record() for r in self._versions.values()],moves=self._moves,
                        checks=[_summary(row) for row in self._checks],rejected=self._rejected,
                        failures=list(self._failures),spent=self._used,ticket=self._ticket,
                        elapsed_ns=self._times,recovery=self._restored)
        plan = self._revision(data.get("revision",self._head))
        return dict(manifest=self._manifest,revision=plan.record(),allowed=self._allowed(),
                    model=self.study.model,source=self._space.seed.source,writable=sorted(self._writable),
                    ticket=self._ticket if plan.id==self._head else None,space=self._space.inspect(),
                    latest=self._comparison(plan.id),goal=self._task.describe())
