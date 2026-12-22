"""Replay ordered neighborhood revisions and compare incremental and cold Lean proofs."""
from functools import partial

from core.contracts import check_exit, declare_contract
from core.math import fields, identity, scalar
from core.problem import declare
from core.revision import require
from core.search.neighborhood import HammingOne, scan, verify
from core.wire import MODULE
from formal import family_parts, kernel, neighborhood
from frontends import family_revisions, scope_proof, task
from library import two_opt

SCHEMA = "orproof.neighborhood-revisions.v1"
MOVES = two_opt.MOVES


def inputs(raw, submitted):
    require(submitted is not None, "E_SCOPE", "/candidate", "revision plan", "missing")
    spec = MODULE.parse(submitted, "/candidate")
    fields(spec,"/candidate",("schema","imports","budget","edits"))
    require(spec["schema"] == "orproof.neighborhood-edits.v1", "E_SCHEMA","/candidate","neighborhood edits","invalid")
    refs = spec["imports"]
    fields(refs,"/imports",("problem","instance","start"))
    files = {k:task.source(kernel.ROOT.parent,k,v,original=True) for k,v in refs.items()}
    docs = {k:MODULE.parse(v,"/"+k) for k,v in files.items()}
    problem = declare(docs["problem"])
    instance = problem.bind(docs["instance"])
    contract = declare_contract(problem,MODULE.parse(raw,"/contract"),[instance])
    goal = contract.guarantees[0]
    if goal.kind == "local" and goal.reference == "hamming":
        require(len(contract.guarantees) == 1 and goal.amount == 1 and contract.stop == "solution"
                and contract.actions == "all" and contract.steps is None, "E_SCOPE", "/contract",
                "single unrestricted radius-one solution goal", contract.id)
        moves = domain = HammingOne.bind(instance)
        n = len(moves.axes)
    else:
        domain,n = two_opt._check(instance,contract,"full")
        moves = MOVES
    start = docs["start"]
    require(instance.evaluate(start).feasible,"E_FEASIBILITY","/start","feasible center","invalid")
    require(moves.size(n) <= 512, "E_BUDGET","/neighborhood","at most 512 actions",moves.size(n))
    chain = policies(n,spec["budget"],spec["edits"],moves)
    return instance,contract,domain,start,chain,{k:kernel.digest(v) for k,v in files.items()}


def policies(n, budget, edits, moves=MOVES):
    require(type(edits) is list and 1 <= len(edits) <= 8, "E_BUDGET","/edits","1..8 edits","invalid")
    full = [list(a) for a in moves.actions(n)]
    chain = []
    for i,version in enumerate([dict(order=full,budget=budget),*edits]):
        path = f"/versions/{i}"
        fields(version,path,("order","budget"))
        xs, b = version["order"], version["budget"]
        require(type(b) is int and 0 <= b <= 100000,"E_BUDGET",path+"/budget","0..100000",b)
        require(type(xs) is list and len(xs) <= len(full) and
                all(type(a) is list and len(a)==2 and all(type(j) is int for j in a) for a in xs),
                "E_ACTION",path+"/order","ordered integer action pairs","invalid")
        allowed = chain[-1]["order"] if i else full
        require(len(set(map(tuple,xs))) == len(xs) and all(a in allowed for a in xs),
                "E_ACTION",path+"/order","distinct surviving actions of direct parent","invalid")
        require(not i or chain[-1] != version,"E_VERSION",path,"new budget or order","unchanged")
        chain.append(version)
    return chain


def execute(instance, start, order, budget, moves=MOVES):
    """Only complete rounds commit. Never charge an uninspected action to a pause."""
    sign = 1 if instance.problem.direction == "minimize" else -1
    coordinates = isinstance(moves, HammingOne)
    n = len(moves.axes) if coordinates else len(start[moves.variable])
    center, used, frames = start, 0, []
    while True:
        seen = order[:budget-used]
        require(used+len(seen) <= 512, "E_BUDGET","/trace","at most 512 inspected actions","exceeded")
        cert = scan(instance,center,moves,seen,limit=budget-used)
        audit = verify(instance,center,moves,cert,require_complete=False,limit=budget-used)
        used += audit["checked"]
        # Normalize direction before comparing exact prices. Keep the first tie.
        best = min(audit["improving"],key=lambda row: sign*scalar("Rat",row["objective"],"/price"),default=None)
        witness = best["action"] if best else None
        complete = len(seen)==len(order)
        chosen = witness if complete else None
        frame = dict(center=moves.pack(center) if coordinates else center[moves.variable],
                     cost=cert["objective"],chosen=chosen,
                     prices=[[r["action"],r["objective"]] for r in cert["rows"]])
        if coordinates:
            frame["feasible"] = [r["feasible"] for r in cert["rows"]]
        frames.append(frame)
        if chosen is None:
            break
        center = moves.apply(center,chosen)
    pending = [list(a) for a in moves.actions(n) if list(a) not in seen]
    run = dict(frames=frames,closed=complete,used=used,witness=witness,pending=pending,
                revised_local="refuted" if witness else "proved" if complete else "open",
                original_local="refuted" if witness else "open" if pending else "proved",
                global_optimality="open")
    if coordinates:
        run["point"] = center
        if not pending:
            # Preserve the paid order in the trace. Re-key only the complete
            # last scan to the original contract's canonical action order.
            by_action = {tuple(row["action"]): row for row in cert["rows"]}
            run["certificate"] = dict(cert,coverage="complete",
                                      rows=[by_action[a] for a in moves.actions(n)])
    return run


def collect(raw, submitted, baseline, work):
    instance,contract,domain,start,chain,imports = inputs(raw,submitted)
    coordinates = isinstance(domain, HammingOne)
    moves = domain if coordinates else MOVES
    version = kernel.build(kernel.ROOT)
    module = "ORProof.Hamming" if coordinates else "ORProof.Neighborhood"
    built = kernel.lake(kernel.ROOT,"build",module,"ORProof.Expected","ORProof.Audit")
    require(not built.returncode,"E_KERNEL","/build","ordered descent semantics","failed")
    scope = dict(scope_proof.binding(raw,None,baseline),imports=imports,
                 contract=contract.id,instance=instance.id,neighborhood=moves.key())
    session = family_parts.Session(work,scope)
    previous, parent, rows, delta = [], None, [], []
    for policy in chain:
        run = execute(instance,start,moves=moves,**policy)
        parts = family_parts.Partition()
        if coordinates:
            if "certificate" in run:
                output = dict(kind="solution",point=run["point"],certificate=run["certificate"])
                run["exit"] = check_exit(contract,instance,output,limit=512)
                require(run["exit"]["status"] == "exit_checked" and run["original_local"] == "proved",
                        "E_EVIDENCE","/exit","original local guarantee","mismatch")
            code,names = neighborhood.generate_coordinates(instance,start,policy,run,parts)
        else:
            code,names = neighborhood.generate(domain,start[moves.variable],policy,run,parts)
        status,axioms = session.audit(parts,code,names,contract.id,version,actions="ordered_subsets")
        require(status == "accepted","E_PROOF","/revision","complete Lean audit",status)
        proof = dict(module=kernel.digest(code),axioms=axioms,toolchain=version,
                     translation="trusted",runtime_refinement="open",unit="candidate_moves")
        revision = identity("neighborhood-revision.v1",[scope,parent,policy,run,proof])
        rows.append(dict(revision=revision,parent=parent,policy=policy,run=run,proof=proof,modules=session.graph))
        if work is not None:
            delta.append(family_revisions.changes(previous,session.graph,session.reused))
        previous,parent = session.graph,revision
    return dict(binding=dict(scope,candidate=kernel.digest(submitted)),revisions=rows),delta


def review(raw, submitted, baseline, *, saved=None, expected=None):
    cold = partial(family_revisions.independent,neighborhood=True)
    return family_revisions.review_chain(SCHEMA,collect,cold,raw,submitted,baseline,saved=saved,expected=expected)


def summarize(result):
    return dict(cold=result["cold"],versions=[
        dict(cost=r["frames"][-1]["cost"],used=r["used"],closed=r["closed"],
             revised=r["revised_local"],original=r["original_local"],reused=len(change["reused"]))
        for r,change in zip((v["run"] for v in result["revisions"]),result["changes"])])


def main(argv=None):
    return scope_proof.main(__doc__,review,summarize,argv)


if __name__ == "__main__":
    raise SystemExit(main())
