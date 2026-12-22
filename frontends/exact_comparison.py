"""Check two submitted programs, their traces and common all-input optimality in Lean."""
from checks import freeze
from core.math import identity
from core.program import replay, run
from core.revision import require
from core.wire import MODULE
from formal import changes, kernel, selection
from frontends import scope_proof, task
from library.knapsack import _model

SCHEMA = "orproof.exact-comparison.v5"


def read(raw):
    manifest = MODULE.parse(raw, "/task")
    require(type(manifest) is dict and type(manifest.get("imports")) is dict,
            "E_SCHEMA", "/task", "task manifest", "invalid")
    root = kernel.ROOT.parent
    imports = {k:task.source(root,k,manifest["imports"].get(k),original=True) for k in task.ROLES}
    current = task.compile_task(None,manifest,documents=imports)
    return current, imports


def common(a, b):
    left, right = a.index(), b.index()
    for field in ("problem_ref","instance_ref","contract_ref","analysis_ref","reference_ref",
                  "actions","scope","direction","units","transform_refs"):
        require(left[field] == right[field], "E_SCOPE", "/"+field, "same decision task", "different")
    contract = a.analysis.contract
    require(not a.projection and not b.projection and contract.actions == "all"
            and contract.stop == "decision" and contract.scope == "instance"
            and [g.kind for g in contract.guarantees] == ["optimal"]
            and a.analysis.trust == "exact_finite",
            "E_SCOPE", "/contract", "direct optimal decision on all actions", "unsupported")
    return left, right


def observe(current):
    args = current.revision.program, current.analysis, current.instance
    row = run(*args)
    replay(*args,row)
    require(row["status"] == "execution_checked" or
            (row["status"] == "unknown" and row.get("exit",{}).get("reason") == "enumeration_limit"),
            "E_EVIDENCE", "/execution", "completed run", row["status"])
    require(row["output"]["kind"] == "solution" and not row["actions"] and not row["arrived"],
            "E_EVIDENCE", "/output", "deterministic solution", "different")
    return row


def prove(search, table, source, search_source, *, cold=False):
    a,b = common(search,table)
    require(kernel.digest(source) == table.sources["program"]["sha256"],
            "E_EVIDENCE","/table/source","bound program text","changed")
    require(kernel.digest(search_source) == search.sources["program"]["sha256"],
            "E_EVIDENCE","/search/source","bound program text","changed")
    for role in ("problem","instance","contract"):
        text = dict(search.documents).get(role)
        require(isinstance(text,str) and text == dict(table.documents).get(role)
                and kernel.digest(text) == search.sources[role]["sha256"] == table.sources[role]["sha256"],
                "E_EVIDENCE","/imports/"+role,"bound common text","changed")
    data = _model(search.instance)
    branch, dynamic = observe(search), observe(table)
    code,names,info,work = selection.generate(search,branch,table,dynamic,source,data,search_source)
    version = kernel.build(kernel.ROOT)
    built = kernel.lake(kernel.ROOT,"build","ORProof.Selection","ORProof.QueueWork",
                        "ORProof.QueueSource","ORProof.FamilySource","ORProof.FamilyAudit",
                        "ORProof.TableSource","ORProof.TableWork","ORProof.Audit","ORProof.Expected")
    require(not built.returncode,"E_KERNEL","/build","search and table semantics","failed")
    status,axioms,log = kernel.audited_module(kernel.ROOT,code,names)
    require(status == "accepted","E_PROOF","/comparison","all declarations",status)
    deps = selection.recovery_dependencies(names,log)
    replacement = changes.replacement((search,a,branch),(table,b,dynamic),version,cold=cold)
    replacement["joint"] = dict(module=kernel.digest(code), source_bytes=len(code.encode("utf8")),
                                declarations=len(axioms), recovery=deps)
    return dict(search=dict(compiled=a,execution=branch,queue=info),
                table=dict(compiled=b,execution=dynamic,work=work),
                replacement=replacement,
                proof=dict(toolchain=version,module=kernel.digest(code),axioms=axioms,
                           family="all_binary_selections_with_natural_weights_and_integer_values",
                           theorem="sourcePair", execution="sourceResult", optimum=-info["normalized_lower"],
                           search_source="lean_kernel_frontier", table_source="canonical_lean",
                           search_execution="sourceRun", search_family="searchFamily",
                           problem_translation="trusted_lean_json_elaborator", semantics="decisionMeaning",
                           instance="dataLink", runtime_refinement="open",
                           search_steps="8 * 3^n + 5", search_transitions="3^n",
                           table_work="tableFamilyWork", table_totals="tableTotals", table_worst="tableWorst",
                           table_step_bound="15 + 10*n + 6*n*(W+1)", bit_complexity="open"))


def review(raw, submitted, baseline, *, saved=None, expected=None):
    require(submitted is not None,"E_SCOPE","/candidate","table task manifest","missing")
    scope_proof.check_baseline(freeze.verify,baseline)
    search, first = read(raw)
    table, second = read(submitted)
    refs = [{k:kernel.digest(v) for k,v in doc.items()} for doc in (first,second)]
    binding = dict(scope_proof.binding(raw,submitted,baseline), search=refs[0], table=refs[1])
    if expected is not None:
        require(type(saved) is dict and saved.get("schema") == SCHEMA and saved.get("binding") == binding
                and identity(SCHEMA,saved) == expected, "E_EVIDENCE","/report",
                "original tasks, imports and retained digest","mismatch")
    for k in ("problem","instance","contract","analysis"):
        require(first[k] == second[k],"E_SCOPE","/imports/"+k,"same input bytes","different")
    result = prove(search,table,second["program"].replace("\r\n","\n"),first["program"].replace("\r\n","\n"),
                   cold=expected is not None)
    scope_proof.check_baseline(freeze.verify,baseline)
    result.update(schema=SCHEMA,binding=binding,origin="submitted",acceptance="open",publication="withheld")
    digest = identity(SCHEMA,result)
    require(expected is None or expected == digest,"E_EVIDENCE","/report","identical reconstruction","changed")
    return result,digest


def summarize(result):
    branch, table = (result[k]["execution"] for k in ("search","table"))
    change = result["replacement"]
    local = [change[k]["verification"] for k in ("before","after")]
    edge = change["edge"]["obligations"]
    return dict(optimum=result["proof"]["optimum"], same_point=branch["output"]["point"]==table["output"]["point"],
                **{k:result["proof"][k] for k in ("theorem","execution","semantics","instance",
                                                "search_execution","search_family")},
                replacement=dict(obligations={k:len(ids) for k,ids in edge.items()},
                                 rechecked=[len(w["rechecked"]) for w in local],
                                 reused=[len(w["reused"]) for w in local],
                                 submitted=[w["declaration_attempts"] for w in local],
                                 rejected_modules=[w["rejected"] for w in local],
                                 recovery=list(change["joint"]["recovery"]["roots"])),
                steps=[e["counts"]["steps"] for e in (branch,table)],
                table_work=result["table"]["work"],
                transitions=result["search"]["queue"]["preservation"]["transitions"],
                runtime_refinement="open")


def main(argv=None):
    return scope_proof.main(__doc__,review,summarize,argv)


if __name__ == "__main__":
    raise SystemExit(main())
