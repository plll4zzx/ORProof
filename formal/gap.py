"""Rebuild the host, certify each pair independently and retain failed comparisons."""
from core.math import Diagnostic, identity
from core.semantics import lower, reify, require
from core.synthesis.gap import Study, _encoded, search
from core.synthesis.research import replay as compare
from . import kernel
from .semantics import _literal, _typed


def _scan_input(study, execution):
    """Project the allowed indices through the frozen, typed return expression."""
    proc = study.space.seed.program.procedures[0]
    first,choice = proc.blocks[:2]
    original,picked = first.args[0],proc.blocks[2].args[0]
    output = dict(proc.blocks[-1].args)
    slot,extent,guard,score,_ = choice.args
    allowed = [i for i in range(extent.value) if guard.evaluate({slot:i})]
    seed_index = min(allowed,key=lambda i:score.evaluate({slot:i}))
    require(execution["actions"]==[seed_index] and execution["trace"][1]["allowed"]==allowed,
            "/execution","original guard and stable selector",execution["actions"])

    def point(i):
        env = {original:seed_index,picked:i}
        return [output[k].evaluate(env) for k in study.ir.order]
    return point(seed_index),[point(i) for i in allowed]


def _mapped_optimum(lines, theorem, label, evidence):
    """Connect each target optimum to this exact active set in the host."""
    mapped = evidence["reformulation"]
    recipe = mapped["candidate"]["recipe"]
    transfer = mapped["report"]
    raw = _encoded(transfer["target"])
    y,v = transfer["terminal"]["point"],transfer["terminal"]["value"]
    x,l = evidence["witness"]["point"],evidence["value"]
    t,q,p = label+"Source",label+"Target",label+"Plan"
    lines.extend([f"def {t} := restrict host {label}Rows",
                  f"def {p} : FixedMap.Plan := readPlan {_literal(_encoded(recipe).decode('ascii'))}",
                  f"def {q} : Task := readTask {_literal(raw.decode('ascii'))}",
                  f"def {q}IR : Typed := readTyped {_literal(_typed(lower(raw)))}"])
    decide = "(by decide +kernel)"
    theorem(label+"Map", f"FixedMap.wellFormed {t} {p} = true", decide)
    theorem(label+"Rebuild", f"{q} = FixedMap.rebuild {t} {p}", decide)
    theorem(label+"Syntax", f"{q}IR = syntaxOf {q}", decide)
    theorem(label+"Meaning", f"∀ ρ, {q}IR.accepts ρ = safe {q} (assignment {q}.variables ρ) ∧ "
            f"{q}IR.objective.eval ρ = cost {q} (assignment {q}.variables ρ)",
            f"correspondence {q} {q}IR {label}Syntax")
    theorem(label+"Projection", f"FixedMap.forwardOK {t} {q} {p} = true", decide)
    theorem(label+"Recovery", f"FixedMap.backOK {t} {q} {p} = true", decide)
    theorem(label+"Converted", f"FixedMap.convert {p} ({v} : Int) = {l}", decide)
    theorem(label+"TargetBest", f"Claim {q} {y} ({v} : Int)", "certify _ _ _"+(" "+decide)*5)
    theorem(label+"Optimal", f"Claim {t} {x} {l}",
            f"Gap.recovered {t} {q} {p} {y} {x} ({v} : Int) {l} {decide} {decide} "
            f"{label}Projection {label}Recovery {label}TargetBest {decide} {decide}")


def _module(spec, report):
    # Only a fresh in-process search may supply the trace. No archive is elaborated.
    study = Study(spec)
    require(report["parent"]==study.parent,"/parent","same host",report["parent"])
    n,d = study.factor.numerator,study.factor.denominator
    names = ["ORProof.Gap."+name for name in ("global","close","targets","insufficient","scan_spec","scan_ratio")]
    lines = ["""import ORProof.Gap
open ORProof ORProof.Semantics ORProof.Separation
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000""",
             f"def host : Task := readTask {_literal(_encoded(spec['model']).decode('ascii'))}",
             f"def compiled : Task := readTask {_literal(_encoded(reify(study.ir)).decode('ascii'))}",
             f"def typed : Typed := readTyped {_literal(_typed(study.ir))}"]
    decide = "(by decide +kernel)"

    def theorem(name, target, proof):
        names.append(name)
        lines.append(f"theorem {name} : {target} := {proof}")

    theorem("validHost","valid host = true",decide)
    theorem("direction",'host.direction = "minimize"',decide)
    theorem("binding","host = compiled",decide)
    theorem("agrees","typed = syntaxOf host",decide)
    theorem("meaning","∀ ρ, typed.accepts ρ = safe host (assignment host.variables ρ) ∧ "
            "typed.objective.eval ρ = cost host (assignment host.variables ρ)",
            "correspondence host typed agrees")
    checked,scans = {},{}
    if "reformulation" in report["work"]:
        lines.insert(0, "import ORProof.Reformulation")
        names.extend(["ORProof.Gap.recovered","ORProof.FixedMap.lift","ORProof.FixedMap.conclude"])
    for key,row in report["graph"]["nodes"].items():
        if not key.startswith("apply/") or row["status"]!="proved":
            continue
        name = key.split("/")[1]
        evidence = row["evidence"]
        label = "fact"+str(len(checked))
        if "execution" in evidence:
            point,u = evidence["point"],evidence["value"]
            theorem(label,f"Gap.Upper host {point} {u}",
                    f"⟨witness _ _ validHost {decide} {decide}, {decide}⟩")
            proposal = report["graph"]["proposals"][name]
            if proposal["combine_rule"]=="project_cost_and_scan":
                seed,domain = _scan_input(study,evidence["execution"])
                cap = evidence["target"]
                table = label+"Table"
                lines.append(f"def {table} : List Point := {domain}")
                scan = f"Gap.scan host {cap} {seed} {table}"
                theorem(label+"Scan",f"{scan} = {point}",decide)
                theorem(label+"Spec",f"Gap.ScanSpec host {cap} {seed} {table} {point}",
                        f"by rw [← {label}Scan]; exact Gap.scan_spec _ _ _ _")
                scans[name] = dict(result=label+"Scan",behavior=label+"Spec",domain_size=len(domain))
                if u<=cap:
                    via = checked[proposal["edits"]["from_bound"]]
                    theorem(label+"Ratio",f"Gap.Ratio host {point} {n} {d}",
                            f"by rw [← {label}Scan]; exact Gap.scan_ratio _ _ _ _ _ _ _ validHost "
                            f"direction {decide} {decide} {via} {decide} "
                            f"⟨{point}, {decide}, (Gap.hit_iff _ _ _).mp {decide}⟩")
                    scans[name]["ratio"] = label+"Ratio"
        elif "active" in evidence:
            point,l = evidence["witness"]["point"],evidence["value"]
            indices = [study.groups.index(s) for s in evidence["active"]]
            refs = ", ".join(f"(host.scenarios[{i}]'{decide})" for i in indices)
            a = label+"Rows"
            lines.append(f"def {a} : Active := [{refs}]")
            theorem(label+"Scope",f"Admissible host {a}","start _ _"+(" "+decide)*3)
            if "reformulation" in evidence:
                _mapped_optimum(lines,theorem,label,evidence)
            else:
                theorem(label+"Optimal",f"Claim (restrict host {a}) {point} {l}",
                        "certify _ _ _"+(" "+decide)*5)
            theorem(label,f"Gap.Lower host {l}",
                    f"Gap.global _ _ _ _ direction {label}Scope {label}Optimal {decide}")
        else:
            continue
        checked[name] = label

    conclusions = {}
    for r in report["routes"]:
        pair = r["comparison"]
        if "sufficient" not in pair:
            continue
        upper,lower = checked[r["program"]],checked[r["bound"]]
        label = "comparison"+str(len(conclusions))
        u,l = pair["upper"],pair["lower"]
        cap,floor = pair["fixed_lower_max_cost"],pair["fixed_upper_min_bound"]
        theorem(label+"Targets",f"Gap.Targets {u} {l} {n} {d} {cap} {floor}",
                "Gap.targets _ _ _ _ _ _"+(" "+decide)*6)
        if pair["sufficient"]:
            theorem(label,f"Gap.Ratio host {pair['point']} {n} {d}",
                    f"Gap.close _ _ {u} {l} _ _ direction {decide} {decide} {upper} {lower} {decide}")
        else:
            theorem(label,f"¬ ({d} : Int) * {u} ≤ {n} * {l}",
                    f"Gap.insufficient _ _ _ _ {decide}")
        conclusions[r["name"]] = dict(declaration=label,targets=label+"Targets",upper=upper,lower=lower,
                                      claim="ratio" if pair["sufficient"] else "insufficient_pair")
    selected = report["graph"]["goals"]["ratio"]["selected"]
    if selected:
        name = selected.split("/")[1]
        require(conclusions[name]["claim"]=="ratio","/selection","certified ratio",name)
        theorem("selectedRatio",f"Gap.Ratio host {report['graph']['result']['point']} {n} {d}",
                conclusions[name]["declaration"])
    lines.extend(f"run_cmd ORProof.audit `{name}" for name in names)
    return "\n".join(lines)+"\n", names, checked, conclusions, scans


_UNSAVED = object()


def prove(spec, *, replay=_UNSAVED, **options):
    report = _certify(spec, search(spec,**options))
    return report if replay is _UNSAVED else compare(replay,report)


def _certify(spec, report, *, emitted=None):
    """For host-reconstructed traces only. Saved reports never enter the emitter."""
    module,names,checked,conclusions,scans = _module(spec,report)
    if emitted is not None:
        emitted()
    version = kernel.build(kernel.ROOT)
    mapped = "reformulation" in report["work"]
    built = kernel.lake(kernel.ROOT,"build","ORProof.Reformulation" if mapped else "ORProof.Gap")
    if built.returncode:
        raise RuntimeError(built.stdout[-1500:])
    status,axioms,log = kernel.audited_module(kernel.ROOT,module,names)
    if status!="accepted":
        raise Diagnostic("E_KERNEL","/gap","accepted and audited Lean module",log[-1700:])
    require(("selectedRatio" in axioms)==(report["status"]=="awaiting_lean"),"/status","root theorem",report["status"])
    report["status"] = "proved" if "selectedRatio" in axioms else "open"
    files = ["ORProof/"+name+".lean" for name in
             ("Gap","Separation","Semantics","Optimization","Transform","Loop","Audit")]
    if mapped:
        files += ["ORProof/Reformulation.lean","ORProof/FixedMap.lean","../core/synthesis/reformulation.py",
                  "../core/transforms/fixed.py","../core/transforms/lift.py","../core/transforms/model.py"]
    files += ["gap.py","semantics.py","kernel.py","../core/synthesis/gap.py","../core/synthesis/research.py",
              "../core/synthesis/patches.py","../core/program/runtime.py","../core/semantics.py"]
    report["scan_checks"] = scans
    report["proof"] = dict(toolchain=version,module=kernel.digest(module),axioms=axioms,leaves=checked,
                           comparisons=conclusions,scope="instance",runtime_refinement="open",
                           trusted=["host_manifest","json_decode","ir_extraction","module_construction",
                                    "python_execution_and_cost_accounting","candidate_projection"],
                           sources={f:kernel.digest((kernel.ROOT/f).read_text(encoding="utf8")) for f in files})
    report["id"] = identity("gap.report",report)
    return report
