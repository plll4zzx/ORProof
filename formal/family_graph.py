"""Check a host-reviewed proof package against freshly compiled typed programs."""
import re

from core.math import fields, identity
from core.revision import require
from core.wire import MODULE, REPORT
from formal import family_goal, kernel, stack_paths
from formal.expected import literal
from formal.stack_machine import Encode

LIB = kernel.ROOT.parent / "library/p7"
CONTEXT = ("scope", "parameter_order", "decision_order", "selector", "actions", "direction", "units")
IMPORTS = ("problem", "contract", "analysis", "library")
ROOTS = {"sourceOptimal": "sourceStatement", "translation": "encodingGoal", "checked": "reportGoal"}
LINKS = {"termination": "finite_report", "exit_coverage": "unique_checked_report",
         "feasibility": "feasible_answer", "quality": "global_optimum"}
MODULES = ("ORProof.StackDecode", "ORProof.FamilyAudit", "ORProof.StackMachine", "ORProof.Audit",
           "ORProof.FamilySource")


BRANCH = "orproof.branch-family.v1"


def ratio_package(profile):
    return profile["namespace"]+".sourceRatio" in profile["declarations"]


def roots(profile):
    names = dict(ROOTS)
    if ratio_package(profile):
        names["sourceRatio"] = names.pop("sourceOptimal")
    if profile["target"]:
        names["contract"] = "expected"
    return names


SCALAR = "@scalar"
SCALAR_PIN = "0ba0c0754ce67e7379ae9bc514c4bdf422cc56032c1e927a7cc95cf1f09ddab5"


def _read(filename, suffix, expected):
    require(type(filename) is str and re.fullmatch(r"[a-zA-Z0-9_]+", filename.removesuffix(suffix))
            and filename.endswith(suffix), "E_SCOPE", "/profile", "local library file", filename)
    path = LIB / filename
    require(not path.is_symlink(), "E_SCOPE", "/profile", "regular library file", filename)
    body = MODULE.read(path, "/profile").replace("\r\n", "\n")
    require(kernel.digest(body) == expected, "E_VERSION", "/profile", "reviewed source", filename)
    return body


def scalar_profile(current):
    """Route by typed control flow and guarantee. All Lean sources are pinned by the kit."""
    index = current.index()
    kind = current.analysis.guarantee.kind
    require(index["scope"] == "family" and index["actions"] == "all" and
            kind in ("optimal", "ratio") and not family_goal.branching(current)
            and not index["transform_refs"] and not index["editable_nodes"],
            "E_CAPABILITY", "/task", "direct deterministic optimal or ratio family without edit sites", "unsupported")
    kit = MODULE.parse(_read("ScalarKit.json", ".json", SCALAR_PIN), "/kit")
    require(kit["schema"] == "orproof.scalar-kit.v1", "E_SCHEMA", "/kit", "scalar kit", "invalid")
    procs = current.revision.program.procedures
    loops = sum(b.op == "while" for proc in procs for b in proc.blocks)
    require(not loops or (loops == 1 and len(procs) == 1), "E_CAPABILITY", "/program",
            "straight-line control flow or one top-level loop", loops)
    route = kit["routes"]["loop" if loops else "direct"]
    source = route.pop("entries")[kind]
    root = "sourceOptimal" if kind == "optimal" else "sourceRatio"
    route["declarations"].extend(route["namespace"]+"."+k for k in (root, "translation", "checked"))
    profile = dict(route, source=source,
                   context={k:index[k] for k in CONTEXT},
                   imports={k:index["source_refs"][k]["sha256"] for k in IMPORTS})
    context(profile, index)
    return profile, identity("orproof.scalar-profile.v1", profile)


def scalar_package(current, pin):
    profile, actual = scalar_profile(current)
    require(pin == actual, "E_VERSION", "/profile", "same kit, imports and context", "mismatch")
    return _bundle(profile)


def package(name, pin):
    """The operator pins executable Lean sources independently of both task and receipt."""
    profile = MODULE.parse(_read(name, ".json", pin), "/profile")
    return _bundle(profile)


def _bundle(profile):
    fields(profile, "/profile", ("schema", "namespace", "modules", "context", "imports", "target",
                                 "proof", "source", "declarations", "links"))
    fields(profile["context"], "/context", CONTEXT)
    fields(profile["imports"], "/imports", IMPORTS)
    ns, names, modules = profile["namespace"], profile["declarations"], profile["modules"]
    target_ref = profile["target"]
    if target_ref is not None:
        fields(target_ref, "/target", ("file", "sha256"))
    require(profile["schema"] in ("orproof.stack-family.v2", BRANCH) and type(ns) is str and kernel.NAME.fullmatch(ns)
            and type(names) is list and kernel.valid_declarations(names)
            and ratio_package(profile) != (ns+".sourceOptimal" in names)
            and all(ns+"."+k in names for k in roots(profile))
            and type(modules) is list and all(type(k) is str and re.fullmatch(r"ORProof\.\w+", k) for k in modules)
            and type(profile["proof"]) is list and (not target_ref or profile["proof"])
            and type(profile["links"]) is dict and (not profile["links"] or
                 (target_ref and set(profile["links"]) == {"budget"} and
                  profile["links"]["budget"] in ("event_count_bounds", "event_count_exact"))),
            "E_SCHEMA", "/profile", "complete stack proof package", "invalid")

    def fragment(ref):
        fields(ref, "/source", ("file", "sha256"))
        return _read(ref["file"], ".lean", ref["sha256"])

    target = fragment(target_ref) if target_ref else ""
    fragments = []
    for ref in profile["proof"]:
        lines = fragment(ref).splitlines()
        while lines and lines[0].startswith("import "):
            module = lines.pop(0)[7:]
            require(module in (*MODULES, *modules), "E_SCOPE", "/modules", "reviewed import", module)
        fragments.append("\n".join(lines))
    fragments.append(fragment(profile["source"]))
    return profile, target, fragments


def context(profile, index):
    roots = {g["kind"] for g in index["goals"] if "path" not in g}
    require(not index["transform_refs"] and (profile["links"].keys() | LINKS.keys()) <= roots and
            profile["context"] == {k:index[k] for k in CONTEXT} and
            profile["imports"] == {k:index["source_refs"][k]["sha256"] for k in IMPORTS},
            "E_SCOPE", "/profile", "reviewed original problem, contract, analysis and units", "mismatch")


def _sections(bundle, current, execution):
    profile, target, fragments = bundle
    ns, names = profile["namespace"], profile["declarations"]
    require(ratio_package(profile) == (current.analysis.guarantee.kind == "ratio"),
            "E_SCOPE", "/profile", "proof root matching original guarantee", "mismatch")
    branch = profile["schema"] == BRANCH
    require(branch == family_goal.branching(current), "E_SCOPE", "/profile",
            "proof mode matching submitted control flow", "mismatch")
    encoder = stack_paths.Encode(current) if branch else Encode(current)
    require(execution["program"] == current.revision.program.id and execution["instance"] == current.instance.id
            and execution["subject"] == current.revision.program.bind(current.analysis).id
            and execution["status"] in ("execution_checked", "counterexample") and (branch or not execution["actions"]),
            "E_EVIDENCE", "/execution", "completed default execution", "mismatch")
    require(0 < len(execution["trace"]) <= 1024, "E_BUDGET", "/trace", "1..1024 steps", len(execution["trace"]))
    if branch:
        # Only the default invocation was recorded by task.execute. The universal
        # goal checks every allowed edge independently of this singleton bundle.
        events = REPORT.encode(encoder.bundle([execution], 0), "/execution").decode()
        observed = f"StackPaths.Bundle := readStackPaths {literal(events)}"
        claim = "StackPaths.Certified submitted false observed"
    else:
        events = REPORT.encode(encoder.report(execution), "/execution").decode()
        observed = f"Report := readStackReport {literal(events)}"
        claim = "check submitted observed = true"
    header = [f"import {module}" for module in (*MODULES, *profile["modules"])]
    data = f"""
namespace {ns}
open StackMachine
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
{family_goal.goals(current, ns, branch=branch)}
{target}
end {ns}
"""
    # The last proof file and the source bridge can refer to this observation.
    observation = f"""
namespace {ns}
open StackMachine
def encoded : Program := {encoder.model()}
def observed : {observed}
def encodingGoal : Prop := submitted = encoded
def reportGoal : Prop := {claim}
end {ns}
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
"""
    audited = "[" + ",".join("`"+name for name in names) + "]"
    checks = [f"run_cmd ORProof.familyAudit `{ns}.{goal} `{ns}.{proof} {audited}"
              for proof, goal in roots(profile).items()]
    return "\n".join(header), data, fragments, observation, checks


def assemble(sections, skip=0):
    header, data, fragments, observation, checks = sections
    remaining = fragments[skip:]
    return "\n".join([header, data, *remaining[:-2], observation, *remaining[-2:], *checks])


def generate(bundle, current, execution):
    return assemble(_sections(bundle, current, execution))


def dependencies(profile, log):
    names = profile["declarations"]
    expected = {profile["namespace"]+"."+k for k in roots(profile)}
    return read_closures(names,expected,log)


def read_closures(names, expected, log):
    """Read one canonical dependency list per root from a successful audit."""
    require(kernel.valid_declarations(names) and expected and set(expected) <= set(names),
            "E_EVIDENCE", "/closure", "audited roots", "missing")
    closures = {}
    for line in log.splitlines():
        if not line.lstrip().startswith("ORPROOF_CLOSURE"):
            continue
        tag, _, rest = line.partition(" ")
        key, sep, raw = rest.partition(" ")
        used = raw.split(",") if raw else []
        require(tag == "ORPROOF_CLOSURE" and sep and key in expected and key not in closures and key not in used and
                used == [n for n in names if n in used], "E_EVIDENCE", "/closure", "audited names", key)
        closures[key] = used
    require(closures.keys() == set(expected), "E_EVIDENCE", "/closure", "complete dependency lists", "missing")
    return closures


def graph(bundle, current, execution, proof, version, *, session=None, details=False):
    profile = bundle[0]
    index = current.index()
    context(profile, index)
    require(proof["task"] == current.task_ref and proof["revision"] == index["revision_ref"]
            and proof["subject"] == index["subject_ref"] and proof["instance"] == current.instance.id,
            "E_EVIDENCE", "/proof", "same revision and subject", "mismatch")
    nodes = {g["id"]:dict(g, local=[]) for g in index["goals"]}
    for leaf in proof.get("local", {}).get("goals", []):
        nodes[leaf["obligation"]]["local"].append({k:leaf[k] for k in ("site", "key", "status")})
    sections = _sections(bundle, current, execution)
    source = assemble(sections)
    if session is None:
        status, axioms, log = kernel.audited_module(kernel.ROOT, source, profile["declarations"])
    else:
        status, axioms, log = session.check(sections, profile, current, version)
    branch = profile["schema"] == BRANCH
    receipt = dict(task=current.task_ref, revision=current.id, parent=index["parent"],
                   subject=index["subject_ref"], program=index["program_ref"],
                   typed=identity("stack-machine.keys", Encode(current).keys()),
                   record=identity("stack-machine.run", execution), instance_proof=proof["id"],
                   module=kernel.digest(source), toolchain=version, kernel=status,
                   scope="typed_stack_family", translation="host_parser_cfg",
                   **{family_goal.goal_field(current):family_goal.description(current, branch=branch)},
                   runtime_refinement="open", acceptance="open", goals=nodes)
    if branch:
        receipt.update(execution_scope="preferred_path", family_paths="all")
    if details:
        receipt["execution_counts"] = execution["counts"]
        if status != "accepted":
            receipt["diagnostic_audit"] = axioms
    if status != "accepted":
        family_goal.diagnose(current, log)
        failed = sorted(k for k,v in axioms.items() if not kernel.APPROVED_AXIOMS.issuperset(v))
        require(status in ("open", "forbidden_axiom") and failed and
                set(axioms) == set(profile["declarations"]) and
                all(set(v) <= kernel.APPROVED_AXIOMS | {"sorryAx"} for v in axioms.values()),
                "E_KERNEL", "/family", "complete audit or failed proof obligations", status)
        return dict(receipt, status="open", failed_declarations=failed)
    closure = dependencies(profile, log)
    links = LINKS
    if branch:
        links = dict(links, termination="finite_tree", exit_coverage="all_legal_paths")
    theorem = profile["namespace"]+".sourceOptimal"
    if ratio_package(profile):
        theorem = profile["namespace"]+".sourceRatio"
        links = dict(links, quality="multiplicative_ratio", reference_validity="nonnegative_"+current.analysis.guarantee.reference)
    for node in nodes.values():
        if "path" in node:
            continue
        if node["kind"] in links:
            node["family"] = dict(theorem=theorem, aspect=links[node["kind"]])
        elif node["kind"] in profile["links"]:
            node["family"] = dict(theorem=profile["namespace"]+".contract", aspect=profile["links"][node["kind"]])
    return dict(receipt, status="proved", theorem=theorem, axioms=axioms, dependencies=closure)
