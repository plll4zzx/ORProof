"""Check a host-reviewed proof package against freshly compiled deterministic programs."""
import re

from core.math import fields, identity
from core.revision import require
from core.wire import MODULE, REPORT
from formal import kernel
from formal.expected import literal
from formal.stack_machine import Encode

LIB = kernel.ROOT.parent / "library/p7"
CONTEXT = ("scope", "parameter_order", "decision_order", "selector", "actions", "direction", "units")
IMPORTS = ("problem", "contract", "analysis", "library")
ROOTS = {"contract": "expected", "translation": "encodingGoal", "checked": "reportGoal"}
MODULES = ("ORProof.StackDecode", "ORProof.FamilyAudit", "ORProof.StackMachine", "ORProof.Audit")


def package(name, pin):
    """The operator pins executable Lean sources independently of both task and receipt."""
    def read(filename, suffix, expected):
        require(type(filename) is str and re.fullmatch(r"[a-zA-Z0-9_]+", filename.removesuffix(suffix))
                and filename.endswith(suffix), "E_SCOPE", "/profile", "local library file", filename)
        path = LIB / filename
        require(not path.is_symlink(), "E_SCOPE", "/profile", "regular library file", filename)
        body = MODULE.read(path, "/profile").replace("\r\n", "\n")
        require(kernel.digest(body) == expected, "E_VERSION", "/profile", "reviewed source", filename)
        return body

    profile = MODULE.parse(read(name, ".json", pin), "/profile")
    fields(profile, "/profile", ("schema", "namespace", "modules", "context", "imports", "target",
                                 "proof", "declarations", "links"))
    fields(profile["context"], "/context", CONTEXT)
    fields(profile["imports"], "/imports", IMPORTS)
    ns, names, modules = profile["namespace"], profile["declarations"], profile["modules"]
    require(profile["schema"] == "orproof.stack-family.v1" and type(ns) is str and kernel.NAME.fullmatch(ns)
            and type(names) is list and kernel.valid_declarations(names)
            and all(ns+"."+k in names for k in ROOTS)
            and type(modules) is list and all(type(k) is str and re.fullmatch(r"ORProof\.\w+", k) for k in modules)
            and type(profile["proof"]) is list and profile["proof"]
            and type(profile["links"]) is dict and profile["links"]
            and all(type(v) is str and v for v in profile["links"].values()),
            "E_SCHEMA", "/profile", "complete stack proof package", "invalid")

    def fragment(ref):
        fields(ref, "/source", ("file", "sha256"))
        return read(ref["file"], ".lean", ref["sha256"])

    target = fragment(profile["target"])
    fragments = []
    for ref in profile["proof"]:
        lines = fragment(ref).splitlines()
        while lines and lines[0].startswith("import "):
            module = lines.pop(0)[7:]
            require(module in (*MODULES, *modules), "E_SCOPE", "/modules", "reviewed import", module)
        fragments.append("\n".join(lines))
    return profile, target, fragments


def context(profile, index):
    roots = {g["kind"] for g in index["goals"] if "path" not in g}
    require(not index["transform_refs"] and profile["links"].keys() <= roots and
            profile["context"] == {k:index[k] for k in CONTEXT} and
            profile["imports"] == {k:index["source_refs"][k]["sha256"] for k in IMPORTS},
            "E_SCOPE", "/profile", "reviewed original problem, contract, analysis and units", "mismatch")


def generate(bundle, current, execution):
    profile, target, fragments = bundle
    ns, names = profile["namespace"], profile["declarations"]
    encoder = Encode(current)
    require(execution["program"] == current.revision.program.id and execution["instance"] == current.instance.id
            and execution["subject"] == current.revision.program.bind(current.analysis).id
            and execution["status"] in ("execution_checked", "counterexample") and not execution["actions"],
            "E_EVIDENCE", "/execution", "completed deterministic execution", "mismatch")
    require(0 < len(execution["trace"]) <= 1024, "E_BUDGET", "/trace", "1..1024 steps", len(execution["trace"]))
    keys = REPORT.encode(encoder.keys(), "/keys").decode()
    events = REPORT.encode(encoder.report(execution), "/execution").decode()
    raw = dict(current.documents)["instance"]
    header = [f"import {module}" for module in (*MODULES, *profile["modules"])]
    data = f"""
namespace {ns}
open StackMachine
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
def submitted : Program := readStackMachine {literal(keys)} {literal(raw)}
{target}
end {ns}
"""
    # Keep instance names out of the library lemmas. Only the last fragment
    # binds a proof to the submitted code, its encoding and an observed report.
    observation = f"""
namespace {ns}
open StackMachine
def encoded : Program := {encoder.model()}
def observed : Report := readStackReport {literal(events)}
def encodingGoal : Prop := submitted = encoded
def reportGoal : Prop := check submitted observed = true
end {ns}
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
"""
    audited = "[" + ",".join("`"+name for name in names) + "]"
    checks = [f"run_cmd ORProof.familyAudit `{ns}.{goal} `{ns}.{proof} {audited}"
              for proof, goal in ROOTS.items()]
    return "\n".join([*header, data, *fragments[:-1], observation, fragments[-1], *checks])


def dependencies(profile, log):
    names = profile["declarations"]
    roots = {profile["namespace"]+"."+k for k in ROOTS}
    closures = {}
    for line in log.splitlines():
        if not line.startswith("ORPROOF_CLOSURE "):
            continue
        _, key, raw = line.split(" ", 2)
        used = raw.split(",") if raw else []
        require(key in roots and key not in closures and key not in used and
                used == [n for n in names if n in used], "E_EVIDENCE", "/closure", "audited names", key)
        closures[key] = used
    require(closures.keys() == roots, "E_EVIDENCE", "/closure", "three complete dependency lists", "missing")
    return closures


def graph(bundle, current, execution, proof, version):
    profile = bundle[0]
    index = current.index()
    context(profile, index)
    require(proof["task"] == current.task_ref and proof["revision"] == index["revision_ref"]
            and proof["subject"] == index["subject_ref"] and proof["instance"] == current.instance.id,
            "E_EVIDENCE", "/proof", "same revision and subject", "mismatch")
    nodes = {g["id"]:dict(g, local=[]) for g in index["goals"]}
    for leaf in proof.get("local", {}).get("goals", []):
        nodes[leaf["obligation"]]["local"].append({k:leaf[k] for k in ("site", "key", "status")})
    source = generate(bundle, current, execution)
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, profile["declarations"])
    receipt = dict(task=current.task_ref, revision=current.id, parent=index["parent"],
                   subject=index["subject_ref"], program=index["program_ref"],
                   typed=identity("stack-machine.keys", Encode(current).keys()),
                   record=identity("stack-machine.run", execution), instance_proof=proof["id"],
                   module=kernel.digest(source), toolchain=version, kernel=status,
                   scope="typed_stack_family", translation="host_parser_cfg_and_problem",
                   runtime_refinement="open", acceptance="open", goals=nodes)
    if status != "accepted":
        failed = sorted(k for k,v in axioms.items() if not kernel.APPROVED_AXIOMS.issuperset(v))
        require(status in ("open", "forbidden_axiom") and failed and
                set(axioms) == set(profile["declarations"]) and
                all(set(v) <= kernel.APPROVED_AXIOMS | {"sorryAx"} for v in axioms.values()),
                "E_KERNEL", "/family", "complete audit or failed proof obligations", status)
        return dict(receipt, status="open", failed_declarations=failed)
    closure = dependencies(profile, log)
    theorem = profile["namespace"]+".contract"
    for node in nodes.values():
        if "path" not in node and node["kind"] in profile["links"]:
            node["family"] = dict(theorem=theorem, aspect=profile["links"][node["kind"]])
    return dict(receipt, status="proved", theorem=theorem, axioms=axioms, dependencies=closure)
