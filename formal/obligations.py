"""Check independent leaves, then compose a closed, audited path theorem."""
from copy import deepcopy

from core.math import Diagnostic, identity
from . import kernel
from .path_goals import Generator
from .receipts import checked_result


def environment():
    version = kernel.build(kernel.ROOT)
    build = kernel.lake(kernel.ROOT,"build","ORProof.Paths")
    if build.returncode:
        raise RuntimeError(build.stdout[-1200:])
    files = ("ORProof/Paths.lean","ORProof/Audit.lean","lean-toolchain","lakefile.toml",
             "lake-manifest.json","kernel.py","loops.py","path_goals.py","obligations.py","receipts.py",
             "../core/program/lower.py","../core/program/draft.py","../core/math/terms.py",
             "../core/contracts/spec.py","../core/problem/__init__.py","../core/analysis/spec.py",
             "../frontends/program_text.py","../core/program/runtime.py","../core/math/data.py",
             "../core/agent_worker.py","../frontends/obligations.py")
    return dict(version=version,sources={f:kernel.digest((kernel.ROOT/f).read_text(encoding="utf8"))
                                        for f in files})


def _declaration(node):
    return f"theorem {node['label']} {node['proposition']} := {node['proof']}\n"


def _batch(header, statements, attempts, dependencies):
    """Never use a theorem from a module with errors, even if its own audit ran."""
    code = header + "".join(statements.values())
    code += "".join(f"run_cmd ORProof.audit `{name}\n" for name in statements)
    names = tuple(statements)
    result = kernel.check_module(kernel.ROOT, code, names)
    status, axioms, log = checked_result(result, names)
    attempts.append(dict(module=kernel.digest(code),declarations=list(names),status=status))
    if status == "unknown":
        raise Diagnostic("E_KERNEL", "/paths", "complete and consistent Lean audit", "invalid_evidence")
    if status=="accepted":
        return axioms
    if status not in ("open","forbidden_axiom") or not axioms:
        raise Diagnostic("E_KERNEL","/paths","auditable Lean obligations",log[-1600:])
    # Audit output is only a hint about which declarations to retry. An error
    # in a tactic can produce a sorryAx placeholder in Lean's error recovery.
    retry = {k:v for k,v in statements.items()
             if type(axioms.get(k)) is list and "sorryAx" not in axioms[k]}
    if not dependencies.keys() <= retry.keys():
        retry.pop("checkedPaths",None)
    if not retry:
        return {}
    if len(retry)==len(statements):
        raise Diagnostic("E_KERNEL","/paths","isolated failed declarations",log[-1600:])
    return _batch(header,retry,attempts,dependencies)


def _key(scope, header, text):
    return identity("paths.dependency.v1",[scope,header,text])


class Prover:
    """Only in-memory, fully accepted declarations may cross revisions."""
    def __init__(self):
        self._accepted = {}

    def check(self, program, task, *, cold=False):
        previous, self._accepted = self._accepted, {}
        subject = program.bind(task)
        header,nodes,definitions,target,proof = Generator(program,task).generate()
        env = environment()
        scope = identity("paths.scope.v1",[env,task.id,task.contract.id,program.problem,
                                           task.computation.id,task.trust])
        prior = {} if cold else previous
        declarations, keys, body = {}, {}, {}
        pending = []
        for node in nodes:
            name = node["label"]
            if node["kind"]=="selector" and (node["hole"] or "unsupported" in node):
                node.update(key=identity("paths.unfilled",[scope,node]),status="blocked")
                pending.append(node["path"])
                continue
            text = _declaration(node)
            if name in declarations and declarations[name]!=text:
                raise Diagnostic("E_CONFLICT",node["path"],"unique theorem identity",name)
            declarations[name] = text
            keys[name] = node["key"] = _key(scope,header,text)
            if node["kind"]!="selector":
                body[name] = text
        complete = definitions+f"theorem checkedPaths {target} := {proof}\n"
        # The all-action theorem does not use an ordering function. Its scope
        # includes the full body and every leaf it references.
        root = _key(scope,header,[body,complete])
        hit = {name:deepcopy(prior[key]) for name,key in keys.items() if key in prior}
        missing = {k:v for k,v in declarations.items() if k not in hit}
        attempts = []
        root_hit = root in prior
        if not root_hit and all(k in missing for k in body):
            missing["checkedPaths"] = complete
        proved = _batch(header,missing,attempts,body) if missing else {}
        ax = {**hit,**proved}
        if root_hit:
            ax["checkedPaths"] = deepcopy(prior[root])
        elif "checkedPaths" not in missing and all(k in ax for k in body):
            # Compose with the actual leaf proofs, not assumed propositions.
            rebuilt = _batch(header,{**body,"checkedPaths":complete},attempts,body)
            if "checkedPaths" not in rebuilt:
                raise Diagnostic("E_KERNEL","/composition","closed paths",list(rebuilt))
            ax.update(rebuilt)
        for node in nodes:
            if "status" in node:
                continue
            name = node["label"]
            node["status"] = "proved" if name in ax else ("blocked" if node["hole"] else "open")
            if node["status"]!="proved":
                pending.append(node["path"])
        paths_ok = "checkedPaths" in ax
        if paths_ok != all(k in ax for k in body):
            raise Diagnostic("E_KERNEL","/composition","all path premises and root",sorted(ax))
        # Publish only the checked dependency closure of this revision. A cold
        # pass may retain matching evidence but cannot seed an incremental run.
        active = {keys[name]: data for name, data in ax.items() if name in keys}
        if paths_ok:
            active[root] = ax["checkedPaths"]
        self._accepted = {key: deepcopy(data) for key, data in active.items()
                          if not cold or previous.get(key) == data}
        # Fixed selectors receive a fresh binding even when the stronger
        # universal theorem can be reused.
        status = ("proved" if paths_ok and not pending else
                  "blocked" if any(n["status"]=="blocked" for n in nodes) else "open")
        return dict(status=status,environment=env,scope=scope,goals=nodes,
                    boundary=dict(quantifier="all_enabled",translation="trusted_python",
                                  runtime_refinement="open",membership=task.algorithm_class.membership),
                    all_paths=dict(status="proved" if paths_ok else "open",key=root,formula=target,
                                   definitions=definitions,dependencies=list(body)),
                    delivery=dict(subject=subject.id,actions=task.contract.actions,selector=subject.selector,
                                  dependencies=[root,*[n["key"] for n in nodes if n["kind"]=="selector"]]),
                    pending=sorted(set(pending)),axioms=ax,
                    work=dict(calls=len(attempts),modules=attempts,hits=sorted(hit),root_hit=root_hit))
