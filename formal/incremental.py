"""In-process reuse of identical audited Lean modules, never of program verdicts."""
from copy import deepcopy
from dataclasses import replace
import subprocess

from core.math import Diagnostic, identity
from core.program.implementation import interpreter
from . import loops
from .kernel import ROOT, digest, lake
from .receipts import index, valid_audit


def _projection(program, scalar):
    # Only the scalar translator validates a total score and then erases it
    # from a theorem universal over allowed actions. Retain all other bindings.
    main, *others = program.procedures
    if scalar:
        blocks = tuple(replace(b, args=(*b.args[:3], None, b.args[4])) if b.op == "choose" else b
                       for b in main.blocks)
        main = replace(main, blocks=blocks)
    return identity("translated-cfg.v1", [p.key() for p in (main, *others)])


def _current_version():
    try:
        run = lake(ROOT, "env", "lean", "--version")
        return run.stdout.strip() if not run.returncode else None
    except (OSError, RuntimeError, subprocess.TimeoutExpired):
        return None


def _verified(report, graph, source, pin):
    if (type(report) is not dict or report.get("graph") != graph or report.get("target_source") != source
            or report.get("status") != "kernel_loop_checked" or report.get("program_theorem") != "proved"
            or report.get("diagnostic_goals") != [] or type(report.get("toolchain")) is not str
            or not report["toolchain"].startswith("Lean (version " + pin.split(":v")[-1] + ",")
            or not valid_audit([n["name"] for n in graph["nodes"]], report.get("axioms"))):
        return False
    return report.get("receipt") == index(report)


class Modules:
    """The host selects a trusted translator. No source or graph enters via the protocol."""
    def __init__(self, generate=loops.generate, module="ORProof.Loop"):
        self._generate, self._module = generate, module
        self._previous = None

    def manifest(self):
        return dict(module=self._module, generator=self._generate.__module__,
                    adapter=digest((ROOT/"incremental.py").read_text(encoding="utf8")),
                    toolchain=(ROOT/"lean-toolchain").read_text().strip())

    def clear(self):
        self._previous = None

    def check(self, program, task, rules, *, cold, budget):
        # A receipt is eligible only on consecutive, compatible revisions.
        previous = self._previous
        self.clear()
        if task.trust != "lean":
            return dict(status="open", reason="trust_policy", goals=[], calls=0)
        try:
            graph, source = self._generate(program, task)
        except Diagnostic as exc:
            return dict(status="open", reason="unsupported", diagnostic=exc.record(), goals=[], calls=0)
        scope = graph["scope"]
        if (scope["task"] != task.id or scope["program"] != program.id or
                scope["target_sha256"] != digest(source)):
            raise Diagnostic("E_SCOPE", "/proof", "current translation", scope["rule"])
        scalar = self._generate is loops.generate and task.contract.actions == "all"
        deps = dict(adapter=self.manifest(), task=task.describe(), semantic=interpreter()["id"],
                    rules=identity("rules", rules), rule=scope["rule"], sources=scope["sources"],
                    program=_projection(program, scalar), target=digest(source),
                    claims=[(n["name"], n["formula"], n["dependencies"]) for n in graph["nodes"]])
        key = identity("lean-obligations.v1", deps)
        binding = dict(key=key, graph=identity("loop-graph", graph), subject=scope["subject"],
                       program=program.id, dependencies=deps, root=graph["root"])
        if previous and previous["key"] != key:
            previous = None
        if previous and not cold:
            receipt = previous["receipt"]
            if (identity("live-receipt", receipt) != previous["seal"]
                    or receipt["backend"]["environment"] != _current_version()):
                previous = None
        if previous and not cold:
            self._previous = previous
            outcome = dict(status="proved", calls=0, failed=[], reused_from=previous["program"],
                           receipt=deepcopy(previous["receipt"]))
        elif not budget:
            self._previous = previous
            outcome = dict(status="unknown", calls=0, reason="budget")
        else:
            try:
                report = loops.check_generated(deepcopy(graph), source, self._module)
                if _verified(report, graph, source, deps["adapter"]["toolchain"]):
                    receipt = report["receipt"]
                    outcome = dict(status="proved", calls=1, receipt=receipt, failed=[])
                    if cold:
                        self._previous = previous
                    else:
                        self._previous = dict(key=key, program=program.id, receipt=deepcopy(receipt),
                                              seal=identity("live-receipt", receipt))
                elif (type(report) is dict and report.get("program_theorem") == "open"
                      and report.get("status") in ("unknown", "open", "lean_error",
                                                   "forbidden_axiom", "incomplete_audit")
                      and report.get("graph") == graph and report.get("target_source") == source
                      and report.get("receipt") == index(report)):
                    outcome = dict(status=report["status"], calls=1, receipt=report["receipt"],
                                   failed=report.get("diagnostic_goals", []))
                    if "reason" in report:
                        outcome.update(reason=report["reason"])
                else:
                    outcome = dict(status="unknown", calls=1, reason="invalid_evidence")
            except subprocess.TimeoutExpired:
                outcome = dict(status="unknown", calls=1, reason="backend_timeout")
            except (OSError, RuntimeError):
                outcome = dict(status="unknown", calls=1, reason="backend_error")
        goals = [dict(name=n["name"], id=n["id"], path=n["path"], dependencies=n["dependencies"],
                      status="proved" if outcome["status"] == "proved" else "open")
                 for n in graph["nodes"]]
        # Generation has just checked the current score in its own typed
        # environment, even when the allowed-action theorem was reused.
        scores = [dict(procedure=p.name, path=b.path+"/4", expression=b.args[3].id,
                       status="checked_by_translator", reused=False)
                  for p in program.procedures for b in p.blocks if b.op == "choose"]
        return dict(binding, **outcome, goals=goals, scores=scores, translation="trusted",
                    implementation_refinement="open", complexity="open")
