"""Restricted call boundary. Arguments are evaluated under current visibility even on cache hits."""
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

from core.math import Diagnostic, fields, identity, loads
from .cost import UNITS

WORKER = Path(__file__).with_name("oracle_worker.py")


def _invoke(payload, path):
    try:
        response = subprocess.run([sys.executable, "-I", "-S", str(WORKER)], input=json.dumps(payload),
                                  capture_output=True, text=True, timeout=5, check=True)
    except subprocess.TimeoutExpired as exc:
        raise Diagnostic("E_ORACLE_TIMEOUT", path, "response within five seconds", "timeout") from exc
    except (subprocess.CalledProcessError, OSError, UnicodeError) as exc:
        raise Diagnostic("E_ORACLE_FAILURE", path, "successful isolated worker", type(exc).__name__) from exc
    try:
        obj = loads(response.stdout)
        fields(obj, path, ("index",))
    except Diagnostic as exc:
        raise Diagnostic("E_ORACLE_ANSWER", path, "one index", "invalid response") from exc
    return obj["index"]


def capability(model, name, path):
    oracle = next((o for o in model.oracles if o.name == name), None)
    if oracle is None:
        raise Diagnostic("E_ORACLE", path, "declared external capability", name)
    if (oracle.signature not in ("argmin.v1", "argmax.v1") or
            set(oracle.guarantees) != {"exact", "first_tie"} or
            set(oracle.failure_exits) != {"failure", "timeout", "invalid_answer"}):
        raise Diagnostic("E_ORACLE", path, "stable exact finite argmin or argmax with failure exits", name)
    charges = dict(oracle.charges)
    if charges.get("solver_calls") != 1 or not set(charges) <= set(UNITS):
        raise Diagnostic("E_CHARGES", path, "one solver call and metered units", charges)
    return oracle


def call(machine, block, env, event):
    slot, name, terms = block.args
    path = block.path
    oracle = capability(machine.task.computation, name, path)
    if len(terms) > 4096:
        raise Diagnostic("E_BUDGET", path, "at most 4096 scores per query", len(terms))
    values = [Fraction(machine.evaluate(term, env)) for term in terms]
    # Conservative control dependencies include all earlier executed input reads.
    # Even a constant payload can leak a branch selected by private data.
    if not machine.observed.issubset(oracle.readable_inputs):
        raise Diagnostic("E_ORACLE_READ", path, list(oracle.readable_inputs), sorted(machine.observed))
    payload = dict(signature=oracle.signature, scores=[[v.numerator, v.denominator] for v in values])
    key = identity("worker-input.v1", [machine.task.computation.id, name, payload])
    cached = block.op == "memo" and key in machine.cache
    event.update(oracle=name, signature=oracle.signature, request=key, dependencies=sorted(machine.observed),
                 phase=machine.meter.phase, cache="hit" if cached else "miss" if block.op == "memo" else "off")
    if block.op == "memo":
        machine.charge("reads", path)
    if cached:
        index, origin = machine.cache[key]
        event.update(origin=origin)
    else:
        event["charges"] = dict(oracle.charges)
        for unit, count in oracle.charges:
            machine.charge(unit, path, count)
        index = _invoke(payload, path)
    # Verify both optimality and tie order in the host. Never trust a worker status.
    select = min if oracle.signature == "argmin.v1" else max
    machine.charge("comparisons", path, len(values) - 1)
    expected = select(range(len(values)), key=values.__getitem__)
    if type(index) is not int or index != expected:
        raise Diagnostic("E_ORACLE_ANSWER", path, expected, index)
    if block.op == "memo" and not cached:
        machine.charge("writes", path)
        machine.cache[key] = index, len(machine.trace) - 1
    machine.charge("writes", path)
    event["index"] = env[slot] = index
