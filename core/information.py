"""Finite, single-decision policies indexed by public signal histories."""
from hashlib import sha256
from itertools import product
import re

from core.math import Diagnostic, fields
from core.semantics import read, require, source_value
from core.wire import FRAME


def revelation(raw):
    """Diagnostic contrast for fixed tasks. The real commitment stays at stage zero."""
    rows = [dict(name=s["name"], rules=[r["rule"] for r in s["rows"]], history=[s["name"]])
            for s in read(raw)["scenarios"]]
    doc = dict(schema="orproof.information.v1", source_sha256=sha256(raw).hexdigest(),
               decision_stage=0, scenarios=rows)
    return bytes(FRAME.encode(doc, "/information"))


def _decode(raw, path):
    require(type(raw) is bytes and raw.isascii(), path, "ASCII JSON", "invalid")
    return FRAME.parse(FRAME.text(raw, path), path)


def _contract(task, raw, info):
    doc = _decode(info, "/information")
    fields(doc, "/information", ("schema", "source_sha256", "decision_stage", "scenarios"))
    require(doc["schema"] == "orproof.information.v1", "/information/schema",
            "orproof.information.v1", doc["schema"])
    digest = sha256(raw).hexdigest()
    require(doc["source_sha256"] == digest, "/information/source_sha256", digest, doc["source_sha256"])
    rows = doc["scenarios"]
    require(type(rows) is list and len(rows) == len(task["scenarios"]),
            "/information/scenarios", "one history per original scenario", "size")
    horizon = None
    for i, (case, row) in enumerate(zip(task["scenarios"], rows)):
        loc = f"/information/scenarios/{i}"
        fields(row, loc, ("name", "rules", "history"))
        require(row["name"] == case["name"], loc+"/name", case["name"], row["name"])
        rules = [r["rule"] for r in case["rows"]]
        require(row["rules"] == rules, loc+"/rules", rules, row["rules"])
        history = row["history"]
        require(type(history) is list and len(history) <= 16 and
                all(type(v) is str and re.fullmatch(r"[A-Za-z0-9_]{1,48}", v) for v in history),
                loc+"/history", "up to 16 public signals", history)
        if horizon is None:
            horizon = len(history)
        require(len(history) == horizon, loc+"/history", horizon, len(history))
    stage = doc["decision_stage"]
    require(type(stage) is int and 0 <= stage <= horizon, "/information/decision_stage",
            [0, horizon], stage)
    return rows, stage, horizon


def _check_policy(raw, rows, stage, feasible):
    actions = _decode(raw, "/policy")
    require(type(actions) is list and len(actions) == len(rows), "/policy",
            "one action per scenario", "size")
    seen = {}
    for i, (r, a) in enumerate(zip(rows, actions)):
        loc = f"/policy/{i}"
        fields(a, loc, ("scenario", "point"))
        name, p = r["name"], a["point"]
        require(a["scenario"] == name, loc+"/scenario", name, a["scenario"])
        require(type(p) is list and all(type(v) is int for v in p) and tuple(p) in feasible[name],
                loc+"/point", "feasible integer point", p)
        prefix = tuple(r["history"][:stage])
        previous = seen.setdefault(prefix, a)
        if previous["point"] != p:
            raise Diagnostic("E_FUTURE", loc+"/point", previous,
                             dict(scenario=name, point=p, visible=list(prefix), stage=stage))
    return actions


def feasible_sets(task, rows):
    domains = [range(v["lo"], v["hi"]+1) for v in task["variables"]]
    feasible = {r["name"]: set() for r in rows}
    for p in product(*domains):
        failed = {v["scenario"] for v in source_value(task, p)[0]}
        for name in feasible.keys() - failed:
            feasible[name].add(p)
    return feasible


def analyze(raw, information, policy=None):
    task = read(raw)
    rows, stage, horizon = _contract(task, raw, information)
    feasible = feasible_sets(task, rows)

    def synthesize(k):
        choices = {}
        for r in rows:
            prefix = tuple(r["history"][:k])
            points = feasible[r["name"]]
            choices[prefix] = choices[prefix] & points if prefix in choices else points
            if not choices[prefix]:
                return None, list(prefix)
        chosen = {u: list(min(ps)) for u, ps in choices.items()}
        return [dict(scenario=r["name"], point=chosen[tuple(r["history"][:k])]) for r in rows], None

    actions = None if policy is None else _check_policy(policy, rows, stage, feasible)
    blocked = None
    for k in range(horizon+1):
        witness, conflict = synthesize(k)
        if witness is not None:
            break
        blocked = conflict
    earliest = k if witness is not None else None
    return dict(schema="orproof.information.receipt.v1", input=sha256(information).hexdigest(),
                horizon=horizon, decision_stage=stage, earliest=earliest, witness=witness,
                blocked_prefix=blocked,
                feasible=earliest is not None and earliest <= stage,
                actions=actions, policy_input=None if policy is None else sha256(policy).hexdigest(),
                scope="single_decision_feasibility", release="withheld")
