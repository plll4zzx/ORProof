"""Typed bidirectional search. A match is a proposal, never an authenticated fact."""
from collections import defaultdict
from dataclasses import dataclass
from types import MappingProxyType
from typing import Optional

from core.math import Diagnostic, fields, identity


def _variable(x):
    return type(x) is str and x.startswith("$")


def _check(value, sort, path):
    if sort == "Nat":
        valid = type(value) is int and value >= 0
    elif sort == "Direction":
        valid = value in ("minimize", "maximize")
    else:
        valid = type(value) is str and bool(value) and not _variable(value)
    if not valid:
        raise Diagnostic("E_SORT", path, sort, value)


def _strings(values, path):
    if type(values) is not list or any(type(x) is not str or not x for x in values):
        raise Diagnostic("E_TYPE", path, "list of strings", values)
    return tuple(values)


@dataclass(frozen=True)
class Entry:
    ref: str
    revision: str
    kind: str
    binders: tuple
    premises: tuple
    conclusion: tuple
    generator: str
    theorem_ref: Optional[str]
    source: str
    examples: tuple
    counterexamples: tuple
    dependencies: tuple


def _unify(pattern, ground, env):
    if pattern[0] != ground[0]:
        return None
    out = dict(env)
    for term, value in zip(pattern[1:], ground[1:]):
        if _variable(term):
            if out.setdefault(term, value) != value:
                return None
        elif term != value:
            return None
    return out


def _apply(atom, env):
    return [env.get(x, x) for x in atom]


class Catalog:
    """Exact predicate indexes over immutable declarations with explicit withdrawals."""
    def __init__(self, spec, withdrawn=()):
        fields(spec, "", ("schema", "predicates", "entries"))
        if spec["schema"] != "orproof.catalog.v1":
            raise Diagnostic("E_SCHEMA", "/schema", "orproof.catalog.v1", spec["schema"])
        if type(spec["predicates"]) is not dict or type(spec["entries"]) is not list:
            raise Diagnostic("E_TYPE", "", "predicate object and entry list", "malformed catalog")
        signatures = {}
        for name, sorts in spec["predicates"].items():
            if not name.isidentifier():
                raise Diagnostic("E_NAME", "/predicates", "identifier", name)
            signatures[name] = _strings(sorts, f"/predicates/{name}")
        self.signatures = MappingProxyType(signatures)
        entries = {}
        forward, reverse = defaultdict(set), defaultdict(set)
        for i, raw in enumerate(spec["entries"]):
            path = f"/entries/{i}"
            entry = self._read(raw, path)
            if entry.ref in entries:
                raise Diagnostic("E_DUPLICATE", path, "unique entry and version", entry.ref)
            entries[entry.ref] = entry
            for atom in entry.premises:
                forward[atom[0]].add(entry.ref)
            reverse[entry.conclusion[0]].add(entry.ref)
        self.entries = MappingProxyType(entries)
        self._forward, self._reverse = forward, reverse
        self.withdrawn = frozenset(withdrawn)
        for ref in self.withdrawn:
            if ref not in entries:
                raise Diagnostic("E_ENTRY", "/withdrawn", "known version", ref)
        self._blocked = {}
        for ref in entries:
            self._blockers(ref, ())

    def atom(self, value, path="/query", binders=None):
        if (type(value) not in (list, tuple) or not value or type(value[0]) is not str
                or value[0] not in self.signatures):
            raise Diagnostic("E_PREDICATE", path, list(self.signatures), value)
        signature = self.signatures[value[0]]
        if len(value) - 1 != len(signature):
            raise Diagnostic("E_ARITY", path, len(signature), len(value) - 1)
        for i, (term, sort) in enumerate(zip(value[1:], signature), 1):
            if binders is not None and _variable(term):
                if binders.get(term) != sort:
                    raise Diagnostic("E_BINDER", f"{path}/{i}", sort, term)
            else:
                _check(term, sort, f"{path}/{i}")
        return tuple(value)

    def _read(self, row, path):
        fields(row, path, ("id", "version", "kind", "binders", "premises", "conclusion",
                           "generator", "theorem_ref", "source", "examples", "counterexamples", "dependencies"))
        theorem = row["theorem_ref"]
        if (row["kind"] == "lemma" or theorem is not None) and (type(theorem) is not str or not theorem):
            raise Diagnostic("E_THEOREM", path + "/theorem_ref", "named proof reference", theorem)
        for key in ("id", "version", "generator", "source"):
            if type(row[key]) is not str or not row[key] or "@" in row[key] and key in ("id", "version"):
                raise Diagnostic("E_NAME", path + "/" + key, "nonempty metadata", row[key])
        if row["kind"] not in ("algorithm", "lemma", "method", "conjecture", "observation"):
            raise Diagnostic("E_KIND", path + "/kind", "declaration kind, not a proof status", row["kind"])
        if row["kind"] == "method" and theorem is not None:
            raise Diagnostic("E_METHOD", path + "/theorem_ref", "no proof authority", theorem)
        binders = row["binders"]
        if type(binders) is not dict or type(row["premises"]) is not list:
            raise Diagnostic("E_TYPE", path, "binder map and premise list", "malformed entry")
        premises = tuple(self.atom(p, f"{path}/premises/{i}", binders) for i, p in enumerate(row["premises"]))
        conclusion = self.atom(row["conclusion"], path + "/conclusion", binders)
        used = {x for atom in (*premises, conclusion) for x in atom[1:] if _variable(x)}
        if used != set(binders):
            raise Diagnostic("E_BINDER", path + "/binders", sorted(used), list(binders))
        ref = row["id"] + "@" + row["version"]
        return Entry(ref, identity("entry.v1", [row, {a[0]: self.signatures[a[0]]
                                                      for a in (*premises, conclusion)}]),
                     row["kind"], tuple(sorted(binders.items())), premises, conclusion,
                     row["generator"], theorem, row["source"], _strings(row["examples"], path + "/examples"),
                     _strings(row["counterexamples"], path + "/counterexamples"),
                     _strings(row["dependencies"], path + "/dependencies"))

    def _blockers(self, ref, trail):
        if ref in self._blocked:
            return self._blocked[ref]
        if ref in trail or ref not in self.entries:
            raise Diagnostic("E_DEPENDENCY", "/dependencies", "acyclic, known versions", [*trail, ref])
        entry = self.entries[ref]
        blocked = set()
        if ref in self.withdrawn or entry.kind in ("conjecture", "observation"):
            blocked.add(ref)
        for dep in entry.dependencies:
            blocked.update(self._blockers(dep, (*trail, ref)))
        self._blocked[ref] = tuple(sorted(blocked))
        return self._blocked[ref]

    def bind_lemma(self, ref, generator, theorem, facts, goal, substitution, *, absent=()):
        """Match the trusted adapter's full signature before considering partial evidence."""
        def candidates(rows):
            return [m for m in self.search(rows, goal) if m["entry"] == ref]

        matches = candidates(facts)
        if len(matches) != 1:
            raise Diagnostic("E_BINDING", "/entry", "one matching registered theorem", ref)
        match = matches[0]
        if (match["kind"] != "lemma" or match["theorem_ref"] != theorem
                or match["generator"] != generator or match["dependencies"]
                or match["outstanding"] or match["unbound"] or match["substitution"] != substitution
                or match["matched"] != [list(f) for f in facts]):
            raise Diagnostic("E_BINDING", "/entry", "exact registered premises and substitution", ref)
        if not absent:
            return match
        partial = candidates([f for f in facts if f[0] not in absent])
        if len(partial) != 1 or not partial[0]["outstanding"]:
            raise Diagnostic("E_BINDING", "/entry", "explicit outstanding premises", ref)
        return partial[0]

    def search(self, facts, goal=None):
        if type(facts) not in (tuple, list):
            raise Diagnostic("E_TYPE", "/facts", "ground predicate list", type(facts).__name__)
        known = {self.atom(f, f"/facts/{i}") for i, f in enumerate(facts)}
        index = defaultdict(list)
        for f in sorted(known):
            index[f[0]].append(f)
        if goal is not None:
            goal = self.atom(goal)
            refs = self._reverse.get(goal[0], ())
        else:
            refs = {ref for kind in index for ref in self._forward.get(kind, ())}
        results = []
        for ref in sorted(refs):
            entry = self.entries[ref]
            start = {} if goal is None else _unify(entry.conclusion, goal, {})
            if start is None:
                continue
            # Preserve partial matches, including conflicting alternatives.
            states = {tuple(sorted(start.items()))}
            for premise in entry.premises:
                for items in tuple(states):
                    for atom in index[premise[0]]:
                        match = _unify(premise, atom, items)
                        if match is not None:
                            states.add(tuple(sorted(match.items())))
                        if len(states) > 4096:
                            raise Diagnostic("E_BUDGET", "/facts", "at most 4096 substitutions", ref)
            for items in sorted(states):
                if any(set(items) < set(other) for other in states):
                    continue
                env = dict(items)
                met, missing = [], []
                for premise in entry.premises:
                    fact = _apply(premise, env)
                    (met if tuple(fact) in known else missing).append(fact)
                if goal is None and not met:
                    continue
                unbound = [var for var, _ in entry.binders if var not in env]
                status = ("withdrawn" if ref in self.withdrawn else "suggestion_only" if self._blocked[ref]
                          else "missing_premises" if missing or unbound
                          else "proposal_only" if entry.kind == "method" else "requires_replay")
                results.append(dict(entry=ref, revision=entry.revision, kind=entry.kind,
                                    substitution=env, unbound=unbound, conclusion=_apply(entry.conclusion, env),
                                    matched=met, outstanding=missing, blockers=self._blocked[ref],
                                    status=status, generator=entry.generator, theorem_ref=entry.theorem_ref,
                                    source=entry.source,
                                    examples=entry.examples, counterexamples=entry.counterexamples,
                                    dependencies=entry.dependencies))
        return results
