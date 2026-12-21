"""Host-owned checkpoints for goal-directed weighted-cover research."""
from pathlib import Path

from core.knowledge import Catalog
from core.math import Diagnostic, identity, load
from core.synthesis.attempts import Attempts
from formal.kernel import digest
from library.cover_discovery import CATALOG, _scope, discover


def _sources():
    root = Path(__file__).resolve().parents[1]
    paths = [root/s for s in ("formal/lean-toolchain", "formal/lakefile.toml", "formal/lake-manifest.json",
                              "examples/analysis/offline.json", "examples/research/round.orp",
                              "examples/research/dual.orp", "library/cover_methods.json")]
    for folder in ("core", "formal", "frontends", "library"):
        paths.extend(p for p in (root/folder).rglob("*.py") if ".lake" not in p.parts)
    paths.extend((root/"formal/ORProof").rglob("*.lean"))
    return identity("cover.sources", {p.relative_to(root).as_posix(): digest(p.read_text(encoding="utf8"))
                                      for p in paths})


def advance(data, goal, state, *, budget, steps=None, expected=None, inspect=False, absent=(), withdraw=()):
    if inspect and steps is not None:
        raise Diagnostic("E_SCOPE", "/steps", "no steps on inspection", steps)
    if steps is not None and (type(steps) is not int or steps < 1):
        raise Diagnostic("E_BUDGET", "/steps", "positive attempt increment", steps)
    for refs in (absent, withdraw):
        if (type(refs) not in (tuple, list) or any(type(r) is not str or not r for r in refs)
                or len(set(refs)) != len(refs)):
            raise Diagnostic("E_ENTRY", "/withdraw", "distinct version or rule names", "invalid")
    instance, target = _scope(data, goal)
    Catalog(load(CATALOG), withdrawn=absent)
    manifest = dict(schema="orproof.cover-session.v1", task=instance.id, target=target,
                    input=identity("cover.input", data), goal=identity("cover.goal", goal),
                    sources=_sources(), absent=sorted(absent), withdraw=sorted(withdraw))
    meter = Attempts(state, manifest, budget, expected=expected, inspect=inspect)

    def run(limit, work):
        return discover(data, goal, budget=limit, absent=absent, withdraw=withdraw, meter=work)

    result = meter.advance(run, steps)
    if not inspect:
        session = result["session"]
        more = result["frontier"] or result["discovery"]["frontier"]
        session["phase"] = ("paused" if session["remaining"] else "exhausted") if more else "finished"
    return result
