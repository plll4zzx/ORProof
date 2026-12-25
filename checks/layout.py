"""Inventory source roles and static Python dependencies without importing experiments."""
import ast
from collections import Counter
from importlib.util import resolve_name
from itertools import chain
import json
from pathlib import Path

from .freeze import ROOT, inventory

ROLES = {
    "orproof": "public", "core": "semantics", "formal": "proof",
    "library": "library", "frontends": "frontend", "checks": "audit",
    "examples": "example", "tests": "test", "benchmarks": "benchmark",
    "experiments": "experiment", "archive": "archive", "legacy": "prototype",
    "docs": "documentation", "scripts": "tooling",
}


def role(name, aliases):
    if name.startswith(("docs/legacy/", "checks/acceptance/evidence/", "tests/p7/receipts/")):
        return "archive"
    if name.startswith("tests/p7/"):
        if name in {"tests/p7/baseline.json", "tests/p7/engineering.json"}:
            return "audit"
        if name.endswith(".lock.json"):
            return "archive"
        if name in aliases or name in {"tests/p7/m415_inline.py", "tests/p7/m415_language.py"}:
            return "compatibility"
        return "study_support"
    return ROLES.get(name.split("/")[0], "repository")


def dependencies(path, text):
    package = ".".join(Path(path).parent.parts)
    for node in ast.walk(ast.parse(text, filename=path)):
        if isinstance(node, ast.Import):
            yield from (entry.name for entry in node.names)
        elif isinstance(node, ast.ImportFrom):
            module = node.module or ""
            if node.level:
                module = resolve_name("." * node.level + module, package)
            for entry in node.names:
                yield module + "." + entry.name


def audit(root=ROOT):
    files, docs = inventory(root)
    routes = json.loads((root/"archive/registry.json").read_bytes())["aliases"]
    aliases = {f"tests/p7/{key}.py": value for key, value in routes.items()}
    roles = {name: role(name, aliases) for name in sorted(files.keys() | docs.keys())}
    edges = {}
    for name in roles:
        if not name.endswith(".py"):
            continue
        modules = dependencies(name, (root/name).read_bytes())
        edges[name] = sorted({m for m in modules if m.split(".")[0] in ROLES})
    consumers = {name: [m for m in modules if m.startswith("tests.")]
                 for name, modules in edges.items()
                 if name.split("/")[0] in {"orproof", "core", "formal", "frontends", "library", "checks", "benchmarks", "experiments"}
                 and any(m.startswith("tests.") for m in modules)}
    catalog = json.loads((root/"checks/topics.json").read_bytes())
    topics = {}
    for topic, patterns in catalog.items():
        members = sorted(set(chain.from_iterable(root.glob(p) for p in patterns)))
        topics[topic] = [p.relative_to(root).as_posix() for p in members
                         if p.is_file() and p.relative_to(root).as_posix() in roles]
    return dict(scope="freeze inventory and static imports only", roles=roles, counts=Counter(roles.values()),
                topics=topics, aliases=aliases,
                imports=edges, test_consumers=consumers)


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2, sort_keys=True))
