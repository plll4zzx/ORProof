"""Version of the local interpreter and deterministic checks loaded by this process."""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import sys

from core.math import identity

ROOT = Path(__file__).resolve().parents[1]


@lru_cache(maxsize=1)
def _environment():
    modules = [ROOT / "__init__.py"]
    for package in ("program", "math", "problem", "search", "analysis", "contracts"):
        modules.extend(sorted((ROOT / package).glob("*.py")))
    files = {path.relative_to(ROOT).as_posix(): sha256(path.read_bytes()).hexdigest() for path in modules}
    return sys.implementation.name, sys.version, tuple(files.items())


def interpreter():
    name, version, sources = _environment()
    manifest = dict(engine=name, version=version, sources=dict(sources))
    return dict(id=identity("python-interpreter.v1", manifest), **manifest)


def binding(program, task):
    """The concrete stable selector stays separate from a universal subject."""
    runtime = interpreter()["id"]
    scope = dict(runtime=runtime, subject=program.bind(task).id, default_selector=program.selector,
                 computation=task.computation.id)
    return dict(id=identity("execution-binding.v1", scope), **scope)
