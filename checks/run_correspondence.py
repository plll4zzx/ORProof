"""Compare a fresh interpreter execution with a pinned observation from another runtime."""
from core.math import identity
from core.program.implementation import binding, interpreter


def runtime(version, sources, expected):
    """Check the prior interpreter inventory as data, without selecting an interpreter."""
    current = interpreter()
    manifest = dict(engine=current["engine"], version=version, sources=sources)
    if identity("python-interpreter.v1", manifest) != expected or expected == current["id"]:
        raise ValueError("unverified or identical runtime")
    return dict(original=expected, local=current["id"], version=version, local_version=current["version"])


def compare_trace(program, task, trace, runtimes, original):
    """Recompute both hashes over one body. Never emit an executable or substitute receipt."""
    current = binding(program, task)
    if (current["runtime"] != runtimes["local"] or trace["task"] != task.id or
            trace["program"] != program.id or trace["subject"] != current["subject"] or
            identity("binding", trace["implementation"]) != identity("binding", current)):
        raise ValueError("foreign execution binding")
    shared = {k: v for k, v in current.items() if k not in ("id", "runtime")}
    before = dict(shared, runtime=runtimes["original"])
    before["id"] = identity("execution-binding.v1", before)
    expected = identity("execution", dict(trace, implementation=before))
    if expected != original:
        raise ValueError("different execution evidence")
    return dict(original=original, local=identity("execution", trace),
                common=identity("execution-observation.v1", dict(trace, implementation=shared)),
                original_binding=before["id"], local_binding=current["id"])
