"""Render the original frozen decision proofs and observe domain sites externally."""
import importlib.util
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path.cwd()))
from core.math import load
from core.program import run
from formal import kernel, revision
from frontends.task import compile_task


def observe():
    path = Path(__file__).resolve().parents[1]/"core/problem/definedness.py"
    spec = importlib.util.spec_from_file_location("external_observer",path)
    observer = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = observer
    spec.loader.exec_module(observer)
    folder = Path("examples/tasks")
    rows = {}
    for name in ("schedule","pack","schedule-longest","pack-swapped"):
        current = compile_task(Path.cwd(),load(folder/(name+".json")))
        changes = load(folder/(name+"-changes.json")) if name in ("schedule","pack") else []
        rows[name] = []
        for edit in [None,*changes]:
            if edit:
                current = current.revise(edit)
            execution = run(current.revision.program,current.analysis,current.instance,limit=256)
            module,names,result = revision.render(current,execution)
            rows[name].append(dict(task=current.task_ref,revision=current.id,program=current.revision.program.id,
                                   domains=observer.audit(current),module=module,names=names,
                                   decision=result,producer=kernel.digest(module)))
    return rows


if __name__=="__main__":
    print(json.dumps(observe()))
