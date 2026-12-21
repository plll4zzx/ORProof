"""Observe unmodified bcee359 task execution from an isolated Python process."""
from collections import Counter, defaultdict
from pathlib import Path
import json
import subprocess
import sys
from threading import Event, Thread
from time import monotonic_ns

import psutil

sys.path.insert(0,str(Path.cwd()))
from core.math import identity
from core.problem.domain import decision_domain
from core.program import run
from formal import kernel, revision, vector_task
from frontends.task import compile_task


def children_of(pid):
    """Query a single Darwin parent. Never request a machine-wide process list."""
    import ctypes as c
    query = c.CDLL("/usr/lib/libproc.dylib",use_errno=True).proc_listchildpids
    query.argtypes = (c.c_int,c.POINTER(c.c_int),c.c_int)
    query.restype = c.c_int
    size = 16
    while size<=4096:
        buffer = (c.c_int*size)()
        c.set_errno(0)
        count = query(pid,buffer,c.sizeof(buffer))
        error = c.get_errno()
        if count<0 or error:
            raise OSError(error,"child inventory unavailable")
        if count<size:
            return buffer[:count]
        size *= 2
    raise OSError("truncated child inventory")


def descendants(host):
    if sys.platform!="darwin":
        yield from host.children(recursive=True)
        return
    pending,seen = [host],{host.pid}
    while pending:
        parent = pending.pop()
        if not parent.is_running():
            raise OSError("parent changed")
        for pid in children_of(parent.pid):
            if pid<=0 or pid in seen:
                raise OSError("inconsistent child inventory")
            child = psutil.Process(pid)
            if child.ppid()!=parent.pid or not parent.is_running():
                raise OSError("child moved")
            seen.add(pid)
            pending.append(child)
            yield child


def collect(start, stop, readings):
    host = psutil.Process()
    while not stop.is_set():
        begin = monotonic_ns()-start
        try:
            own = host.memory_info().rss
            children = lean = 0
            for proc in descendants(host):
                rss = proc.memory_info().rss
                children += rss
                if proc.name().lower() in ("lean","lean.exe"):
                    lean += rss
            values = [own,children,lean]
        except (OSError,psutil.Error):
            values = []
        readings.append([begin,monotonic_ns()-start,*values])
        if len(readings)>24000:
            return
        stop.wait(0.02)


def observe(name,cold):
    directory = Path("examples/tasks")
    manifest = json.loads((directory/(name+".json")).read_bytes())
    edits = [] if name=="schedule-longest" else json.loads((directory/(name+"-changes.json")).read_bytes())
    work,rows = [],[]
    prove = revision.verifier(cold=cold,work=work)
    for change in [None,*edits]:
        scans,commands = [],[]
        visits,counts = defaultdict(list),Counter()
        def profile(frame,event,value):
            code = frame.f_code
            if event=="call":
                if code is subprocess.Popen.__init__.__code__:
                    cmd = list(map(str,frame.f_locals["args"]))
                    if len(cmd)==4 and cmd[1:3]==["env","lean"] and Path(cmd[-1]).name=="Replay.lean":
                        cmd[-1] = "Replay.lean"
                    commands.append(cmd)
                elif code is decision_domain.__code__:
                    caller = frame.f_back
                    counts[caller.f_globals["__name__"]+"."+caller.f_code.co_name] += 1
                elif code in (kernel.audited_module.__code__,kernel.lake.__code__):
                    counts[code.co_name] += 1
            elif (event=="return" and code.co_name=="points" and type(value) is dict and
                  frame.f_globals["__name__"]=="core.problem.domain"):
                caller = frame.f_back
                visits[caller.f_globals["__name__"]+"."+caller.f_code.co_name].append(value)
        stop = Event()
        start = monotonic_ns()
        sampler = Thread(target=collect,args=(start,stop,scans))
        sampler.start()
        try:
            sys.setprofile(profile)
            current = compile_task(Path.cwd(),manifest) if change is None else current.revise(change)
            if (not vector_task.applies(current) or current.analysis.computation.oracles or
                any(b.op=="frontier" for p in current.revision.program.procedures for b in p.blocks)):
                raise ValueError("direct integer vectors required")
            compiled = monotonic_ns()
            execution = run(current.revision.program,current.analysis,current.instance,limit=256)
            executed = monotonic_ns()
            proof = prove(current,execution)
            verified = monotonic_ns()
        finally:
            sys.setprofile(None)
            stop.set()
            sampler.join()
        if len(work)!=len(rows)+1 or sampler.is_alive() or not scans or len(scans)>24000:
            raise ValueError("missing observation")
        local = proof["local"]
        rows.append(dict(task=current.task_ref,revision=current.id,program=current.revision.program.id,
                         cold=cold,reused=work[-1]["reused"],rechecked=work[-1]["rechecked"],
                         goals=[g["site"] for g in local["goals"]],pending=local["pending"],
                         declarations=sorted(proof["axioms"]),toolchain=proof["toolchain"],
                         execution=identity("execution",execution),proof=identity("proof",proof),
                         conclusion={k:proof[k] for k in ("status","point","objective","checked_points")},
                         solver_calls=execution["counts"]["solver_calls"],
                         phases={k:v["solver_calls"] for k,v in execution["cost"]["phases"].items()},
                         commands=commands,visits=visits,calls=counts,
                         compile_ns=compiled-start,execute_ns=executed-compiled,verify_ns=verified-executed,
                         wall_ns=verified-start,window_ns=monotonic_ns()-start,scans=scans))
    return dict(name=name,python=sys.version,platform=sys.platform,psutil=psutil.__version__,
                request=identity("cost-input",[manifest,edits]),rows=rows)


if __name__=="__main__":
    print(json.dumps(observe(sys.argv[1],sys.argv[2]=="cold"),separators=(",",":")))
