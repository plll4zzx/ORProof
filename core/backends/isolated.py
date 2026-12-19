"""Single-worker wall and process memory limits, with complete JSON checkpoints."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic_ns

from core.math import Diagnostic, loads

ROOT = Path(__file__).resolve().parents[2]
MIN_BYTES = 32 * 1024 * 1024


def _system_clock():
    if os.name != "nt":
        return monotonic_ns
    # Older Python versions on Windows subtract a process-local origin from
    # perf_counter. Parent and child must use the same high-resolution epoch.
    import ctypes as c
    api = c.WinDLL("kernel32")
    frequency = c.c_longlong()
    if not api.QueryPerformanceFrequency(c.byref(frequency)):
        raise OSError("no high-resolution timer")

    def read():
        tick = c.c_longlong()
        if not api.QueryPerformanceCounter(c.byref(tick)):
            raise OSError("clock read failed")
        return tick.value * 10**9 // frequency.value
    return read


clock_ns = _system_clock()


def memory_limit(size):
    """Called only inside a disposable child. Return a peak measurement function."""
    if os.name != "nt":
        import resource
        _, hard = resource.getrlimit(resource.RLIMIT_AS)
        limit = size if hard == resource.RLIM_INFINITY else min(size, hard)
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
        scale = 1 if sys.platform == "darwin" else 1024
        return lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * scale

    import ctypes as c
    from ctypes.wintypes import DWORD, HANDLE

    class Basic(c.Structure):
        _fields_ = [("process_time", c.c_longlong), ("job_time", c.c_longlong), ("flags", DWORD),
                    ("minimum", c.c_size_t), ("maximum", c.c_size_t), ("active", DWORD),
                    ("affinity", c.c_size_t), ("priority", DWORD), ("scheduling", DWORD)]

    class Limits(c.Structure):
        _fields_ = [("basic", Basic), ("io", c.c_ulonglong * 6), ("process", c.c_size_t),
                    ("job", c.c_size_t), ("peak", c.c_size_t), ("peak_job", c.c_size_t)]

    api = c.WinDLL("kernel32", use_last_error=True)
    api.CreateJobObjectW.restype = HANDLE
    job = HANDLE(api.CreateJobObjectW(None, None))
    info = Limits()
    info.basic.flags = 0x100  # JOB_OBJECT_LIMIT_PROCESS_MEMORY
    info.process = size
    if (not job or not api.SetInformationJobObject(job, 9, c.byref(info), c.sizeof(info)) or
            not api.AssignProcessToJobObject(job, HANDLE(-1))):
        raise c.WinError(c.get_last_error())

    def peak():
        if not api.QueryInformationJobObject(job, 9, c.byref(info), c.sizeof(info), None):
            raise c.WinError(c.get_last_error())
        return info.peak
    return peak


def child(execute):
    """A child has no permission to change its budget based on a solver response."""
    start, size = map(int, sys.argv[1:])
    try:
        peak = memory_limit(size)
        now = lambda: clock_ns()-start
        request = loads(sys.stdin.read())

        def checkpoint(state):
            print(json.dumps(dict(state=state, peak=peak()), separators=(",", ":")), flush=True)

        execute(request, now, checkpoint)
    except MemoryError:
        return 73
    return 0


def run(module, request, budget, cancelled=None):
    """Supervise one trusted adapter. Never load a module named by an input file."""
    start = clock_ns()
    elapsed = lambda: clock_ns()-start
    cause, code, error, last, peak = None, None, None, None, None
    if cancelled and cancelled():
        cause = "cancelled"
    elif not budget.submit:
        cause = "timeout"
    elif budget.memory_bytes < MIN_BYTES:
        cause = "memory_limit"
    else:
        env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
                   PYTHONHASHSEED="0")
        with TemporaryDirectory() as tmp:
            src, dst, log = [Path(tmp) / n for n in ("request", "states", "stderr")]
            src.write_bytes(json.dumps(request, separators=(",", ":")).encode("ascii"))
            with src.open("rb") as inp, dst.open("wb") as out, log.open("wb") as err:
                # Windows venv python.exe can be a launcher. Supervise the real
                # interpreter so killing the process also closes its file handles.
                binary = getattr(sys, "_base_executable", sys.executable) if os.name == "nt" else sys.executable
                args = [binary, "-B", "-X", "utf8", "-m", module, str(start), str(budget.memory_bytes)]
                with subprocess.Popen(args, stdin=inp, stdout=out, stderr=err, cwd=ROOT, env=env,
                                      creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0)) as proc:
                    try:
                        while proc.poll() is None:
                            remaining = budget.end-elapsed()
                            if cancelled and cancelled():
                                cause = "cancelled"
                            elif remaining <= 0:
                                cause = "timeout"
                            if cause:
                                break
                            try:
                                proc.wait(timeout=min(0.01, remaining/10**9))
                            except subprocess.TimeoutExpired:
                                continue
                    finally:
                        if proc.poll() is None:
                            proc.kill()
                        code = proc.wait()
            if code and not cause:
                cause = "memory_limit" if code == 73 else "worker_error"
                error = log.read_text(encoding="utf8", errors="replace")[-1200:]
            # An interrupted final write has no authority. All earlier complete
            # checkpoints were emitted after host verification, never by a solver.
            with dst.open("rb") as stream:
                for line in stream:
                    if not line.endswith(b"\n"):
                        break
                    row = loads(line.decode("ascii"))
                    peak = max(peak or 0, row["peak"])
                    last = row["state"]
    if not cause and last is None:
        raise Diagnostic("E_WORKER", "/output", "completed checkpoint", code)
    return dict(interruption=cause, exit_code=code, error=error, peak_worker_bytes=peak,
                elapsed_ns=elapsed(), state=last)
