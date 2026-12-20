"""Linux x86-64 launch profile for the offline interpreter and Lean kernel."""
from contextlib import contextmanager
import ctypes as ct
import errno
import os
import platform
import select
import subprocess
import sys
import time

from core.admission import Denied, need

MAX_FRAME = 4 * 1024 * 1024
# No network, IPC, ptrace, mount, namespace changes or process creation.
# The first exec loads the fixed program selected by the host.
ALLOWED = """
read write readv writev pread64 lseek close close_range fstat newfstatat stat lstat statx
access faccessat faccessat2 getcwd chdir readlink readlinkat open openat getdents64
brk mmap mprotect munmap mremap madvise getrandom arch_prctl sysinfo uname
getuid getgid geteuid getegid getpid gettid getppid getpgrp getpgid getgroups
rt_sigaction rt_sigprocmask rt_sigreturn rt_sigpending rt_sigtimedwait sigaltstack
set_tid_address set_robust_list rseq prlimit64 getrlimit getrusage sched_getaffinity
gettimeofday time clock_gettime clock_getres clock_nanosleep nanosleep times
futex futex_waitv sched_yield restart_syscall fcntl ioctl dup dup2 dup3
select pselect6 poll ppoll epoll_create1 epoll_ctl epoll_wait epoll_pwait
pipe pipe2 eventfd2 exit exit_group prctl seccomp getcpu membarrier
""".split()


class Compare(ct.Structure):
    _fields_ = [("arg", ct.c_uint), ("op", ct.c_uint), ("mask", ct.c_uint64), ("value", ct.c_uint64)]


def profile(*, lean=False, building=False, initial=True):
    """Export a default-deny filter to bwrap, or remove exec after Python starts."""
    need(sys.platform == "linux" and platform.machine() == "x86_64", "isolation")
    lib = ct.CDLL("libseccomp.so.2")
    ptr, u32, num = ct.c_void_p, ct.c_uint32, ct.c_int
    def function(name, result, *args):
        fn = getattr(lib, "seccomp_"+name)
        fn.restype, fn.argtypes = result, args
        return fn
    init = function("init", ptr, u32)
    resolve = function("syscall_resolve_name", num, ct.c_char_p)
    add = function("rule_add_array", num, ptr, u32, num, ct.c_uint, ct.POINTER(Compare))
    export = function("export_bpf", num, ptr, num)
    load = function("load", num, ptr)
    release = function("release", None, ptr)
    allow = 0x7fff0000
    ctx = init(0x50000 | errno.EPERM)
    need(ctx, "isolation")
    def rule(name, action=allow, condition=None):
        nr = resolve(name.encode("ascii"))
        if nr >= 0:
            need(add(ctx, action, nr, int(condition is not None),
                     ct.byref(condition) if condition is not None else None) == 0, "isolation")
    try:
        for call in ALLOWED:
            rule(call)
        if initial:
            rule("execve")
        if lean:
            # glibc falls back from clone3 to clone. Only threads may be created.
            rule("clone3", 0x50000 | errno.ENOSYS)
            rule("clone", condition=Compare(0, 7, 0x10000, 0x10000))
            rule("tgkill")
            if building:
                for call in ("rename","renameat","renameat2","unlink","unlinkat","ftruncate","fsync"):
                    rule(call)
        if not initial:
            need(load(ctx) == 0, "isolation")
            return
        fd = os.memfd_create("orproof-filter")
        try:
            need(export(ctx, fd) == 0, "isolation")
            os.lseek(fd, 0, os.SEEK_SET)
            return fd
        except BaseException:
            os.close(fd)
            raise
    finally:
        release(ctx)


def mount(source, dest):
    return ["--ro-bind", str(source), dest]


def python_runtime():
    need(sys.version_info >= (3,9) and sys.executable.startswith("/usr/bin/python3"), "isolation")
    stdlib = "/usr/lib/python%d.%d" % sys.version_info[:2]
    return mount(sys.executable, "/usr/bin/python3")+mount(stdlib, stdlib)


class Pipe:
    """One bounded, deadline-controlled stdio conversation. Never expose stderr."""
    def __init__(self, proc, deadline):
        self.proc, self.deadline, self.buffer = proc, deadline, b""
        self.reader, self.writer = proc.stdout.fileno(), proc.stdin.fileno()
        os.set_blocking(self.reader, False)
        os.set_blocking(self.writer, False)

    def remaining(self):
        left = self.deadline - time.monotonic()
        need(left > 0, "timeout")
        return left

    def send(self, data, *, final=False):
        need(len(data) <= MAX_FRAME, "budget")
        rest = memoryview(data)
        while rest:
            need(select.select([], [self.writer], [], self.remaining())[1], "timeout")
            rest = rest[os.write(self.writer, rest[:4096]):]
        if final:
            self.proc.stdin.close()

    def receive(self, *, line=False):
        while True:
            if line and b"\n" in self.buffer:
                raw, self.buffer = self.buffer.split(b"\n",1)
                return raw
            need(select.select([self.reader], [], [], self.remaining())[0], "timeout")
            chunk = os.read(self.reader, 65536)
            if not chunk:
                need(not line, "worker")
                return self.buffer
            self.buffer += chunk
            need(len(self.buffer) <= MAX_FRAME, "budget")

    def wait(self):
        try:
            return self.proc.wait(timeout=self.remaining())
        except subprocess.TimeoutExpired:
            raise Denied("timeout") from None


@contextmanager
def sandbox(args, mounts, deadline, *, lean=False, building=False):
    # No inherited environment, home, network, user data root, procfs or shell.
    fd = profile(lean=lean, building=building)
    try:
        cmd = ["/usr/bin/prlimit", "--core=0", "--cpu=120", "--nofile=128", "--fsize=67108864",
               "--as=6442450944", "--", "/usr/bin/bwrap", "--die-with-parent", "--new-session",
               "--unshare-user", "--unshare-pid", "--as-pid-1", "--unshare-ipc", "--unshare-uts",
               "--unshare-net", "--hostname", "orproof", "--clearenv", "--cap-drop", "ALL",
               "--setenv", "LANG", "C.UTF-8", "--seccomp", str(fd),
               *mount("/lib/x86_64-linux-gnu","/lib/x86_64-linux-gnu"), *mount("/lib64","/lib64"),
               *mounts, "--remount-ro", "/", "--", *args]
        proc = subprocess.Popen(cmd, env={}, cwd="/", stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, pass_fds=(fd,), close_fds=True)
    finally:
        os.close(fd)
    try:
        yield Pipe(proc, deadline)
    finally:
        if proc.poll() is None:
            proc.kill()
        proc.wait()
        proc.stdin.close()
        proc.stdout.close()
