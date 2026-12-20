"""A fixed Lean command interface. No worker-controlled paths or executable names."""
from pathlib import Path
import time

from core.admission import need
from core.isolation import mount, sandbox

LIBS = ("ORProof.Audit", "ORProof.Core", "ORProof.Prefix", "ORProof.Optimization",
        "ORProof", "ORProof.Transform", "ORProof.Loop", "ORProof.Semantics",
        "ORProof.VectorTask", "ORProof.Delivery")


class LeanHost:
    def __init__(self, sdk, formal, objects, deadline):
        self.sdk, self.formal, self.objects = Path(sdk), Path(formal), Path(objects)
        self.deadline = deadline
        self.version = None
        self.built = set()
        self.checks = 0
        self.accepted = 0

    def invoke(self, args, source=b"", *, building=False):
        mounts = [*mount(self.sdk/"bin/lean", "/sdk/bin/lean"),
                  "--dev-bind", "/dev/urandom", "/dev/urandom",
                  # Lean locates itself by PID. No procfs or host descriptors.
                  "--symlink", "/sdk/bin/lean", "/proc/self/exe",
                  "--symlink", "/sdk/bin/lean", "/proc/1/exe",
                  *mount(self.sdk/"lib/lean", "/sdk/lib/lean"),
                  "--setenv", "LEAN_PATH", "/objects:/sdk/lib/lean",
                  "--setenv", "LEAN_SYSROOT", "/sdk",
                  "--setenv", "LD_LIBRARY_PATH", "/sdk/lib/lean"]
        if building:
            mounts += [*mount(self.formal, "/src"), "--bind", str(self.objects), "/objects", "--chdir", "/src"]
        else:
            mounts += mount(self.objects, "/objects")
        with sandbox(["/sdk/bin/lean", "-j1", *args], mounts, min(self.deadline,time.monotonic()+120),
                     lean=True, building=building) as pipe:
            pipe.send(source, final=True)
            output = pipe.receive()
            return pipe.wait(), output.decode("utf8")

    def handle(self, op, source):
        need(op == ["check"] or source is None, "protocol")
        if op == ["env","lean","--version"]:
            if self.version is None:
                code, text = self.invoke(["--version"])
                need(code == 0 and text.startswith("Lean (version 4.19.0,"), "toolchain")
                self.version = text
            return 0, self.version
        if len(op) == 2 and op[0] == "build" and op[1] in LIBS:
            need(self.version is not None, "toolchain")
            for name in LIBS[:LIBS.index(op[1])+1]:
                if name not in self.built:
                    path = name.replace(".","/")
                    code, _ = self.invoke(["-o", "/objects/"+path+".olean", path+".lean"], building=True)
                    need(code == 0, "build")
                    self.built.add(name)
            return 0, ""
        need(op == ["check"] and "ORProof" in self.built and type(source) is str, "protocol")
        self.checks += 1
        need(self.checks <= 128, "budget")
        # Do not retain asynchronous elaboration tasks for an entire proof batch.
        code, log = self.invoke(["-DElab.async=false", "--stdin"], source.encode())
        need(code in (0,1), "kernel")
        if code == 0 and "ORPROOF_AXIOMS " in log:
            self.accepted += 1
        return code, log
