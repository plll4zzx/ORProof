"""Rebuild the non-toolchain imports of vector proofs in a fresh Lean search path."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from checks import vector_order as order
from checks.freeze import verify, LOCK
from checks.vector_order import BRIDGE, require
from core.math import identity, load
from core.wire import MODULE, REPORT
from formal import kernel

SCHEMA = "orproof.source-order.v2"
OPTIONS = {"mathlib": ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3"]}
ROOT = kernel.ROOT.parent


def toolchain():
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))}
    launcher = shutil.which("lean") or kernel.PORTABLE/"lean.exe"
    command = dict(cwd=BRIDGE, env=env, capture_output=True, text=True, check=True, timeout=30)
    prefix = Path(subprocess.run([launcher, "--print-prefix"], **command).stdout.strip())
    require(prefix.is_absolute(), "Lean prefix")
    binary = (prefix/"bin"/("lean.exe" if os.name == "nt" else "lean")).resolve(strict=True)
    version = subprocess.run([binary, "--version"], **command).stdout.strip()
    pin = (BRIDGE/"lean-toolchain").read_text().strip()
    require(pin == (kernel.ROOT/"lean-toolchain").read_text().strip()
            and version.startswith("Lean (version "+pin.split(":v")[-1]+","), "Lean version")
    return env, prefix, binary, version


def module_path(path, roots):
    """Only exact module paths inside one of the registered package roots."""
    require(path.is_absolute() and path.suffix == ".lean", "absolute Lean source")
    path = path.resolve(strict=True)
    for owner, root in roots.items():
        if path.is_relative_to(root):
            rel = path.relative_to(root).with_suffix("")
            name = ".".join(rel.parts)
            if kernel.NAME.fullmatch(name) and tuple(name.split(".")) == rel.parts:
                return owner, name
    raise ValueError("unregistered module source")


def source_bytes(owner, name, path, pins, files):
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    rel = name.replace(".", "/")+".lean"
    if owner == "ORProofF0":
        require(files.get("formal/"+rel) == sha256(raw).hexdigest(), "unprotected project module")
    else:
        package = BRIDGE/".lake/packages"/owner
        blob = subprocess.run(["git", "--no-replace-objects", "cat-file", "blob", pins[owner]+":"+rel],
                              cwd=package, timeout=30, capture_output=True, check=True)
        require(blob.stdout.replace(b"\r\n", b"\n") == raw, "package source mismatch")
    return raw


class Rebuild:
    def __init__(self, work, pins, files):
        env, prefix, self.lean, self.version = toolchain()
        self.work, self.files, self.pins = work, files, pins
        roots = {k: (BRIDGE/".lake/packages"/k).resolve(strict=True) for k in pins}
        roots["ORProofF0"] = kernel.ROOT
        self.sources = dict(roots, lean=(prefix/"src/lean").resolve(strict=True))
        outputs = {k: work/"out"/k for k in roots}
        for path in outputs.values():
            path.mkdir(parents=True)
        self.outputs = dict(outputs, lean=(prefix/"lib/lean").resolve(strict=True))
        self.env = dict(env, LEAN_SRC_PATH=os.pathsep.join(map(str, roots.values())),
                        LEAN_PATH=os.pathsep.join(map(str, outputs.values())))
        self.modules = {}
        self.owners = {}

    def run(self, *args):
        return subprocess.run([self.lean, "-j1", *args], cwd=self.work, env=self.env, timeout=120,
                              encoding="utf8", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def dependencies(self, file):
        """Ask Lean's header parser for imports, never a text regex or the cached .oleans."""
        result = self.run("--src-deps", file)
        require(result.returncode == 0, "Lean import scan "+str(file))
        names = []
        for line in result.stdout.splitlines():
            path = Path(line)
            owner, name = module_path(path, self.sources)
            require(self.owners.setdefault(name, owner) == owner, "ambiguous source")
            names.append(name)
        return names

    def stage(self, roots):
        pending = list(roots)
        while pending:
            name = pending.pop()
            owner = self.owners[name]
            if owner == "lean" or name in self.modules:
                continue
            rel = Path(*name.split(".")).with_suffix(".lean")
            source = self.sources[owner]/rel
            require(source.resolve(strict=True) == source, "linked source")
            raw = source_bytes(owner, name, source, self.pins, self.files)
            rel = Path("src")/rel
            dest = self.work/rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as out:
                out.write(raw)
            deps = self.dependencies(rel)
            self.modules[name] = dict(package=owner, source=sha256(raw).hexdigest(), imports=deps)
            pending.extend(deps)

    def build_module(self, name):
        info = self.modules[name]
        rel = Path(*name.split("."))
        path = self.outputs[info["package"]]/rel.with_suffix(".olean")
        path.parent.mkdir(parents=True, exist_ok=True)
        require(not path.exists(), "existing build product")
        staged = Path("src")/rel.with_suffix(".lean")
        require(sha256((self.work/staged).read_bytes()).hexdigest() == info["source"], "staged source drift")
        result = self.run("--root=src", *OPTIONS.get(info["package"], []),
                          "-o", path.relative_to(self.work), staged)
        if result.returncode or "declaration uses 'sorry'" in result.stdout:
            raise ValueError("compilation failed "+name)
        info["sha256"] = sha256(path.read_bytes()).hexdigest()

    def build(self, files):
        for file in files:
            self.stage(self.dependencies(file))
        graph = TopologicalSorter({name: {k for k in row["imports"] if self.owners[k] != "lean"}
                                   for name, row in self.modules.items()})
        graph.prepare()
        with ThreadPoolExecutor(max_workers=3) as workers:
            while graph.is_active():
                ready = graph.get_ready()
                list(workers.map(self.build_module, ready))
                graph.done(*ready)

    def check(self, file, names, subject):
        require(sha256((self.work/file).read_bytes()).hexdigest() == subject["module"], "changed proof")
        result = self.run("-t0", file)
        status, axioms = kernel.audit_result(result.returncode, result.stdout, names)
        require(status == "accepted", "source order audit "+status)
        modules = order.imported(result.stdout, self.outputs)
        verify_imports(self.modules, modules)
        return dict(subject, axioms=axioms), modules


def verify_imports(built, imported):
    local = {k: v for k, v in imported.items() if v["package"] != "lean"}
    require(local.keys() == built.keys(), "source and module closure")
    for name, row in built.items():
        require(local[name] == dict(package=row["package"], sha256=row["sha256"]), "rebuilt module mismatch")
        require(all(dep in imported for dep in row["imports"]), "missing imported dependency")


def audit(cases, baseline, *, embedded=False):
    require(bool(cases) and len(cases) <= 16, "case count")
    require(verify(expect=baseline)["status"] == "unchanged", "source baseline")
    inventory = load(ROOT/LOCK)
    require(inventory["id"] == baseline, "source inventory")
    pins = order.packages(BRIDGE)
    results = []
    with TemporaryDirectory() as tmp:
        work = Path(tmp).resolve()
        compiler = Rebuild(work, pins, inventory["files"])
        tasks = {}
        for i, args in enumerate(cases):
            if embedded:
                manifest, changes, documents = args
                require(type(documents) is dict, "complete embedded sources")
                code, names, subject = order.prepare(None, manifest, changes, documents=documents)
            else:
                require(len(args) in (1, 2), "task and optional changes")
                manifest = MODULE.load(args[0], "/task")
                changes = MODULE.load(args[1], "/changes") if len(args) == 2 else []
                code, names, subject = order.prepare(ROOT, manifest, changes)
            require(not any(x["revision"] == subject["revision"] for _, x in tasks.values()), "duplicate revision")
            file = f"Review{i}.lean"
            (work/file).write_bytes(code.encode("utf8"))
            tasks[file] = names, subject
        compiler.build(tasks)
        imports = None
        for file, (names, subject) in tasks.items():
            checked, modules = compiler.check(file, names, subject)
            require(imports is None or imports == modules, "changing import closure")
            imports = modules
            results.append(checked)
        require(pins == order.packages(BRIDGE) and verify(expect=baseline)["status"] == "unchanged",
                "source drift during build")
        toolchain = {k: v["sha256"] for k, v in imports.items() if v["package"] == "lean"}
        env = dict(baseline=baseline, packages=pins, manifest=order.MANIFEST, config=order.CONFIG,
                   lean=compiler.version, binary=sha256(compiler.lean.read_bytes()).hexdigest(),
                   toolchain=toolchain, sources=compiler.modules, options=OPTIONS, threads_per_module=1, review_trust_level=0)
    result = dict(schema=SCHEMA, environment=env, cases=results, status="kernel_checked",
                  trust=["host_assembly", "text_and_lean_json_decoding", "python_execution",
                         "lean_toolchain_and_bundled_modules", "local_filesystem_and_git"],
                  translation_proof="open", runtime_refinement="open", family="open", acceptance="open")
    return dict(result, id=identity(SCHEMA, result))


def match(result, saved, expected):
    require(result["id"] == expected and identity(SCHEMA, saved) == identity(SCHEMA, result),
            "source review identity")


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--case", nargs="+", action="append", required=True, help="task [changes]")
    p.add_argument("--baseline", required=True)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output", type=Path)
    mode.add_argument("--replay", type=Path)
    p.add_argument("--expect")
    args = p.parse_args(argv)
    try:
        require((args.expect is not None) == (args.replay is not None), "external receipt pin")
        saved = REPORT.load(args.replay, "/receipt") if args.replay else None
        result = audit(args.case, args.baseline)
        if args.replay:
            match(result, saved, args.expect)
        else:
            payload = REPORT.encode(result, "/receipt", newline=True)
            with args.output.open("xb") as out:
                out.write(payload)
        env = result["environment"]
        print(json.dumps(dict(id=result["id"], status=result["status"], rebuilt=len(env["sources"]),
                              bundled=len(env["toolchain"]), acceptance="open",
                              decisions=[row["decision"] for row in result["cases"]])))
        return 0
    except (ValueError, KeyError, TypeError, OSError, RuntimeError, subprocess.SubprocessError):
        print(json.dumps(dict(status="rejected", acceptance="open")))
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
