"""Local bootstrap and replay. All generated data stays outside the tracked source tree."""
import argparse
from hashlib import sha256
from importlib import metadata
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
from urllib.request import urlopen
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / ".tools"
PYTHON = [sys.executable, "-B", "-X", "utf8"]
VERSION = (ROOT/"formal/lean-toolchain").read_text().strip().split(":v")[-1]
LEAN = TOOLS / ("lean-"+VERSION+"-windows")
LEAN_ZIP = "2c197a74b6d9c4d46363e34e06591165ed848237ba66de849f8b8d5539eb3895"
CANDIDATE = "bcee35988864dc4b3b4f9e65c129322ebd96f443"
REVIEW = ROOT/"checks/acceptance/evidence/bcee359"
REVIEW_VERSION = "3.9.12 (main, Apr  4 2022, 05:22:27) [MSC v.1916 64 bit (AMD64)]"


def require(test, error):
    if not test:
        raise ValueError(error)


def run(*cmd, capture=False, env=None):
    result = subprocess.run(cmd, cwd=ROOT, env=env, check=True, stdout=subprocess.PIPE if capture else None)
    return result.stdout.decode("utf8", "replace").strip() if capture else None


def digest(path):
    h = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024*1024), b""):
            h.update(chunk)
    return h.hexdigest()


def checked_file(path, expected, url, local=None):
    """Never replace an existing file with a different digest, even on a failed retry."""
    if not path.exists():
        with tempfile.TemporaryDirectory(dir=path.parent) as work:
            temp = Path(work) / "download"
            if local:
                shutil.copyfile(local, temp)
            else:
                print("Downloading", url, flush=True)
                with urlopen(url, timeout=90) as response, temp.open("xb") as dest:
                    require(response.geturl().startswith("https://"), "Insecure redirect")
                    shutil.copyfileobj(response, dest)
            require(digest(temp)==expected, "SHA256 mismatch for "+path.name)
            temp.rename(path)
    require(path.is_file() and digest(path)==expected, "Invalid file: "+str(path))
    return path


def benchmark(install=False, source=None):
    spec = json.loads((ROOT/"examples/miplib/p0033.json").read_bytes())
    path = TOOLS/"p0033.mps.gz"
    if install:
        checked_file(path, spec["gzip_sha256"], spec["url"], source or os.getenv("ORPROOF_P0033"))
    require(path.is_file() and digest(path)==spec["gzip_sha256"], "Run scripts/benchmark.ps1 to obtain p0033")
    os.environ["ORPROOF_P0033"] = str(path)
    print("MIPLIB p0033 verified", path, flush=True)


def configure_lean(install=False, archive=None):
    marker = LEAN / ".installing"
    if LEAN.exists():
        require(not marker.exists() and all((LEAN/"bin"/(exe+".exe")).is_file() for exe in ("lean","lake")),
                "Incomplete toolchain. Move this directory aside before retrying: "+str(LEAN))
        os.environ["PATH"] = str(LEAN/"bin")+os.pathsep+os.environ["PATH"]
    elif install:
        if not archive and shutil.which("lean") and shutil.which("lake"):
            try:
                if "version "+VERSION+"," in run("lean","--version",capture=True):
                    return
            except subprocess.CalledProcessError:
                pass
        require(sys.platform=="win32" and platform.machine().lower()=="amd64",
                "Install Lean "+VERSION+" and Lake on PATH before setup")
        url = "https://github.com/leanprover/lean4/releases/download/v"+VERSION+"/"+LEAN.name+".zip"
        with tempfile.TemporaryDirectory(dir=TOOLS) as tmp:
            path = checked_file(Path(tmp)/"lean.zip",LEAN_ZIP,url,archive)
            with ZipFile(path) as z:
                # Windows can deny renaming a tree containing newly scanned executables.
                # Use a new directory and refuse to run any interrupted extraction.
                require(all(n.startswith(LEAN.name + "/") and ".." not in n.split("/")
                            and "\\" not in n for n in z.namelist()), "Unexpected Lean archive layout")
                LEAN.mkdir()
                marker.touch(exist_ok=False)
                z.extractall(TOOLS)
                marker.unlink()
        configure_lean()


def backend_ready():
    try:
        return ("z3-solver=="+metadata.version("z3-solver"))==(ROOT/"requirements-backend.txt").read_text().strip()
    except metadata.PackageNotFoundError:
        return False


def review_runtime(install):
    # The frozen Agent manifest includes the literal sys.version, including build time.
    if sys.version == REVIEW_VERSION:
        return sys.executable, os.environ.copy()
    prefix = TOOLS / "m1-runtime"
    exe = prefix / "python.exe"
    if install and not exe.exists():
        conda = os.getenv("CONDA_EXE") or shutil.which("conda.exe")
        require(conda, "Historical review requires Conda on PATH. Run setup in a Conda PowerShell.")
        run(conda, "create", "--yes", "--no-default-packages", "--prefix", prefix,
            "--file", ROOT / "scripts/m1-python-win64.txt")
    require(exe.is_file(), "Missing historical review runtime. Run setup in a Conda PowerShell.")
    env = os.environ.copy()
    env["PATH"] = os.pathsep.join([str(prefix), str(prefix/"Library/bin"), env["PATH"]])
    version = run(exe, "-I", "-B", "-c", "import sqlite3,sys; print(sys.version)", env=env, capture=True)
    require(version == REVIEW_VERSION, "Wrong build in .tools/m1-runtime for frozen M1 workspace")
    return exe, env


def doctor(install=False):
    require(sys.version_info >= (3,9) and sys.maxsize>2**32, "64-bit Python 3.9+ required")
    require(sys.prefix!=sys.base_prefix, "Use the project's virtual environment")
    print("Python", sys.version.split()[0], sys.executable, flush=True)
    require(run("git","rev-parse","--is-shallow-repository",capture=True)=="false",
            "Need complete history. Fetch original refs with git fetch --unshallow --tags")
    run("git","--no-replace-objects","cat-file","-e",CANDIDATE+"^{commit}")
    for commit in ("9ab37baf35e97cd51e5ef05742549eae224521b9",
                   "f07f155eef78324281bb07204459449d5da551cf",
                   "69fb53ab43deca0fc742e40701e39729a53c6442",
                   "495e2946bd9a11bd3ac9980d36cf7439822a4af2"):
        run("git","--no-replace-objects","merge-base","--is-ancestor",commit,CANDIDATE)
    print("Git history and frozen candidate", CANDIDATE, flush=True)
    require(backend_ready(), "Install requirements-backend.txt with setup")
    run(*PYTHON,"-I","-c","import z3; print('Z3',z3.get_version_string())")
    for tool in ("lean","lake"):
        value = run(tool,"--version",capture=True)
        require(re.search(r"\b"+re.escape(VERSION)+r"\b",value), "Wrong toolchain: "+value)
        print(value,flush=True)
    benchmark()
    run(*PYTHON,"-c","from checks.bound_review import BASE,ARCHIVE,TASKS; "
        "from checks.acceptance.decision import digest; "
        "from checks.acceptance.oracle import require; "
        "from checks.acceptance import replay, migration; "
        "require(digest((BASE/'review.zip').read_bytes())==ARCHIVE,'M1 review archive'); "
        "require(replay.transcript(BASE/'tasks.zip',migration.CLIENT_FIX)[1]==TASKS,'M1 task transcript')")
    print("Review and task archives verified",flush=True)
    runtime = review_runtime(install)
    print("M1 review Python", REVIEW_VERSION, runtime[0], flush=True)
    return runtime


def verify(full, runtime):
    output = Path(tempfile.mkdtemp(prefix="verify-",dir=TOOLS))
    print("New verification output:",output,flush=True)
    run(*PYTHON,"-m","checks.trace","--require-current")
    run(*PYTHON,"-c","from checks.freeze import verify; from tests.p7.unweighted import PIN; "
        "r=verify(expect=PIN); print('Source lock:',r['status'],r['protected']); "
        "raise SystemExit(0 if r['status']=='unchanged' else 'Check drift with python -B -m checks.freeze')")
    run(*PYTHON,"-m","unittest","tests.test_m1","tests.test_p7_relocation","tests.test_traceability")
    run(*PYTHON,"-m","checks.theorem_replay","--record",REVIEW/"theorems.json",
        "d4e40bdc6a15036a9f0c1143d608847f09156207e251318576cf5617c96d7acd",
        "--output",output/"lean.json")
    exe, env = runtime
    run(exe,"-E","-s","-B","-X","utf8","-m","checks.bound_review","--output",output/"verdict.json",env=env)
    verdict = json.loads((output/"verdict.json").read_bytes())
    require(verdict["binding"]["commit"]==CANDIDATE and verdict["status"]=="PENDING" and
            verdict["counts"]=={"PASSED":104,"PENDING":36}, "Archived M1 result differs")
    if full:
        run(*PYTHON,"-m","checks.regression","--require-current","--by-module",
            "--output",output/"regression.json")
    print("Replay complete. Frozen candidate M1 remains PENDING.",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command",choices=("setup","benchmark","doctor","verify"))
    parser.add_argument("--p0033",type=Path)
    parser.add_argument("--lean-archive",type=Path)
    parser.add_argument("--wheelhouse",type=Path)
    parser.add_argument("--full",action="store_true")
    args = parser.parse_args()
    TOOLS.mkdir(exist_ok=True)
    # Avoid two spellings of one Windows directory (8.3 short name versus long name).
    temp = str(Path(tempfile.gettempdir()).resolve())
    os.environ.update(TEMP=temp,TMP=temp,TMPDIR=temp,PYTHONUTF8="1",PYTHONDONTWRITEBYTECODE="1")
    if args.command=="benchmark":
        return benchmark(True,args.p0033)
    install = args.command=="setup"
    if install:
        require(sys.prefix!=sys.base_prefix, "Create a virtual environment before setup")
        if not backend_ready():
            options = ["--no-index","--find-links",args.wheelhouse.resolve()] if args.wheelhouse else []
            run(*PYTHON,"-m","pip","install","--only-binary=:all:",*options,"-r","requirements-backend.txt")
        benchmark(True,args.p0033)
    configure_lean(install,args.lean_archive)
    runtime = doctor(install)
    if args.command=="verify":
        verify(args.full, runtime)


if __name__=="__main__":
    try:
        main()
    except (OSError,ValueError,subprocess.CalledProcessError) as exc:
        sys.exit("ORProof: "+str(exc))
