"""Load audit inputs from the exact documentation revision, without network access."""
from functools import lru_cache
from io import BytesIO
from pathlib import Path
import subprocess
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
REVISION = "21340dcca4dac7d7184763e0f059e84a288dad7a"
# These tests exercise physical document paths, including negative mutations.
FIXTURES = ("docs/requirements.md", "docs/detailed-design.md",
            "docs/implementation-plan.md", "docs/development-status.md",
            "docs/legacy/p5/production-case.md", "docs/legacy/p7-public/detailed-design.md")


@lru_cache(maxsize=1)
def snapshot():
    """Read only tracked Markdown. Never extract archive paths or follow a branch tip."""
    try:
        data = subprocess.check_output(
            ["git", "archive", "--format=zip", REVISION, "--", "*.md"],
            cwd=ROOT, stderr=subprocess.PIPE)
    except (OSError, subprocess.CalledProcessError) as exc:
        raise ValueError("Audit inputs require a full Git clone with revision "+REVISION) from exc
    with ZipFile(BytesIO(data)) as archive:
        return {name: archive.read(name) for name in archive.namelist()
                if name.endswith(".md") and name not in
                {"README.md", "README.zh-CN.md", "SECURITY.md", "RELEASE.md",
                 "docs/guides/quickstart.md", "paper/README.md"}}


def text(path):
    """Explicit files, including mutated copies in test directories, take precedence."""
    if path.is_file() or not path.is_relative_to(ROOT):
        return path.read_text(encoding="utf8")
    name = path.relative_to(ROOT).as_posix()
    if name not in FIXTURES:
        raise FileNotFoundError(path)
    return snapshot()[name].decode("utf8")


def prepare_tests(root):
    """Populate a disposable test checkout only. Never overwrite a local file."""
    docs = snapshot()
    for name in FIXTURES:
        path = root/name
        if not path.resolve().is_relative_to(root.resolve()) or path.exists() or path.is_symlink():
            raise ValueError("expected an empty fixture path: "+str(path))
    for name in FIXTURES:
        path = root/name
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open("xb") as stream:
            stream.write(docs[name])


if __name__=="__main__":
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--disposable-checkout", action="store_true", required=True,
                     help="write six pinned test inputs into this disposable checkout")
    cli.parse_args()
    prepare_tests(ROOT)
