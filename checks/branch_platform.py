"""Cold branch proof on a different Lean target, retaining a distinct local receipt."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

from checks.freeze import verify
from core.math import identity
from core.wire import MODULE, REPORT
from formal import branch_bound, branch_cache, kernel
from frontends.mps import read_file, registered

SCHEMA = "orproof.branch-platform.v1"
VERSION = re.compile(r"Lean \(version ([0-9]+\.[0-9]+\.[0-9]+), ([A-Za-z0-9_.-]+), commit ([0-9a-f]{12,40}), Release\)")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def portable(value):
    return {k: v for k, v in value.items() if k not in ("id", "toolchain")}


def expectation(archive, expect, version):
    """Only an expected result. It cannot be emitted as evidence."""
    require(type(archive) is dict and archive.get("schema") == "orproof.branch-receipt.v1" and
            archive.get("id") == expect == identity("branch-receipt.v1", {k: v for k,v in archive.items()
                                                                         if k != "id"}), "archive identity")
    old = VERSION.fullmatch(archive["toolchain"])
    new = VERSION.fullmatch(version)
    require(old and new and old[1] == new[1] and old[3] == new[3] and old[2] != new[2],
            "expected a different target of the same Lean release and commit")
    target = dict(portable(archive), toolchain=version)
    return dict(target, id=identity("branch-receipt.v1", target))


def rederive(raw, proposal, request, archive, expect, recipe=None, rule="bound.v1"):
    """Use the strict verifier with all recorded steps, no session and no new solver calls."""
    version = kernel.build(kernel.ROOT)
    wanted = expectation(archive, expect, version)
    # certify regenerates every field from the current inputs, rechecks the
    # siblings, builds the module and audits the complete cold declaration list.
    local = branch_bound.certify(raw, proposal, request, recipe=recipe, rule=rule, replay=wanted)
    require(local["id"] != expect and local["toolchain"] == version and
            identity(SCHEMA, local) == identity(SCHEMA, wanted) and
            identity(SCHEMA, portable(local)) == identity(SCHEMA, portable(archive)), "proof mismatch")
    return local


def compare(folder, link, local, pin):
    saved = REPORT.load(folder/"link.json", "/link")
    result = REPORT.load(folder/"local.json", "/local")
    require(pin == link["id"] and identity(SCHEMA, link) == identity(SCHEMA, saved)
            and identity(SCHEMA, local) == identity(SCHEMA, result), "changed proof or link")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--source", type=Path)
    source.add_argument("--p0033", type=Path)
    parser.add_argument("--plan", type=Path)
    parser.add_argument("--proposal", type=Path, required=True)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--rule", choices=("bound.v1", "ceiling.v2"), default="bound.v1")
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--expect", required=True, help="independently held original branch receipt identity")
    parser.add_argument("--baseline", required=True, help="current protected core pin")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--create", type=Path)
    mode.add_argument("--replay", type=Path)
    parser.add_argument("--expect-link", help="separately retained link identity for local replay")
    args = parser.parse_args(argv)
    try:
        require((args.replay is None) == (args.expect_link is None), "replay needs a separate link identity")
        require(verify(expect=args.baseline)["status"] == "unchanged", "protected source mismatch")
        hashes = {}
        def read(path, bounds, key):
            text = bounds.read(path, "/"+key)
            hashes[key] = sha256(text.encode("utf8")).hexdigest()
            return bounds.parse(text, "/"+key)
        raw = registered(read_file(args.p0033))[0] if args.p0033 else read_file(args.source)
        archive = read(args.archive, REPORT, "archive")
        local = rederive(raw, read(args.proposal, MODULE, "proposal"), read(args.request, MODULE, "request"),
                         archive, args.expect, read_file(args.plan) if args.plan else None, args.rule)
        require(verify(expect=args.baseline)["status"] == "unchanged", "protected source mismatch")
        link = dict(schema=SCHEMA, status="rederived", original=archive["id"], local=local["id"],
                    original_toolchain=archive["toolchain"], toolchain=local["toolchain"], baseline=args.baseline,
                    inputs=hashes, source=local["source"], recipe=local["recipe"], module=local["module"],
                    context=branch_cache.context(local["toolchain"]), same_claim=identity(SCHEMA, portable(local)),
                    declarations=len(local["axioms"]), solver_calls=0, original_replay="not_claimed",
                    acceptance="open", release="withheld")
        link["id"] = identity(SCHEMA, link)
        if args.replay:
            compare(args.replay, link, local, args.expect_link)
        else:
            files = [(name, REPORT.encode(obj, "/"+name, newline=True))
                     for name, obj in (("local", local), ("link", link))]
            args.create.mkdir()
            for name, content in files:
                with (args.create/(name+".json")).open("xb") as out:
                    out.write(content)
        print(json.dumps(dict(link=link["id"], local=local["id"], status=link["status"],
                              bound=local["tree"]["original_bound"], gap=local["tree"]["gap"],
                              declarations=link["declarations"], acceptance="open")))
        return 0
    except (ValueError, KeyError, TypeError, RuntimeError, ArithmeticError, OSError, subprocess.SubprocessError):
        print(json.dumps(dict(status="rejected", acceptance="open")))
        return 1


if __name__ == "__main__":
    sys.exit(main())
