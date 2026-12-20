"""Check an MPS model against its typed projection and Lean, optionally checking a witness."""
import argparse
import gzip
import json
from pathlib import Path
from subprocess import TimeoutExpired

from core.math import Diagnostic, load
from core.mps import fingerprint
from core.semantics import require
from formal.mps import certify

PILOT = Path(__file__).resolve().parents[1]/"examples/miplib/p0033.json"


def read_file(path):
    with path.open("rb") as f:
        raw = f.read(65537)
    require(len(raw) <= 65536, "/source", "up to 64 KiB", "oversize")
    return raw


def registered(payload):
    entry = load(PILOT)
    require(fingerprint(payload) == entry["gzip_sha256"], "/archive", "registered gzip digest", "mismatch")
    raw = gzip.decompress(payload)
    require(fingerprint(raw) == entry["mps_sha256"], "/source", "registered MPS digest", "mismatch")
    return raw, entry


def record(path):
    if path is None:
        return None
    obj = load(path)
    require(type(obj) is dict, "/record", "JSON object", type(obj).__name__)
    return obj


def run(args):
    if args.require_proved_translation:
        raise Diagnostic("E_TRUST", "/translation", "verified decoders and extraction", "open")
    if args.p0033:
        raw, entry = registered(read_file(args.p0033))
        require(args.witness is None, "/witness", "registered witness", "override")
        witness = entry["witness"]
    else:
        raw, entry, witness = read_file(args.source), None, record(args.witness)
    result = certify(raw, candidate=read_file(args.candidate) if args.candidate else None,
                     witness=witness, replay=record(args.replay))
    if entry:
        for k, v in entry["expected"].items():
            require(result[k] == v, "/expected/"+k, v, result[k])
    if args.save:
        with args.save.open("x", encoding="utf8") as f:
            json.dump(result, f, indent=2)
            f.write("\n")
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("source", type=Path, nargs="?", help="uncompressed integer MPS")
    group.add_argument("--p0033", type=Path, help="registered MIPLIB 3.0 p0033.mps.gz")
    parser.add_argument("--candidate", type=Path, help="compare a fixed.v1 JSON projection")
    parser.add_argument("--witness", type=Path, help="JSON point in MPS column order and integer value")
    parser.add_argument("--replay", type=Path, help="regenerate and check the whole receipt")
    parser.add_argument("--save", type=Path, help="write a new receipt")
    parser.add_argument("--require-proved-translation", action="store_true")
    try:
        result = run(parser.parse_args(argv))
    except Diagnostic as exc:
        print(json.dumps(dict(status="rejected", diagnostic=exc.record())))
        return 1
    except (TimeoutExpired, RuntimeError, OSError, ValueError) as exc:
        print(json.dumps(dict(status="open", error=str(exc))))
        return 2
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
