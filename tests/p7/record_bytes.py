"""Generate checked MPS record fragments with exact ASCII spacing."""
import json
import re

# Keep each equality within the size exercised on aligned coefficient rows.
MAX_BYTES = 4096
ROW = re.compile(rb"(?: [ -~]*)?")


def eligible(chunk):
    """Select an encoding before compilation. Never retry failed proofs."""
    return len(chunk) <= MAX_BYTES and all(
        ROW.fullmatch(line) for line in chunk.split(b"\n")
    )


def fields(line):
    if not ROW.fullmatch(line):
        raise ValueError("expected indented printable ASCII")
    return [(len(gap)-1, word.decode("ascii")) for gap, word in re.findall(rb"( +)([^ ]*)", line)]


def declaration(i, chunk):
    if len(chunk) > MAX_BYTES:
        raise ValueError("record chunk exceeds byte budget")
    lines = [fields(line) for line in chunk.split(b"\n")]
    rows = []
    for line in lines:
        rows.append("[" + ",".join(f"({k},{json.dumps(w)})" for k,w in line) + "]")
    literal = json.dumps(chunk.decode("ascii"))
    return f"""def rowData{i} : List ORProof.SparseRecords.Record := [{','.join(rows)}]
def input{i} : List Nat := ({literal} : String).toList.map Char.toNat
def chunk{i} := ORProof.SparseRecords.bytes rowData{i}
def token{i} := rowData{i}.map ORProof.SparseRecords.words
theorem boundBytes{i} : input{i} = chunk{i} := by decide +kernel
theorem scan{i} : lex chunk{i} = .ok token{i} :=
  ORProof.SparseRecords.scan rowData{i} (by decide +kernel) (by decide +kernel)"""
