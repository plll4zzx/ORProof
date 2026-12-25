"""Generate untrusted primal points and row prices from registered input."""
import argparse
from pathlib import Path

from core.math import load, identity
from orproof.binary import audit
from orproof.cost import Ledger
from orproof.driver import save, check
from benchmarks.miplib import batch as miplib
from checks.study import inventory
from benchmarks.miplib.sparse_rows import read


def propose(raw):
    columns,_,rows = read(raw)
    constraints = [(tag,{j-1 for j in terms if j}) for tag,terms in rows.values() if tag!="N"]
    cover = constraints[0][0]=="G"
    masks = [0]*len(columns)
    for i,(_,row) in enumerate(constraints):
        for j in row:
            masks[j] |= 1<<i
    indices,used = [],set()
    if cover:
        for i in sorted(range(len(constraints)),key=lambda i:len(constraints[i][1])):
            row = constraints[i][1]
            if not used.intersection(row):
                indices.append(i)
                used.update(row)
    width = 1 if cover else min(x.bit_count() for x in masks)
    n = len(constraints)
    point = [False]*len(masks)
    remaining = (1<<n)-1
    if cover:
        while remaining:
            j = max(range(len(masks)),key=lambda j:(masks[j]&remaining).bit_count())
            if not masks[j]&remaining:
                raise ValueError("no cover proposal")
            point[j] = True
            remaining &= ~masks[j]
    else:
        for j,m in enumerate(masks):
            if m&remaining==m:
                point[j] = True
                remaining &= ~m
    return dict(cover=cover,rows=n,point=point,indices=indices,width=width,
                lower=len(indices) if cover else -(n//width),upper=sum(point)*(1 if cover else -1))


def run(directory,out,replay=None):
    stamp = inventory()
    out.mkdir(parents=True)
    records = {}
    for row,entry in miplib.inputs(directory):
        name = row["name"]
        if name not in ("glass-sc","cod105"):
            continue
        folder = out/name
        folder.mkdir()
        ledger = Ledger(dict(lean_timeout_s=120))
        record = dict(status="interrupted",input=entry,scope="original_binary_mps",
                      optimality="open",projection="not_used",inventory=stamp)
        try:
            ledger.switch("input")
            raw = miplib.unpack(directory,entry)
            ledger.switch("proposal")
            proposal = propose(raw)
            save(folder/"proposal.json",proposal)
            ledger.switch("proof")
            proof = audit(raw,proposal,folder)
            ledger.switch("binding")
            record.update(proof=proof,proposal=identity("binary.rows",proposal),
                          rows=proposal["rows"],columns=len(proposal["point"]))
            if replay:
                for file in ("proposal.json","Replay.lean"):
                    check((replay/name/file).read_bytes()==(folder/file).read_bytes(),"changed "+file)
            record["status"] = proof["status"]
            if proof["status"]=="accepted":
                record.update(lower=proposal["lower"],upper=proposal["upper"])
        finally:
            save(folder/"cost.json",ledger.finish(record["status"],agent="not_run"))
        records[name] = record
    check(set(records)=={"glass-sc","cod105"} and inventory()==stamp,"coverage or inventory changed")
    report = dict(schema="m415.u11.v1",registration=miplib.REGISTRATION,records=records)
    if replay:
        check(identity("u11",load(replay/"report.json"))==identity("u11",report),"changed evidence")
    save(out/"report.json",report)
    return all(v["status"]=="accepted" for v in records.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("directory","output","replay"):
        parser.add_argument("--"+key,type=Path,required=key!="replay")
    args = parser.parse_args()
    raise SystemExit(0 if run(args.directory,args.output,args.replay) else 1)


if __name__ == "__main__":
    raise SystemExit(main())
