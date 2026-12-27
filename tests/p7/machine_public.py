"""Organizer bridge for context-separated, externally unmetered public trials.

Run with the frozen machine_study on the Python import path. Only send prompt.txt
and permitted feedback. This does not produce metered machine_session receipts.
"""
import argparse
import json
from pathlib import Path
from time import time, perf_counter

from orproof import packing
from orproof.packing_search import encoded, write
from tests.p7 import machine_study as study

ROLES = {
    "A":"Return the given candidate unchanged with a separate rationale.",
    "B":"Preserve the given algorithm. Fill in proof annotations and construct the certificate.",
    "C":"Design your own algorithm and certificate using only the problem and common interface.",
    "fixed":"Keep initial.source byte-for-byte unchanged. You may revise certificate data.",
    "minimal":"You may revise the initial program and certificate.",
    "detailed":"You may revise the initial program and certificate.",
}
HEADER = ("Public ORProof trial. No tools, file access, external context or messages. "
          "Respond only with one flat JSON object with keys source, parts, witnesses, rationale. "
          "Give a short rationale stating structure, decision and origin. No markdown.")


def prompt(doc):
    limits = doc["common"]["limits"]
    count = doc.get("remaining_attempts",limits["attempts"])
    budget = (f'Seed {doc["seed"]}. Remaining: {doc["remaining_seconds"]} seconds, {count} submissions. '
              f'Total limits: {limits["tokens"]} tokens, {limits["threads"]} thread, '
              f'{limits["memory_bytes"]} bytes, {limits["tool_calls"]} tool calls, fuel {limits["fuel"]}.')
    lines = [HEADER,ROLES[doc["arm"]],budget,doc["common"]["interface"],doc["model"].rstrip("\n")]
    for key in ("given","initial","feedback"):
        if key in doc:
            lines.append(key+"="+json.dumps(doc[key],separators=(",",":")))
    return "\n".join(lines)


def read(path,pin=None):
    data = path.read_bytes()
    if pin is not None and packing.digest(data)!=pin:
        raise ValueError("pin mismatch")
    return json.loads(data,object_pairs_hook=packing.unique)


def materialize(root,pin,out):
    from tests.p7.machine_review import review
    review(root,pin)
    plan = read(root/"plan.json",pin)
    out.mkdir(parents=True,exist_ok=False)
    index = {}
    for key,expected in plan["packets"].items():
        packet = read(root/"packets"/key/"packet.json",expected)
        text = prompt(packet).encode()
        folder = out/key
        folder.mkdir(parents=True)
        write(folder/"prompt.txt",text)
        index[key] = dict(packet=expected,prompt=packing.digest(text))
    manifest = dict(plan=pin,index=index,bridge=packing.digest(Path(__file__).read_bytes().replace(b"\r\n",b"\n")),
                    resources="not_attested",isolation="context_only",scope="public_exploratory")
    write(out/"delivery.json",encoded(manifest))
    print(packing.digest(encoded(manifest)),len(index))


def parse(payload):
    obj = json.loads(payload,object_pairs_hook=packing.unique)
    study.trial.po.fields(obj,["source","parts","witnesses","rationale"])
    explanation = obj.pop("rationale")
    if type(explanation) is not str or not explanation.strip():
        raise ValueError("missing rationale")
    return dict(candidate=obj,rationale=explanation)


def process(root,out,pin,key,round_id):
    manifest = read(out/"delivery.json",pin)
    if manifest["bridge"]!=packing.digest(Path(__file__).read_bytes().replace(b"\r\n",b"\n")):
        raise ValueError("changed bridge")
    meta = manifest["index"][key]
    folder = out/key
    packet = root/"packets"/key/"packet.json"
    doc = read(packet,meta["packet"])
    if (folder/"prompt.txt").read_bytes()!=prompt(doc).encode() or packing.digest(prompt(doc).encode())!=meta["prompt"]:
        raise ValueError("changed prompt")
    if not 0<=round_id<doc.get("remaining_attempts",doc["common"]["limits"]["attempts"]):
        raise ValueError("invalid round")
    history = []
    spent = 0
    start = perf_counter()
    parent = meta["prompt"]
    for i in range(round_id+1):
        step = folder/str(i)
        info = read(step/"delivery.json")
        if info["prompt"]!=meta["prompt"] or info["parent"]!=parent or info["seconds"]<0:
            raise ValueError("wrong prompt or round")
        payload = (step/"response.json").read_bytes()
        if packing.digest(payload)!=info["response"]:
            raise ValueError("changed response")
        spent += info["seconds"]
        if i<round_id:
            old = read(step/"outcome.json")
            if old["state"]!="unresolved" or old["delivery"]!=study.trial.digest(info):
                raise ValueError("closed or altered prior round")
            parent = study.trial.digest(old)
            spent += old["check_seconds"]
        history.append(parse(payload))
    if (step/"outcome.json").exists():
        raise ValueError("already scored")
    result = dict(delivery=study.trial.digest(info),packet=meta["packet"],parent=parent,
                  external_usage="not_attested",isolation="context_only",state="over_budget")
    if spent<=doc["remaining_seconds"]:
        try:
            public = study.submit(packet,meta["packet"],history,step/"run")
            result.update(feedback=public,state="passed" if public["passed"] else "unresolved")
        except Exception as exc:
            result.update(state="execution_failed",failure=dict(error=type(exc).__name__,message=str(exc)))
    result["check_seconds"] = perf_counter()-start
    result["elapsed"] = spent+result["check_seconds"]
    if result["elapsed"]>doc["remaining_seconds"]:
        result["state"] = "over_budget"
        result.pop("feedback",None)
    write(step/"outcome.json",encoded(result))
    print(key,result["state"],result.get("feedback"),result.get("failure"),study.trial.digest(result))


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("study",type=Path)
    cli.add_argument("out",type=Path)
    cli.add_argument("--expect",required=True)
    cli.add_argument("--key")
    cli.add_argument("--round",type=int,default=0)
    a = cli.parse_args()
    if a.key is None:
        materialize(a.study,a.expect,a.out)
    else:
        process(a.study,a.out,a.expect,a.key,a.round)
