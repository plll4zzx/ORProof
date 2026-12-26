"""Cold Lean measurements. Keep the original combined module in the proof."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
from threading import Event, Thread
from time import perf_counter

from orproof import blocks, frame, packed, packing
from tests.p7 import record_bytes, stream_prefix


def record_controls(raw, starts):
    """Compare two encodings on identical complete 128-line samples, in alternating order."""
    if not starts or any(type(s) is not int or s < 1 for s in starts):
        raise ValueError("expected one-based line numbers")
    lines = raw.split(b"\n", max(starts)+127)
    if lines[-1] == b"":
        lines.pop()
    waves, samples = [], []
    for k,start in enumerate(starts):
        rows = lines[start-1:start+127]
        if len(rows) != 128:
            raise ValueError("short record sample")
        data = b"\n".join(rows)
        chunks = blocks.records(data,32)
        if not all(map(record_bytes.eligible,chunks)):
            raise ValueError("comparison requires all four chunks to use the record encoding")
        if not waves:
            lib = stream_prefix.plan(data,records=True)[0][0]
            waves.append([lib])
        samples.append(dict(start=start,lines=128,bytes=len(data),sha256=packing.digest(data)))
        for alt in (k%2,1-k%2):
            emit = record_bytes.declaration if alt else blocks.byte_chunk
            parts, names = [], []
            for j,chunk in enumerate(chunks):
                i = 8*k+4*alt+j
                parts.append(emit(i,chunk))
                names.extend([f"boundBytes{i}",f"scan{i}"])
            stage = "records" if alt else "legacy"
            waves.append([(stage,names,blocks.OPTIONS+"\n".join(parts),[lib[1][-1]])])
    return waves, samples


def cursor_probe(raw, columns):
    """Measure checkpoint generation alone, without a byte or parser proof."""
    obs = stream_prefix.columns_before_change(raw,columns)
    pieces = raw.split(b"\n",obs["lines"])
    if len(pieces) <= obs["lines"]:
        raise ValueError("expected a proper prefix")
    prefix = b"\n".join(pieces[:-1])
    lib = next(packed.modules([],{},1))[2]
    for name in ("SparseStream","SparseBlocks","SparseStages","SparseAssembly"):
        lib += (packed.LIB/(name+".lean")).read_text(encoding="utf8")
    lib += stream_prefix.PROPOSE
    chunks = blocks.records(prefix,32)
    groups = [chunks[i:i+frame.WINDOW] for i in range(0,len(chunks),frame.WINDOW)]
    literals = ",".join(json.dumps(b"\n".join(group).decode("ascii")) for group in groups)
    body = blocks.OPTIONS+f"""noncomputable def checkpoints := prefixStates {literals}
theorem cursorSize : (stateAt checkpoints {len(groups)-1}).cols.matrix.length = {columns+1} := by decide +kernel
"""
    return prefix, [[("library",["ORProof.SparseStream.advance"],lib,[])],
                    [("diagnostic",["cursorSize"],body,["ORProof.SparseStream.advance"])]]


def split_controls(waves, end):
    """Three siblings import exactly the same predecessors as the combined check."""
    for i, wave in enumerate(waves):
        if len(wave) != 1 or wave[0][1][-1] != f"lines{end}":
            continue
        _, names, body, deps = wave[0]
        parts = body.split("theorem ")
        if len(parts) != 4 or len(names) != 3:
            raise ValueError("expected a joint row/domain/price module")
        controls = []
        for declaration in parts[1:]:
            name = declaration.split()[0]
            if name not in names:
                raise ValueError("unexpected declaration")
            probe = "probe" + name
            code = parts[0] + "theorem " + probe + declaration[len(name):]
            controls.append(("probe", [probe], code, list(deps)))
        return waves[:i] + [[c] for c in controls] + waves[i:]
    raise ValueError("joint module not found")


def sample(stop, log, interval):
    import psutil
    parent = psutil.Process()
    with log.open("x", encoding="utf8") as stream:
        while not stop.wait(interval):
            for child in parent.children(recursive=True):
                try:
                    if child.name().lower() not in ("lean", "lean.exe"):
                        continue
                    match = re.search(r"Part([0-9a-f]{64})\.lean", " ".join(child.cmdline()))
                    if match:
                        info = child.memory_info()
                        print(json.dumps([match[1], child.pid, perf_counter(), info.rss,
                                          getattr(info, "peak_wset", None)]), file=stream, flush=True)
                except (psutil.NoSuchProcess, psutil.AccessDenied):
                    continue


def profile(raw, waves, out, jobs=1, *, samples=None):
    import psutil
    out.mkdir(parents=True, exist_ok=False)
    stop = Event()
    log = out/"samples.jsonl"
    thread = Thread(target=sample, args=(stop, log, 0.5))
    thread.start()
    start = perf_counter()
    try:
        graph, version, _ = packed.audit(raw, out/"audit", jobs, waves, None)
    finally:
        stop.set()
        thread.join()
    rows = defaultdict(list)
    for line in log.read_text().splitlines():
        key, pid, when, rss, peak = json.loads(line)
        rows[key].append(peak if peak is not None else rss)
    for node in graph:
        values = rows[node["key"]]
        node.update(samples=len(values), observed_bytes=max(values, default=None))
    doc = dict(scope="profile_only", model=packing.digest(raw), jobs=jobs,
               metric="peak_wset" if psutil.WINDOWS else "sampled_rss",
               seconds=perf_counter()-start, version=version, modules=graph)
    if samples is not None:
        doc["record_samples"] = samples
    (out/"profile.json").write_text(json.dumps(doc, indent=2), encoding="utf8")
    return doc


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--point", type=Path)
    p.add_argument("--certificate", type=Path)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--lines", type=int)
    mode.add_argument("--joint", type=int)
    mode.add_argument("--cursor-columns",type=int)
    mode.add_argument("--record-samples",type=int,nargs="+",metavar="START",
                      help="compare 128 lines per one-based start, serially")
    p.add_argument("--jobs", type=int, default=1)
    args = p.parse_args()
    raw = packing.read(args.model)
    samples = None
    if args.record_samples is not None:
        if args.jobs != 1:
            p.error("record comparisons require --jobs 1")
        waves, samples = record_controls(raw,args.record_samples)
    elif args.cursor_columns is not None:
        raw, waves = cursor_probe(raw,args.cursor_columns)
    elif args.lines is not None:
        pieces = raw.split(b"\n", args.lines)
        if args.lines <= 0 or len(pieces) <= args.lines or not pieces[-1]:
            p.error("expected a proper prefix")
        raw = b"\n".join(pieces[:-1])
        waves = stream_prefix.plan(raw)
    else:
        if not args.point or not args.certificate or not args.joint:
            p.error("provide point, certificate and joint module end")
        m = blocks.normalize(raw, packing.read(args.point), args.certificate.read_bytes())
        waves, d = frame.plan(m, 96, 384)
        frame.stream_library(waves)
        frame.staged(waves, raw, d, m[7], len(m[1]), m[5], m[6], stream=True)
        waves = split_controls(waves, args.joint)
    result = profile(raw, waves, args.out, args.jobs, samples=samples)
    for node in result["modules"]:
        print(node["declarations"][-1], node["seconds"], node["observed_bytes"])
