"""Compare successive family proofs against a separate, uncached single-file Lean pass."""
from pathlib import Path
import subprocess
import sys
import tempfile

from checks import freeze
from core.math import fields, identity
from core.revision import require
from core.wire import MODULE, REPORT
from formal import family_parts, kernel
from frontends import family_cost, scope_proof, task

SCHEMA = "orproof.family-revisions.v1"
ROOT = kernel.ROOT.parent


def sources(raw, submitted):
    require(submitted is not None, "E_SCOPE", "/candidate", "ordered edits", "missing")
    plan = MODULE.parse(submitted, "/candidate")
    fields(plan, "/candidate", ("schema", "edits"))
    require(plan["schema"] == "orproof.family-edits.v1", "E_SCHEMA", "/candidate", "family edits", "invalid")
    edits = plan["edits"]
    require(type(edits) is list and 1 <= len(edits) <= 8, "E_BUDGET", "/edits", "1..8 edits", "invalid")
    manifest = MODULE.parse(raw, "/task")
    fields(manifest, "/task", ("schema", "imports"))
    refs = manifest["imports"]
    require(type(refs) is dict and "program" in refs, "E_SCHEMA", "/imports", "program", "missing")
    original = task.source(ROOT, "program", refs["program"], original=True)
    chain = [original]
    parent = refs["program"]["sha256"]
    for i, edit in enumerate(edits):
        loc = f"/edits/{i}"
        fields(edit, loc, ("parent", "program"))
        require(edit["parent"] == parent, "E_VERSION", loc+"/parent", "direct parent source", "mismatch")
        chain.append(task.source(ROOT, "program", edit["program"], original=True))
        parent = edit["program"]["sha256"]
        require(parent != edit["parent"], "E_VERSION", loc, "changed program source", "unchanged")
    return chain


def changes(previous, graph, hits):
    def index(nodes):
        return {n:node["key"] for node in nodes for n in node["declarations"]}

    old, new = index(previous), index(graph)
    shared = old.keys() & new.keys()
    reused = sorted(n for n in shared if old[n] == new[n])
    require(hits == [node["key"] for node in graph if node["key"] in old.values()],
            "E_EVIDENCE", "/reuse", "exactly the identical parent modules", "mismatch")
    return dict(added=sorted(new.keys()-old.keys()), removed=sorted(old.keys()-new.keys()),
                rechecked=sorted(shared-set(reused)), reused=reused)


def collect(raw, submitted, baseline, work):
    chain = sources(raw, submitted)
    binding = scope_proof.binding(raw, submitted, baseline)
    session = family_parts.Session(work, scope_proof.binding(raw, None, baseline))
    previous, parent, rows, reuse = [], None, [], []
    for i, source in enumerate(chain):
        result, digest = family_cost.review(raw, source if i else None, baseline, session=session)
        imports = result["binding"]["imports"]
        if not i:
            require(kernel.digest(source) == imports["program"], "E_VERSION", "/program", "bound root", "changed")
            binding = dict(binding, imports=imports)
        require(imports == binding["imports"], "E_VERSION", "/imports", "unchanged task imports", "changed")
        revision = identity("family-revision.v1", [parent, digest])
        rows.append(dict(revision=revision, parent=parent, source=kernel.digest(source),
                         receipt=digest, proof=result["proof"], modules=session.graph))
        if work is not None:
            reuse.append(changes(previous, session.graph, session.reused))
        previous, parent = session.graph, revision
    return dict(binding=binding, revisions=rows), reuse


def cold(collect_fn=collect):
    request = REPORT.parse(REPORT.text(sys.stdin.buffer.read(REPORT.size+1), "/request"), "/request")
    snapshot, _ = collect_fn(request["task"], request["candidate"], request["baseline"], None)
    sys.stdout.buffer.write(REPORT.encode(snapshot, "/cold"))


def independent(raw, submitted, baseline, *, neighborhood=False):
    data = REPORT.encode(dict(task=raw, candidate=submitted, baseline=baseline), "/request")
    script = "from frontends.family_revisions import cold; cold()"
    if neighborhood:
        script = ("from frontends.family_revisions import cold; "
                  "from frontends.neighborhood_revisions import collect; cold(collect)")
    run = subprocess.run([sys.executable, "-B", "-X", "utf8", "-c", script],
                         cwd=ROOT, input=data, capture_output=True, timeout=1800)
    require(run.returncode == 0, "E_EVIDENCE", "/cold", "independent Lean pass", "failed")
    return REPORT.parse(REPORT.text(run.stdout, "/cold"), "/cold")


def review_chain(schema, collect_fn, rebuild, raw, submitted, baseline, *, saved=None, expected=None):
    if expected is not None:
        require(type(saved) is dict and saved.get("schema") == schema and identity(schema, saved) == expected
                and type(saved.get("binding")) is dict
                and all(saved["binding"].get(k) == v for k,v in scope_proof.binding(raw,submitted,baseline).items()),
                "E_EVIDENCE", "/report", "original inputs and retained digest", "mismatch")
    scope_proof.check_baseline(freeze.verify, baseline)
    with tempfile.TemporaryDirectory(dir=kernel.ROOT/".lake") as folder:
        snapshot, delta = collect_fn(raw, submitted, baseline, Path(folder))
    # Delete every incremental module before the fresh interpreter reads the sources.
    encoded = REPORT.encode(snapshot, "/warm")
    require(encoded == REPORT.encode(rebuild(raw, submitted, baseline), "/cold"),
            "E_EVIDENCE", "/cold", "identical bindings, graph, audits, conclusions and runs", "mismatch")
    scope_proof.check_baseline(freeze.verify, baseline)
    result = dict(schema=schema, **snapshot, changes=delta, cold="identical_single_file",
                  origin="submitted", acceptance="open", publication="withheld")
    digest = identity(schema, result)
    require(expected is None or expected == digest, "E_EVIDENCE", "/report", "identical reconstruction", "changed")
    return result, digest


def review(raw, submitted, baseline, *, saved=None, expected=None):
    return review_chain(SCHEMA, collect, independent, raw, submitted, baseline, saved=saved, expected=expected)


def summarize(result):
    return dict(cold=result["cold"], changes=[{k:len(v) for k,v in row.items()} for row in result["changes"]])


def main(argv=None):
    return scope_proof.main(__doc__, review, summarize, argv)


if __name__ == "__main__":
    raise SystemExit(main())
