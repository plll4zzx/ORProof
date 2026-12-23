"""Select scalar proof components and schedule independent tasks in one local batch."""
import subprocess
import sys

from checks import freeze
from core.math import identity
from core.revision import require
from core.wire import MODULE, REPORT
from formal import family_goal, family_graph as family, family_reuse, kernel
from frontends import family_evidence as evidence, family_revisions, scope_proof

SCHEMA = "orproof.composed-series.v1"
SEQUENCE = dict(file="StackSequence.lean",
                sha256="3f786766bfe508079e5f0740bfcd3f0141adabcffb7e58e75e4b41e9aeab58ac")
SEQUENCE_KIT = identity("orproof.sequence-kit.v1", [family.SCALAR_PIN, SEQUENCE])


def select(current):
    procs = current.revision.program.procedures
    loops = [b for proc in procs for b in proc.blocks if b.op == "while"]
    if len(loops) <= 1:
        profile, pin = family.scalar_profile(current)
        return profile, pin, family.SCALAR_PIN
    index = current.index()
    kind = current.analysis.guarantee.kind
    require(len(procs) == 1 and all(b.path.startswith("/body/") and b.path.count("/") == 2 for b in loops),
            "E_CAPABILITY", "/program", "consecutive top-level loops in one procedure", len(loops))
    require(index["scope"] == "family" and index["actions"] == "all" and
            kind in ("optimal", "ratio") and not family_goal.branching(current)
            and not index["transform_refs"] and not index["editable_nodes"],
            "E_CAPABILITY", "/task", "direct deterministic optimal or ratio family without edits", "unsupported")
    # Extend the reviewed loop strategy only at its continuation. No task or algorithm names.
    kit = MODULE.parse(family._read("ScalarKit.json", ".json", family.SCALAR_PIN), "/kit")
    route = kit["routes"]["loop"]
    source = route.pop("entries")[kind]
    root = "sourceOptimal" if kind == "optimal" else "sourceRatio"
    route["declarations"].extend(route["namespace"]+"."+n for n in (root, "translation", "checked"))
    route["proof"].append(dict(SEQUENCE))
    profile = dict(route, source=source, context={k:index[k] for k in family.CONTEXT},
                   imports={k:index["source_refs"][k]["sha256"] for k in family.IMPORTS})
    family.context(profile, index)
    return profile, identity("orproof.scalar-profile.v1", profile), SEQUENCE_KIT


class LibraryBatch(family_reuse.Session):
    """Only the pinned library may have batch scope. Task modules are always freshly audited."""

    def audit(self, parts, code, names, task, version, *, actions="all"):
        require(type(parts) is family_reuse.Library and task in self.binding["tasks"],
                "E_SCOPE", "/library", "reviewed library for this batch", "mismatch")
        library = identity("orproof.shared-library.v1", [kernel.digest(code), names])
        return super().audit(parts, code, names, library, version, actions=actions)


def collect(raw, submitted, baseline, work):
    requests = REPORT.parse(raw, "/series")
    binding = scope_proof.binding(raw, submitted, baseline)
    tasks = [req["task"] for req in requests]
    require(1 <= len(tasks) <= 8 and len(set(tasks)) == len(tasks),
            "E_SCOPE", "/series", "1..8 distinct tasks", len(tasks))
    reports, rows, session = [], [], None
    for req in requests:
        manifest = MODULE.parse(req["source"], "/task")
        current, _ = evidence.snapshot(manifest, [])
        profile, pin, kit = select(current)
        require((current.task_ref, current.id, pin, kit) ==
                (req["task"], req["revision"], req["profile"], req["kit"]),
                "E_VERSION", "/series", "same task, revision and proof profile", "changed")
        bundle = family._bundle(profile)
        # Keep the local continuation macro with the theorem. It is never a library hit.
        count = len(profile["proof"]) - int(kit == SEQUENCE_KIT)
        if work is not None and (session is None or session.binding["shared"] != count):
            session = LibraryBatch(work, dict(binding, tasks=tasks, shared=count))
        report = evidence.reconstruct(manifest, [], bundle, session=session, details=True)
        reports.append(report)
        if session is not None:
            # End this root. No candidate, edits, goals or local proof cache pass to the next task.
            row, = session.rows
            rows.append(row)
            session.rows.clear()
    changes = evidence.explain(rows, [r["revisions"][0] for r in reports]) if work is not None else []
    return dict(binding=binding, reports=reports), changes


def independent(raw, submitted, baseline):
    request = REPORT.encode(dict(task=raw, candidate=submitted, baseline=baseline), "/request")
    script = ("from frontends.family_revisions import cold; "
              "from frontends.compose_series import collect; cold(collect)")
    proc = subprocess.run([sys.executable, "-B", "-X", "utf8", "-c", script],
                          cwd=freeze.ROOT, input=request, capture_output=True, timeout=1800)
    require(proc.returncode == 0, "E_EVIDENCE", "/cold", "independent reconstruction", "failed")
    return REPORT.parse(REPORT.text(proc.stdout, "/cold"), "/cold")


def review(candidates, baseline, saved, expected):
    request = [dict(source=raw, task=plan["task"], revision=plan["revision"], profile=plan["profile"],
                    kit=plan["kit"], plan=identity("orproof.scalar-plan.v1", plan))
               for raw, _, plan in candidates]
    raw = REPORT.encode(request, "/series").decode("utf8")
    kernel.build(kernel.ROOT)
    return family_revisions.review_chain(SCHEMA, collect, independent, raw, None, baseline,
                                         saved=saved, expected=expected)


def costs(row):
    library, revision = row["modules"]
    local = row.get("local", {})
    reused = row["declarations"]["reused"]
    require(set(reused) <= set(library["declarations"]) and not local.get("reused"),
            "E_EVIDENCE", "/reuse", "only audited library declarations", "task-specific reuse")
    return dict(library=library["key"], library_hit=bool(reused), reused_declarations=len(reused),
                revision_declarations=len(revision["declarations"]), family_modules=row["modules_checked"],
                family_source_bytes=row["bytes_checked"], cold_family_source_bytes=row["cold_bytes"],
                local_modules=len(local.get("modules", [])), local_rechecked=len(local.get("rechecked", [])))
