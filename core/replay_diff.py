"""Localize a rejected JSON replay without disclosing submitted values or user-defined keys."""
import re

from core.math import Diagnostic


# Only fields of the rebuilt report can contribute to the public location.
# Stop before any table indexed by a declaration, path, digest or theorem name.
FIELDS = frozenset("""
    schema direction selector actions scope parameter_order decision_order units library_refs
    source_refs task_ref problem_ref contract_ref analysis_ref instance_ref revision_ref program_ref
    reference_ref subject_ref transform_refs goal_refs goals origin_map dependencies dimensions
    trust_manifest id status kind path term parent revision introduced invalidated unchanged prior_exit
    same_instance_claim local module point counts cost trace output exit steps reads writes comparisons
    checked_points objective value reference amount block op depth rank taken observations index
    implementation decision projection binding clauses correspondence original family quantifier
    scenario rule source axioms libraries toolchain conclusion coverage execution proof changes
    compiled history result structured_trace evidence
""".split())
TABLES = frozenset("""
    origin_map source_refs dependencies dimensions units point axioms libraries
""".split())
SOURCE = re.compile(r"/(?:direction|objective|(?:constraints|assumptions|guarantees)/[0-9]+|scenarios/[0-9]+/rows/[0-9]+)")


def first_difference(left, right, parts=()):
    """Compare JSON kinds exactly. Python tuples and lists encode the same JSON arrays."""
    if isinstance(left, (list, tuple)) and isinstance(right, (list, tuple)):
        for i, (a,b) in enumerate(zip(left, right)):
            found = first_difference(a, b, parts+(i,))
            if found:
                return found
        if len(left) != len(right):
            return parts+(min(len(left),len(right)),), "missing" if len(left) > len(right) else "extra"
    elif type(left) is not type(right):
        return parts, "kind"
    elif isinstance(left, dict):
        # Inspect known fields before unexpected ones. Prefer body differences to dependent ids.
        for key in sorted(left, key=lambda k: (k in ("id", "digest"), k)):
            if key not in right:
                return parts+(key,), "missing"
            found = first_difference(left[key], right[key], parts+(key,))
            if found:
                return found
        if len(right) > len(left):
            return parts+(min(k for k in right if k not in left),), "extra"
    elif left != right:
        return parts, "value"


def _public(parts, reason):
    safe = []
    for i, key in enumerate(parts):
        if type(key) is int:
            safe.append(str(key))
        elif key not in FIELDS or (i == len(parts)-1 and reason == "extra"):
            break
        else:
            safe.append(key)
            if key in TABLES:
                break
    return "".join("/"+k for k in safe)


def _origin(root, parts, compiled, rebuilt):
    """Only follow links reconstructed before reading the corresponding claim."""
    if not compiled or not parts:
        return None
    key = None
    if root == "/compiled":
        if parts[0] == "direction":
            key = "problem/direction"
        elif len(parts) > 1:
            i = parts[1]
            if parts[0] == "origin_map":
                key = i
            elif (parts[0] in ("goals", "goal_refs") and type(i) is int and
                  i < len(compiled[parts[0]])):
                item = compiled[parts[0]][i]
                key = item["id"] if parts[0] == "goals" else item
    elif root == "/proof" and parts[:2] == ("correspondence", "clauses") and len(parts) > 2:
        i = parts[2]
        rows = rebuilt["correspondence"]["clauses"]
        if type(i) is int and i < len(rows):
            key = "problem"+rows[i]["path"]
    elif root == "/execution" and parts[:2] == ("exit", "goals") and len(parts) > 2:
        i = parts[2]
        rows = rebuilt["exit"]["goals"]
        if type(i) is int and i < len(rows):
            path = rows[i].get("path", "")
            if re.fullmatch(r"/contract/guarantees/[0-9]+", path):
                return dict(module="contract", path=path[len("/contract"):])
    item = compiled["origin_map"].get(key, {})
    if item.get("module") not in ("problem", "program", "contract", "patch"):
        return None
    pos = dict(module=item["module"])
    if SOURCE.fullmatch(item.get("path", "")):
        pos["path"] = item["path"]
    for attr in ("line", "column"):
        if type(item.get(attr)) is int:
            pos[attr] = item[attr]
    return pos if len(pos) > 1 else None


class ReplayMismatch(Diagnostic):
    """Trusted callers receive an escaped JSON pointer. CLI callers receive its safe prefix."""

    def __init__(self, root, rebuilt, saved, compiled=None):
        parts, reason = first_difference(rebuilt, saved) or ((), "encoding")
        suffix = "".join("/"+str(k).replace("~","~0").replace("/","~1") for k in parts)
        super().__init__("E_EVIDENCE", root+suffix, "independently reconstructed", reason)
        self.public = dict(code=self.code, path=root+_public(parts, reason), reason=reason, redacted=True)
        origin = _origin(root, parts, compiled, rebuilt)
        if origin:
            self.public["origin"] = origin
