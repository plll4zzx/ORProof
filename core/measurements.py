"""Check a named vector of exact quantities against an external snapshot and decision time."""
from datetime import datetime, timezone
import re

from core.dimensions import parse
from core.math import Diagnostic, NUMERIC, canonical, fields, identity, scalar

SCHEMA = "orproof.measurements.v1"
STAMP = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:Z|[+-](?:[01][0-9]|2[0-3]):[0-5][0-9])")


def timestamp(value, path):
    if type(value) is str and STAMP.fullmatch(value) and not value.endswith("-00:00"):
        try:
            return datetime.fromisoformat(value.replace("Z", "+00:00")).astimezone(timezone.utc)
        except (ValueError, OverflowError):
            pass
    raise Diagnostic("E_TIME", path, "second resolution and explicit UTC offset", value)


def label(value, path):
    if type(value) is not str or not value or value != value.strip():
        raise Diagnostic("E_LABEL", path, "nonempty label without outer whitespace", value)
    return value


def assess(document, *, subject, field, keys, unit, kind, cutoff, now, scenario=None):
    """No partial vector is supplied on failure. A forecast needs a named assumption.

    The cutoff is when the snapshot was taken. Later observations cannot repair a
    historical knowledge gap, even if they are available at the new decision time.
    """
    fields(document, "", ("schema", "subject", "field", "records"))
    if document["schema"] != SCHEMA:
        raise Diagnostic("E_SCHEMA", "/schema", SCHEMA, document["schema"])
    for k, v in (("subject", subject), ("field", field)):
        if document[k] != label(v, "/"+k):
            raise Diagnostic("E_SCOPE", "/"+k, v, document[k])
    if type(keys) not in (list, tuple) or not keys or kind not in NUMERIC:
        raise Diagnostic("E_SHAPE", "/keys", "nonempty numeric axis", "invalid")
    axis = [label(k, f"/keys/{i}") for i, k in enumerate(keys)]
    members = set(axis)
    if len(members) != len(axis):
        raise Diagnostic("E_DUPLICATE", "/keys", "unique labels", "repeated")
    parse(unit, "/unit")
    if scenario is not None:
        label(scenario, "/scenario")
    frozen, decision = timestamp(cutoff, "/cutoff"), timestamp(now, "/now")
    if decision < frozen:
        raise Diagnostic("E_TIME", "/now", "at or after snapshot", now)
    rows = document["records"]
    if type(rows) is not list:
        raise Diagnostic("E_TYPE", "/records", "array", type(rows).__name__)
    by_key = {}
    expiries = []
    for i, row in enumerate(rows):
        path = f"/records/{i}"
        fields(row, path, ("key", "value", "unit", "kind", "scenario", "source", "revision",
                           "issued_at", "valid_from", "valid_until"))
        key = label(row["key"], path+"/key")
        if key not in members:
            raise Diagnostic("E_KEY", path+"/key", "declared coordinate", key)
        if key in by_key:
            raise Diagnostic("E_DUPLICATE", path+"/key", "one record per coordinate", key)
        if row["unit"] != unit:
            raise Diagnostic("E_UNIT", path+"/unit", unit, row["unit"])
        for k in ("source", "revision"):
            label(row[k], path+"/"+k)
        if row["kind"] not in ("observed", "forecast"):
            raise Diagnostic("E_SOURCE", path+"/kind", "observed or forecast", row["kind"])
        forecast = row["kind"] == "forecast"
        if forecast:
            label(row["scenario"], path+"/scenario")
        elif row["scenario"] is not None:
            raise Diagnostic("E_SOURCE", path+"/scenario", None, row["scenario"])
        issued, start, end = (timestamp(row[k], path+"/"+k) for k in ("issued_at", "valid_from", "valid_until"))
        if end <= max(start, issued):
            raise Diagnostic("E_TIME", path+"/valid_until", "after issue and start", row["valid_until"])
        expiries.append(end)
        value = None if row["value"] is None else canonical(scalar(kind, row["value"], path+"/value"))
        reasons = []
        if issued > frozen:
            reasons.append("unavailable_at_cutoff")
        if start > frozen:
            reasons.append("not_yet_valid")
        if end <= decision:
            reasons.append("expired")
        if value is None:
            reasons.append("unknown")
        if forecast and row["scenario"] != scenario:
            reasons.append("forecast_not_authorized")
        by_key[key] = (value, dict(key=key, kind=row["kind"], scenario=row["scenario"],
                                   source=row["source"], revision=row["revision"], reasons=reasons,
                                   record=identity("measurement", row)))
    checks = [by_key[k][1] if k in by_key else dict(key=k, reasons=["missing"]) for k in axis]
    ready = all(not r["reasons"] for r in checks)
    forecasts = [r["key"] for r in checks if r.get("kind") == "forecast"]
    result = dict(status="ready" if ready else "blocked", subject=subject, field=field, unit=unit,
                  scalar=kind, cutoff=cutoff, now=now, scenario=scenario, forecasts=forecasts,
                  checks=checks, source=identity(SCHEMA, document),
                  valid_until=min(expiries).isoformat() if ready else None,
                  values=[by_key[k][0] for k in axis] if ready else None,
                  scope="conditional" if forecasts else "snapshot", source_authenticity="unverified")
    return dict(result, id=identity("orproof.measurement-check.v1", result))
