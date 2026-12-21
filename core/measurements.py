"""Check a named vector of exact quantities against an external snapshot and decision time."""
from datetime import datetime, timezone
import re

from core.dimensions import parse
from core.math import Diagnostic, NUMERIC, canonical, fields, identity, scalar
from core.wire import INTEGER_DIGITS

SCHEMA = "orproof.measurements.v1"
RATES = "orproof.measurement-rates.v1"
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


def _window(row, path, frozen, decision):
    issued, start, end = (timestamp(row[k], path+"/"+k) for k in ("issued_at", "valid_from", "valid_until"))
    if end <= max(start, issued):
        raise Diagnostic("E_TIME", path+"/valid_until", "after issue and start", row["valid_until"])
    reasons = []
    if issued > frozen:
        reasons.append("unavailable_at_cutoff")
    if start > frozen:
        reasons.append("not_yet_valid")
    if end <= decision:
        reasons.append("expired")
    return end, reasons


def _rates(document, subject, field, unit):
    fields(document, "/rates", ("schema","subject","field","unit","rules"))
    if (document["schema"], document["subject"], document["field"], document["unit"]) != (
            RATES, subject, field, unit):
        raise Diagnostic("E_SCOPE", "/rates", "same subject, field and target unit", "mismatch")
    if type(document["rules"]) is not list or not document["rules"]:
        raise Diagnostic("E_TYPE", "/rates/rules", "nonempty array", "invalid")
    result = {}
    for i, rule in enumerate(document["rules"]):
        path = f"/rates/rules/{i}"
        fields(rule, path, ("key","record","from_unit","factor","source","revision",
                            "issued_at","valid_from","valid_until"))
        key = label(rule["key"], path+"/key")
        if key in result:
            raise Diagnostic("E_DUPLICATE", path+"/key", "one direct conversion", "repeated")
        for k in ("source", "revision"):
            label(rule[k], path+"/"+k)
        parse(rule["from_unit"], path+"/from_unit")
        factor = scalar("Rat", rule["factor"], path+"/factor")
        if factor <= 0:
            raise Diagnostic("E_RANGE", path+"/factor", "positive factor", "invalid")
        result[key] = path, rule, factor
    return result


def _convert(value, factor, kind, path):
    if value is None:
        return None
    product = scalar("Rat", value, path) * factor
    if max(abs(product.numerator), product.denominator) >= 10 ** INTEGER_DIGITS:
        raise Diagnostic("E_BUDGET", path, "wire-sized exact result", "too large")
    if kind == "Rat":
        return canonical(product)
    if product.denominator != 1:
        raise Diagnostic("E_UNIT", path, "integral result without rounding", "fractional")
    return scalar(kind, product.numerator, path)


def assess(document, *, subject, field, keys, unit, kind, cutoff, now, scenario=None, rates=None):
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
    conversions = {} if rates is None else _rates(rates, subject, field, unit)
    for i, row in enumerate(rows):
        path = f"/records/{i}"
        fields(row, path, ("key", "value", "unit", "kind", "scenario", "source", "revision",
                           "issued_at", "valid_from", "valid_until"))
        key = label(row["key"], path+"/key")
        if key not in members:
            raise Diagnostic("E_KEY", path+"/key", "declared coordinate", key)
        if key in by_key:
            raise Diagnostic("E_DUPLICATE", path+"/key", "one record per coordinate", key)
        if (row["unit"] != unit) != (key in conversions):
            raise Diagnostic("E_UNIT", path+"/unit", "one rule per changed unit", "mismatch")
        for k in ("source", "revision"):
            label(row[k], path+"/"+k)
        if row["kind"] not in ("observed", "forecast"):
            raise Diagnostic("E_SOURCE", path+"/kind", "observed or forecast", row["kind"])
        forecast = row["kind"] == "forecast"
        if forecast:
            label(row["scenario"], path+"/scenario")
        elif row["scenario"] is not None:
            raise Diagnostic("E_SOURCE", path+"/scenario", None, row["scenario"])
        end, reasons = _window(row, path, frozen, decision)
        expiries.append(end)
        record = identity("measurement", row)
        check = dict(key=key, kind=row["kind"], scenario=row["scenario"], source=row["source"],
                     revision=row["revision"], reasons=reasons, record=record)
        if key in conversions:
            loc, rule, factor = conversions.pop(key)
            if rule["record"] != record or rule["from_unit"] != row["unit"]:
                raise Diagnostic("E_SCOPE", loc, "matching measurement and source unit", "mismatch")
            expiry, unavailable = _window(rule, loc, frozen, decision)
            expiries.append(expiry)
            reasons.extend("rate_"+reason for reason in unavailable)
            check["conversion"] = dict(rule=identity("measurement-rate", rule), source=rule["source"],
                                       revision=rule["revision"], from_unit=rule["from_unit"],
                                       factor=canonical(factor), valid_until=rule["valid_until"], rounding="none")
            value = _convert(row["value"], factor, kind, path+"/value")
        else:
            value = None if row["value"] is None else canonical(scalar(kind, row["value"], path+"/value"))
        if value is None:
            reasons.append("unknown")
        if forecast and row["scenario"] != scenario:
            reasons.append("forecast_not_authorized")
        by_key[key] = value, check
    if conversions:
        raise Diagnostic("E_KEY", "/rates/rules", "no unused conversions", "unmatched key")
    checks = [by_key[k][1] if k in by_key else dict(key=k, reasons=["missing"]) for k in axis]
    ready = all(not r["reasons"] for r in checks)
    forecasts = [r["key"] for r in checks if r.get("kind") == "forecast"]
    result = dict(status="ready" if ready else "blocked", subject=subject, field=field, unit=unit,
                  scalar=kind, cutoff=cutoff, now=now, scenario=scenario, forecasts=forecasts,
                  checks=checks, source=identity(SCHEMA, document),
                  valid_until=min(expiries).isoformat() if ready else None,
                  values=[by_key[k][0] for k in axis] if ready else None,
                  scope="conditional" if forecasts else "snapshot", source_authenticity="unverified")
    if rates is not None:
        result["rates"] = identity(RATES, rates)
        return dict(result, id=identity("orproof.measurement-check.v2", result))
    return dict(result, id=identity("orproof.measurement-check.v1", result))
