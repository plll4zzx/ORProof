"""Strict report comparison. Only local validators can supply expected observations."""
from hashlib import sha256
import json
from math import isfinite
from pathlib import Path


class Mismatch(ValueError):
    def __init__(self, path, reason):
        self.path = path
        self.reason = reason
        super().__init__(f"{path}: {reason}")


def require(condition, path, reason):
    if not condition:
        raise Mismatch(path, reason)


def read_report(file):
    """Permit elapsed times but reject duplicate keys, huge inputs and nonfinite numbers."""
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "/"+key, "duplicate field")
            result[key] = value
        return result

    def number(token):
        value = float(token)
        require(isfinite(value), "/", "nonfinite number")
        return value

    limit = 4 * 1024 * 1024
    with Path(file).open("rb") as stream:
        raw = stream.read(limit+1)
    require(len(raw) <= limit, "/", "report too large")
    try:
        result = json.loads(raw.decode("utf-8-sig"), object_pairs_hook=pairs,
                            parse_float=number, parse_constant=number)
    except (UnicodeError, json.JSONDecodeError, RecursionError) as exc:
        raise Mismatch("/", "invalid report") from exc
    require(type(result) is dict, "/", "expected a report object")
    return result, sha256(raw).hexdigest()


# Only these slots in the trusted reconstruction are non-reproducible.
ELAPSED = object()
ENVIRONMENT = object()


def compare(actual, expected, path):
    if expected is ELAPSED:
        require(type(actual) in (int, float) and 0 <= actual < float("inf"), path, "invalid seconds")
    elif expected is ENVIRONMENT:
        require(type(actual) is str, path, "invalid host attribute")
    elif type(expected) is dict:
        require(type(actual) is dict, path, "expected object")
        for key in expected:
            require(key in actual, path+"/"+key, "missing field")
            compare(actual[key], expected[key], path+"/"+key)
        for key in actual.keys()-expected.keys():
            raise Mismatch(path+"/"+key, "unexpected field")
        if expected.get("total_seconds") is ELAPSED and expected.get("seconds") is ELAPSED:
            require(actual["total_seconds"] >= actual["seconds"], path+"/total_seconds", "inverted times")
    elif type(expected) in (tuple, list):
        require(type(actual) is list and len(actual) == len(expected), path, "wrong list size")
        for i, value in enumerate(expected):
            compare(actual[i], value, f"{path}/{i}")
    else:
        require(type(actual) is type(expected) and actual == expected, path, "different value")


def access_status(events, barrier):
    """A supplied event sequence can disprove isolation but cannot attest completeness."""
    if events is None:
        return "unverified"
    require(type(events) is list, "/access", "expected event sequence")
    for i, item in enumerate(events):
        path = f"/access/{i}"
        require(i <= len(barrier), path, "unexpected event")
        expected = barrier[i] if i < len(barrier) else "references_opened"
        compare(item, expected, path)
    return "order_consistent_unattested" if len(events) == len(barrier)+1 else "unverified"
