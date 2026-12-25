"""Shared baseline for development comparisons. Never derive the expected pin from the live lock."""
from core.math import load
from . import freeze

PIN = load(freeze.ROOT / "tests/p7/baseline.json")["expected"]


def inventory():
    result = freeze.verify(expect=PIN)
    if result["status"] != "unchanged":
        raise ValueError("protected source drift")
    return result["current"]
