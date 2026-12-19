"""Versioned entry points. Input formats are always explicit."""
from pathlib import Path

from core.math import Diagnostic, loads
from core.problem import declare
from . import legacy_v04


def bind(path, data, dialect):
    text = Path(path).read_text(encoding="utf-8")
    if dialect == "orproof.problem.v1":
        return declare(loads(text)).bind(data)
    if dialect == "legacy.v04":
        return legacy_v04.bind(text, data)
    raise Diagnostic("E_DIALECT", "/dialect", ["orproof.problem.v1", "legacy.v04"], dialect)
