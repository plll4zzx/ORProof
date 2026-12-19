"""Strict, versioned task values. Never accept rounded binary input as a proof."""
from dataclasses import dataclass
from fractions import Fraction
from typing import Optional

from .model import need


def fields(obj, names, where):
    need(type(obj) is dict and set(obj) == set(names.split()), f"E_SCHEMA: {where} expects {names}")


def rational(x):
    need(type(x) in (int, str), "E_RATIONAL: expected integer or exact string")
    try:
        return Fraction(x)
    except (ValueError, ZeroDivisionError) as error:
        raise ValueError(f"E_RATIONAL: invalid rational {x!r}") from error


@dataclass(frozen=True)
class Contract:
    scope: str
    reference: str
    rho: Optional[Fraction]
    nonworse: bool

    @classmethod
    def parse(cls, obj):
        fields(obj, "scope reference rho nonworse", "contract")
        need(obj["scope"] in ("family", "finite"), "E_SCOPE: family or finite")
        need(obj["reference"] in ("workload", "optimum"), "E_REFERENCE: workload or optimum")
        rho = None if obj["rho"] == "minimize" else rational(obj["rho"])
        need(rho is None or rho >= 1, "E_GOAL: expected rho >= 1")
        need(type(obj["nonworse"]) is bool, "E_GOAL: nonworse must be boolean")
        return cls(obj["scope"], obj["reference"], rho, obj["nonworse"])


@dataclass(frozen=True)
class Claim:
    name: str
    scope: str
    status: str
    basis: str
