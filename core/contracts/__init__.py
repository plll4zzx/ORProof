"""Public contract and finite exit-checking interfaces."""
from .spec import Contract, Guarantee, declare_contract, check_preconditions
from .check import check_exit, violation
