"""Compatibility import for experiments.invariant_inference."""
import sys
from experiments import invariant_inference as _implementation

sys.modules[__name__] = _implementation
