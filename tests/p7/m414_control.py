"""Compatibility import for experiments.comparison_trees."""
import sys
from experiments import comparison_trees as _implementation

sys.modules[__name__] = _implementation
