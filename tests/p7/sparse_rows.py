"""Compatibility import for benchmarks.miplib.sparse_rows."""
import sys
from benchmarks.miplib import sparse_rows as _implementation

sys.modules[__name__] = _implementation
