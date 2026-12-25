"""Compatibility import for benchmarks.miplib.index."""
import sys
from benchmarks.miplib import index as _implementation

if __name__ == "__main__":
    raise SystemExit(_implementation.main())

sys.modules[__name__] = _implementation
