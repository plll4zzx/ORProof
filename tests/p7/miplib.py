"""Compatibility import for benchmarks.miplib.batch."""
import sys
from benchmarks.miplib import batch as _implementation

if __name__ == "__main__":
    raise SystemExit(_implementation.main())

sys.modules[__name__] = _implementation
