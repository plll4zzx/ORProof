"""Compatibility import for benchmarks.miplib.binary."""
import sys
from benchmarks.miplib import binary as _implementation

if __name__ == "__main__":
    raise SystemExit(_implementation.main())

sys.modules[__name__] = _implementation
