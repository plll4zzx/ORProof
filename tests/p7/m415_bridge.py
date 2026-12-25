"""Compatibility import for archive.bounded_expansion."""
import sys
from archive import bounded_expansion as _implementation

if __name__ == "__main__":
    raise SystemExit(_implementation.main())

sys.modules[__name__] = _implementation
