"""Compatibility import for experiments.reviewed_package."""
import sys
from experiments import reviewed_package as _implementation

if __name__ == "__main__":
    raise SystemExit(_implementation.main())

sys.modules[__name__] = _implementation
