"""Compatibility import for experiments.cross_task."""
import sys
from experiments import cross_task as _implementation

if __name__ == "__main__":
    raise SystemExit(_implementation.main())

sys.modules[__name__] = _implementation
