"""Compatibility import for archive.relocation."""
import sys
from archive import relocation as _implementation

sys.modules[__name__] = _implementation
