"""Compatibility entry point for the original development command."""

if __name__ == "__main__":
    import runpy
    runpy.run_module("orproof.packed_split", run_name="__main__")
else:
    from orproof.packed_split import plan, replay, side_model
