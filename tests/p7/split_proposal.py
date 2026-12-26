"""Compatibility entry point for the original development command."""

if __name__ == "__main__":
    import runpy
    runpy.run_module("orproof.split_search", run_name="__main__")
else:
    from orproof.split_search import close_dependencies, estimate, propose
