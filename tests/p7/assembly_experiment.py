"""Preserve the original grid summary and CSV command."""
from frontends.experiment import experiment, main


if __name__ == "__main__":
    raise SystemExit(main(legacy=True))
