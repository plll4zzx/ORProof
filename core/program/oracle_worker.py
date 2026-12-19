"""Local, isolated finite optimization worker. Input is just an order and a list of numbers."""
from fractions import Fraction
import json
import sys


def main():
    request = json.load(sys.stdin)
    values = [Fraction(a, b) for a, b in request["scores"]]
    select = {"argmin.v1": min, "argmax.v1": max}[request["signature"]]
    print(json.dumps({"index": select(range(len(values)), key=values.__getitem__)}))


if __name__ == "__main__":
    main()
