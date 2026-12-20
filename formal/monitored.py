"""Encode a complete single-frame execution log for kernel replay."""
from core.math import Diagnostic


def require(ok, path, expected):
    if not ok:
        raise Diagnostic("E_TRACE", path, expected, "inconsistent trace")


def encode(procedure, inputs, trace):
    """The bound block selects the event schema. -1 denotes a scalar, never an index."""
    require(type(trace) is list and 1 <= len(trace) <= 512, "/trace", "1..512 events")
    slots = [s for s, _, _ in procedure.layout]
    rows = []
    for i, event in enumerate(trace):
        path = f"/trace/{i}"

        def number(x, minimum=None):
            require(type(x) is int and x.bit_length() <= 256 and (minimum is None or x >= minimum),
                    path, "bounded integer")
            return x

        require(type(event) is dict, path, "event")
        pc = number(event.get("block"), 0)
        require(pc < len(procedure.blocks), path, "known block")
        block = procedure.blocks[pc]
        op = block.op
        require(event.get("procedure") == procedure.name and event.get("op") == op
                and number(event.get("depth")) == 1, path, "single-frame block")
        keys = {"block", "depth", "op", "procedure"}
        row = [pc]
        if op == "phase":
            require(event.get("phase") == block.args[0], path, "phase name")
            keys.add("phase")
        if op in ("if", "while"):
            require(type(event.get("taken")) is bool, path, "branch outcome")
            keys.add("taken")
            row.append(int(event["taken"]))
        if op == "while":
            keys.add("rank")
            row.append(number(event.get("rank"), 0))
        if op == "update":
            keys.add("assignments")
            writes = event.get("assignments")
            require(type(writes) is list and len(writes) == len(block.args), path, "complete writes")
            for triple in writes:
                require(type(triple) is list and len(triple)==3 and triple[0] in slots, path, "write")
                name, pos, value = triple
                row.extend([slots.index(name), -1 if pos is None else number(pos, 0), number(value)])
        if "observations" in event:
            keys.add("observations")
            reads = event["observations"]
            require(type(reads) is list and 1 <= len(reads) <= 512, path, "nonempty input reads")
            for pair in reads:
                require(type(pair) is list and len(pair)==2 and type(pair[0]) is str and pair[0] in inputs,
                        path, "input read")
                name, pos = pair
                row.extend([list(inputs).index(name), -1 if pos is None else number(pos, 0)])
        require(set(event)==keys, path, "exact event fields")
        rows.append(row)
    return rows


def render(procedure, inputs, layout, result, trace):
    from formal.structured import emit
    observed = emit(procedure, inputs, layout, result, monitored=True)
    return observed, encode(procedure, inputs, trace)
