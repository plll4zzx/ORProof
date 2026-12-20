"""Local control-flow obligations and separately audited mathematical search rules."""
from core.math import Diagnostic
from formal import kernel
from formal.loops import _require

# Rule names are internal constants. No program text becomes a Lean identifier.
RULES = {
    "frontier": (("root_coverage", "start"),),
    "split": (("child_coverage", "exactRange"), ("child_coverage", "split"),
              ("rank_decrease", "splitMass"), ("rank_decrease", "splitRank")),
    "exclude": (("region_empty", "exclude"), ("region_empty", "eraseRank")),
    "visit": (("incumbent_monotone", "visit"), ("incumbent_monotone", "exclude"),
              ("incumbent_monotone", "prune"), ("incumbent_monotone", "eraseRank")),
    "prune": (("no_improvement", "prune"), ("no_improvement", "eraseRank")),
    "finish": (("exit_contract", "finish"), ("exit_contract", "infeasible")),
    "suspend": (("root_bounds", "suspend"),),
}
SOURCES = ("frontier.py", "ORProof/Loop.lean", "box_trace.py", "ORProof/Frontier.lean", "ORProof/Regions.lean",
           "../core/program/search.py", "../core/search/boxes.py", "../core/search/intervals.py")


def audit(generator, attempts):
    """Check the imported conditional rules. Never infer a concrete interval from a flag."""
    links = generator.region_rules
    composition = ["ORProof.Frontier."+n for n in ("Move.sound","Stop.sound","total")]
    names = sorted({item["theorem"] for item in links} | set(composition))
    source = "import ORProof.Audit\nimport ORProof.Frontier\n" + "".join(
        f"run_cmd ORProof.audit `{name}\n" for name in names)
    built = kernel.lake(kernel.ROOT, "build", "ORProof.Frontier")
    if built.returncode:
        raise Diagnostic("E_KERNEL", "/frontier", "compiled frontier semantics", built.stdout[-600:])
    status, axioms, log = kernel.audited_module(kernel.ROOT, source, names)
    if status != "accepted" or set(axioms) != set(names):
        raise Diagnostic("E_KERNEL", "/frontier", "audited conditional rules", [status,log[-600:]])
    attempts.append(dict(module=kernel.digest(source), declarations=names, status=status))
    return dict(status="conditional", bindings=links, axioms=axioms, module=kernel.digest(source),
                composition=composition, refinement="open",
                cost="minimize_or_negate", coverage="open", interpreter="open",
                premises=["root_domain", "live_partition", "interval_soundness", "singleton_evaluation",
                          "incumbent_update", "field_projection", "rank_factorization",
                          "safe_state", "progress", "allowed_transitions", "justified_exits"])


def flag(ctx):
    return f"(0 < {ctx.fresh('Nat')})"


def refresh(ctx, count, rank):
    slots = ctx.region
    ctx.env.update({slots[""]:count, slots["rank"]:rank, slots["found"]:flag(ctx),
                    slots["closed"]:flag(ctx)})
    ctx.focused = False
    for key in ("empty","prunable","free","first","last"):
        ctx.env.pop(slots[key],None)


def cut(ctx):
    # Forget focus at a loop head. A later destructive operation must refocus.
    count, rank = ctx.fresh("Nat"), ctx.fresh("Nat")
    refresh(ctx, count, rank)
    ctx.assumptions.append(f"{count} ≤ {rank}")


def tick(ctx):
    # Other instructions also consume steps. No monotonicity or wall time is assumed.
    if ctx.region:
        ctx.env[ctx.region["left"]] = ctx.fresh("Nat")


def field(ctx, key):
    return ctx.env[ctx.region[key]]


def search(g, b, ctx):
    op = b.op
    for kind, name in RULES.get(op, ()):
        g.region_rules.append(dict(path=b.path, route=list(ctx.route), op=op,
                                   obligation=g.links[b.path][kind], kind=kind,
                                   theorem="ORProof.Frontier."+name,
                                   step=g.graph["sites"][b.path+"#step"]["key"]))
    if op == "frontier":
        ctx.region = dict(b.args[0])
        ctx.env[ctx.region["bounded"]] = "(0 = 0)" if g.bounded else "(0 = 1)"
        # The root is the sole pending region. Even a singleton weighs one.
        rank = ctx.fresh("Nat")
        ctx.assumptions.append(f"1 ≤ {rank}")
        refresh(ctx, "(1 : Int)", rank)
        ctx.env[ctx.region["found"]] = "(0 = 1)"
        ctx.env[ctx.region["closed"]] = "(0 = 1)"
        g.emit(ctx, b, "rank_nonnegative", [f"0 ≤ {rank}"])
        return
    _require(ctx.region, b.path, "initialized frontier", op)
    q, rank = field(ctx,""), field(ctx,"rank")
    if op == "finish":
        g.emit(ctx,b,"global_closure",[f"{q} = 0 ∨ {field(ctx,'closed')}"])
        return
    if op == "suspend":
        g.emit(ctx,b,"frontier_coverage",[field(ctx,"bounded"), f"0 < {q}"])
        return
    if op == "focus":
        index = ctx.expr(b.args[0])
        g.emit(ctx,b,"live_region",[f"0 ≤ {index}",f"{index} < {q}"])
        ctx.assumptions.extend([f"0 ≤ {index}",f"{index} < {q}"])
        ctx.focused = True
        for key in ("free","first","last"):
            ctx.env[ctx.region[key]] = ctx.fresh("Nat")
        for key in ("empty","prunable"):
            ctx.env[ctx.region[key]] = flag(ctx)
        ctx.assumptions.append(f"{field(ctx,'prunable')} → {field(ctx,'found')}")
        return
    _require(ctx.focused, b.path, "focus on every incoming edge", op)
    free = field(ctx,"free")
    if op == "split":
        axis, values = b.args
        _require(values is None, b.path, "canonical full interval split", "explicit values")
        _require(axis.op=="global" and axis.value in (ctx.region["first"],ctx.region["last"]),
                 b.path, "first or last free coordinate", axis.op)
        g.emit(ctx,b,"child_coverage",[f"0 < {free}"])
    elif op == "prune":
        g.emit(ctx,b,"incumbent_witness",[field(ctx,"found")])
        g.emit(ctx,b,"no_improvement",[field(ctx,"prunable")])
    elif op == "exclude":
        g.emit(ctx,b,"region_empty",[field(ctx,"empty")])
    elif op == "visit":
        g.emit(ctx,b,"singleton",[f"{free} = 0"])
    else:
        _require(False, b.path, "region operation", op)

    # Parameterize the post-state by the remaining rank and the removed
    # region's factors. The old and new rank are not arbitrary ordered symbols.
    rest, factor = ctx.fresh("Nat"), ctx.fresh("Nat")
    ctx.assumptions.extend([f"{q} - 1 ≤ {rest}", f"1 ≤ {factor}"])
    count = f"({q} - 1)"
    after = rest
    if op == "split":
        width, mass = ctx.fresh("Nat"), ctx.fresh("Nat")
        # mass is width * factor, bounded below by width.
        ctx.assumptions.extend([f"2 ≤ {width}", f"{width} ≤ {mass}"])
        count = f"({count} + {width})"
        after = f"({rest} + {mass})"
    ctx.assumptions.append(f"{rank} = {after} + {factor}")
    if op == "split":
        g.emit(ctx,b,"rank_decrease",[f"{after} < {rank}",f"{count} ≤ {after}"])
    refresh(ctx,count,after)
