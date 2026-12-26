"""Typed JSON boundary for math modules. Only checked literals reach Lean."""
import re

from core.math import Diagnostic
from core.math.data import fields
from core.wire import MODULE, limit


def shape(rows, signature):
    """Expand the builder's canonical type, substituting nested type parameters."""
    remaining = MODULE.nodes

    def expand(text, env, depth):
        tokens = iter(re.findall(r"\(|\)|[^ ()]+", text))

        def read(token, level):
            nonlocal remaining
            remaining -= 1
            limit("/data", "type_nodes", MODULE.nodes, MODULE.nodes-remaining)
            limit("/data", "type_depth", MODULE.depth, level)
            args = []
            if token == "(":
                token = next(tokens)
                while (arg := next(tokens)) != ")":
                    args.append(read(arg, level+1))
            if token in env:
                return env[token]
            if token in ("Int", "Nat", "Bool", "List"):
                return token, args
            if not re.fullmatch(r"Obj[0-9]+", token):
                raise ValueError("external values require Int, Nat, Bool, List or records")
            row = rows[int(token[3:])]
            bound = {f"T{i}": value for i,value in enumerate(args)}
            return token, {k:expand(t,bound,level+1)
                           for k,t in zip(row["params"],row["parameter_types"],strict=True)}

        return read(next(tokens),depth)

    return expand(signature,{},1)


def literal(schema, value, path):
    """Encode an input or a returned value for a typed Lean equality."""
    name, children = schema
    if name == "Bool" and type(value) is bool:
        return "true" if value else "false"
    if name in ("Int","Nat") and type(value) is int:
        if name=="Nat" and value<0:
            raise Diagnostic("E_RANGE",path,name,value)
        return f"({value})"
    if name == "List" and type(value) is list:
        return "["+", ".join(literal(children[0],x,f"{path}/{i}") for i,x in enumerate(value))+"]"
    if name.startswith("Obj"):
        fields(value,path,children)
        args = [literal(t,value[k],path+"/"+k) for k,t in children.items()]
        return "("+name+".mk "+" ".join(args)+")"
    raise Diagnostic("E_TYPE",path,name,type(value).__name__)


def render(schema, term):
    """Lean expression producing JSON without requiring user serialization code."""
    budget = MODULE.nodes

    def emit(node, expr, depth):
        nonlocal budget
        budget -= 1
        limit("/output","nodes",MODULE.nodes,MODULE.nodes-budget)
        limit("/output","depth",MODULE.depth,depth)
        name, children = node
        if name == "List":
            var = f"v{depth}"
            item = emit(children[0],var,depth+1)
            return f'("[" ++ String.intercalate "," (List.map (fun {var} => {item}) {expr}) ++ "]")'
        if name.startswith("Obj"):
            parts = []
            for i,(key,child) in enumerate(children.items()):
                if not re.fullmatch(r"\w+",key):
                    raise ValueError("invalid record field")
                field = emit(child,f"({name}.f{i} {expr})",depth+1)
                parts.append(f'"\\"{key}\\":" ++ {field}')
            return '("{" ++ '+ ' ++ "," ++ '.join(parts)+' ++ "}")'
        return f"(toString {expr})"

    return emit(schema,term,1)
