"""Shared, untrusted lowering for feedback backends. Keep original program identities."""
from dataclasses import replace

from core.math import Term
from core.program.lower import Block


class Unsupported(ValueError):
    def __init__(self, path, message):
        super().__init__(message)
        self.path = path


def flatten(program):
    """Inline scalar helpers with fresh frames and explicit contract checks."""
    root,*helpers = program.procedures
    if not helpers:
        return root
    functions = {p.name:p for p in helpers}
    blocks,layout = list(root.blocks),list(root.layout)

    def expand(pc, stack):
        call = blocks[pc]
        dest,name,actual,_ = call.args
        if name in stack or name not in functions:
            raise Unsupported(call.path,"recursive feedback helper")
        f = functions[name]
        if any(kind not in ("Int","Nat","Bool") for _,kind,_ in f.layout):
            raise Unsupported(call.path,"scalar helper frame required")
        if len(blocks)+len(f.blocks)+len(f.requires)+len(f.ensures)+1 > 2048:
            raise Unsupported(call.path,"expanded feedback graph exceeds 2048 blocks")
        slots = {"result":dest}
        for key,kind,mutable in f.layout:
            slots[key] = "@"+str(len(layout))
            layout.append((slots[key],kind,mutable))

        def rename(t):
            if t.op=="global":
                return replace(t,value=slots.get(t.value,t.value))
            return replace(t,args=tuple(map(rename,t.args)))

        pre = list(f.requires)
        if f.decreases is not None:
            rank = f.decreases
            zero = Term("literal","Nat",(),0,rank.path)
            pre.append(Term("<=","Bool",(zero,rank),None,rank.path))
        base = len(blocks)+len(pre)
        post = base+len(f.blocks)
        # Copy every argument before checking the callee, including unused parameters.
        writes = tuple((slots[k],None,t) for (k,_),t in zip(f.params,actual,strict=True))
        blocks[pc] = Block("update",writes,len(blocks) if pre else base+f.entry,-1,call.path)
        for i,t in enumerate(pre):
            target = len(blocks)+1 if i+1<len(pre) else base+f.entry
            blocks.append(Block("assert",(rename(t),),target,-1,t.path))
        for b in f.blocks:
            op,a = b.op,b.args
            target = base+b.next if b.next>=0 else -1
            alt = base+b.alternate if b.alternate>=0 else -1
            if op=="return":
                op,a,target = "let",(dest,rename(a[0]),None),post if f.ensures else call.next
            elif op in ("if","assert"):
                a = (rename(a[0]),)
            elif op=="let":
                a = (slots[a[0]],rename(a[1]),None)
            elif op=="call":
                a = (slots[a[0]],a[1],tuple(map(rename,a[2])),a[3])
            else:
                raise Unsupported(b.path,"unsupported helper instruction "+op)
            blocks.append(Block(op,a,target,alt,b.path))
        for i,t in enumerate(f.ensures):
            target = len(blocks)+1 if i+1<len(f.ensures) else call.next
            blocks.append(Block("assert",(rename(t),),target,-1,t.path))
        for i in range(base,post):
            if blocks[i].op=="call":
                expand(i,stack+(name,))

    for i,b in enumerate(root.blocks):
        if b.op=="call":
            expand(i,())
    return replace(root,layout=tuple(layout),blocks=tuple(blocks))
