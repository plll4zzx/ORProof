"""Shared untrusted lowering. Each expanded call has private slots and explicit contracts."""
from dataclasses import replace

from core.math import Term
from core.program.lower import Block

DEPTH = 8


class Unsupported(ValueError):
    def __init__(self, path, message):
        super().__init__(message)
        self.path = path


def flatten(program, depth=DEPTH):
    """Bound recursive expansion, trapping on the next call without inventing a result."""
    if type(depth) is not int or not 1 <= depth <= 32:
        raise ValueError("recursive frame limit must be 1..32")
    root,*helpers = program.procedures
    functions = {p.name:p for p in helpers}
    blocks,layout = list(root.blocks),list(root.layout)

    def expand(pc, level, parent_rank):
        call = blocks[pc]
        dest,name,actual,recursive = call.args
        f = functions[name]
        level = level+1 if recursive else 1
        if level>depth:
            trap = Term("literal","Bool",(),False,call.path+"/limit")
            blocks[pc] = Block("assert",(trap,),call.next,-1,call.path+"/limit")
            return
        if any(kind not in ("Int","Nat","Bool") for _,kind,_ in f.layout):
            raise Unsupported(call.path,"scalar helper frame required")
        slots = {"result":dest}
        for key,kind,mutable in f.layout:
            slots[key] = "@"+str(len(layout))
            layout.append((slots[key],kind,mutable))

        def rename(t):
            if t.op=="global":
                return replace(t,value=slots.get(t.value,t.value))
            return replace(t,args=tuple(map(rename,t.args)))

        pre = [rename(t) for t in f.requires]
        rank = rename(f.decreases) if f.decreases is not None else None
        if rank is not None:
            zero = Term("literal","Nat",(),0,rank.path)
            pre.append(Term("<=","Bool",(zero,rank),None,rank.path))
        if recursive:
            if parent_rank is None or rank is None:
                raise Unsupported(call.path,"missing recursive rank")
            pre.append(Term("<","Bool",(rank,parent_rank),None,rank.path))

        # All actuals refer only to caller slots. Fresh bindings also work on the stack machine.
        prefix = [("let",(slots[k],t,None),call.path)
                  for (k,_),t in zip(f.params,actual,strict=True)]
        prefix.extend(("assert",(t,),t.path) for t in pre)
        if not prefix:
            prefix.append(("assert",(Term("literal","Bool",(),True,call.path),),call.path))
        base = len(blocks)+len(prefix)-1
        post = base+len(f.blocks)
        if post+len(f.ensures)>2048:
            raise Unsupported(call.path,"expanded feedback graph exceeds 2048 blocks")
        for i,(op,args,path) in enumerate(prefix):
            target = base+f.entry if i+1==len(prefix) else len(blocks)+(i>0)
            block = Block(op,args,target,-1,path)
            if i==0:
                blocks[pc] = block
            else:
                blocks.append(block)

        loops = [b.path+"/4/" for b in f.blocks if b.op=="while"]
        for b in f.blocks:
            op,a = b.op,b.args
            target = base+b.next if b.next>=0 else -1
            alt = base+b.alternate if b.alternate>=0 else -1
            if op=="return":
                if any(b.path.startswith(path) for path in loops):
                    raise Unsupported(b.path,"early return inside helper loop")
                op,a,target = "let",(dest,rename(a[0]),None),post if f.ensures else call.next
            elif op in ("if","assert"):
                a = (rename(a[0]),)
            elif op in ("let","state"):
                a = (slots[a[0]],rename(a[1]),None)
            elif op=="update":
                a = tuple((slots[k],None,rename(t)) for k,_,t in a)
            elif op=="while":
                a = (rename(a[0]),tuple(map(rename,a[1])),rename(a[2]))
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
                expand(i,level,rank)

    for i,b in enumerate(root.blocks):
        if b.op=="call":
            expand(i,0,None)
    return replace(root,layout=tuple(layout),blocks=tuple(blocks))
