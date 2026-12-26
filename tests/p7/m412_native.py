"""Experimental, untrusted native executor for scalar and bounded-vector ORProof feedback loops."""
from ctypes import CDLL, POINTER, c_longlong
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import perf_counter_ns
from weakref import finalize

from core.math import Vector
from formal import kernel
from tests.p7 import m411 as lab
from tests.p7.m415_inline import Unsupported, flatten
from tests.p7.research_matrix import check


def number(x):
    check(type(x) is int and -(2**63) < x < 2**63, "native integer range")
    return x


def storage(proc):
    """Reserve private state for each local vector after the scalar and rank slots."""
    offset = 2+len(proc.layout)+sum(b.op=="while" for b in proc.blocks)
    vectors = {}
    for key,kind,_ in proc.layout:
        if isinstance(kind,Vector):
            check(kind.element in ("Int","Nat"),"integer vector elements only")
            extent = kind.size
            if extent == "loaded":
                vectors[key] = offset,"width"
                offset += 64
            else:
                if type(extent) is not int or not 0<=extent<=4096:
                    path = next((b.path for b in proc.blocks
                                 if b.op in ("let","state") and b.args[0]==key),"")
                    raise Unsupported(path,"vector extent must be loaded or 0..4096")
                vectors[key] = offset,str(extent)
                offset += extent
    return vectors,offset


def emit(program):
    """Compile only typed operations. No names, source text or strings enter C."""
    proc = flatten(program)
    vectors,_ = storage(proc)
    slots = {name:f"s[{j+2}]" for j,(name,_,_) in enumerate(proc.layout)}
    heads = [i for i,b in enumerate(proc.blocks) if b.op == "while"]
    check(heads, "expected feedback loop")
    lines = ["""typedef long long I;
I resume(I *s, I n, I width, const I *hits, const I *gaps, const I *costs) {
"""]
    ranks = {pc:f"s[{2+len(slots)+i}]" for i,pc in enumerate(heads)}
    # Carry active ranks over yields. A new frame extends n by exactly width.
    for pc,slot in ranks.items():
        term = proc.blocks[pc].args[2]
        if term.op == "-" and term.args[0].op == "global" and term.args[0].value == "n":
            lines.append(f"if ({slot}>=0 && __builtin_add_overflow({slot},width,&{slot})) return -3;")
    lines.append("""  while (s[1] < 1000000) {
    ++s[1];
    switch (s[0]) {""")
    for pc,b in enumerate(proc.blocks):
        lines.append(f"case {pc}: {{")
        def temp():
            return f"v{len(lines)}"

        def address(key,index):
            start,length = vectors[key]
            addr = temp()
            lines.append(f"I {addr} = {index}; if ({addr}<0 || {addr}>={length}) return -2;")
            return start,addr

        def expression(t, end=False):
            if t.op == "literal" and type(t.value) is bool:
                return str(int(t.value))
            if t.op == "literal":
                return f"({number(t.value)}LL)"
            if t.op == "global":
                if t.value == "loaded":
                    return "width"
                if t.value == "n" and end:
                    return "n"
                check(t.value not in vectors,"vector requires an index")
                check(t.value in slots, "unsupported feedback dependency")
                return slots[t.value]
            if t.op == "at":
                a,i = t.args
                check(a.op=="global","unknown vector")
                index = expression(i)
                if a.value in vectors:
                    start,addr = address(a.value,index)
                    return f"s[{start}+{addr}]"
                check(a.value in ("hits","gaps","costs"),"unknown vector")
                lines.append(f"if ({index} < n-width || {index} >= n || n == 0) return -2;")
                return f"{a.value}[{index}-(n-width)]"
            if t.op in ("and","or"):
                left = expression(t.args[0],end)
                v = temp()
                guard = v if t.op=="and" else "!"+v
                lines.append(f"I {v}={left}; if ({guard}) {{")
                right = expression(t.args[1],end)
                lines.append(f"{v}={right}; }}")
                return v
            if t.op not in ("==","<","<=","+","-","*"):
                raise Unsupported(b.path,"unsupported expression "+t.op)
            x,y = (expression(z,end) for z in t.args)
            if t.op in ("==","<","<="):
                return f"({x} {t.op} {y})"
            op = {"+":"add","-":"sub","*":"mul"}.get(t.op)
            check(op, "unsupported arithmetic")
            v = temp()
            lines.append(f"I {v}; if (__builtin_{op}_overflow({x},{y},&{v})) return -3;")
            return v

        target = number(b.next)
        if b.op in ("let","state","update"):
            writes = b.args if b.op=="update" else [(b.args[0],None,b.args[1])]
            pending,indices = [],{}
            for k,idx,rhs in writes:
                if k in vectors and idx is None:
                    start,length = vectors[k]
                    v = temp()
                    if isinstance(rhs.kind,Vector):
                        check(rhs.op=="global" and rhs.value in vectors,"expected local vector copy")
                        src,extent = vectors[rhs.value]
                        check(extent==length,"vector shape")
                        capacity = 64 if length=="width" else max(1,int(length))
                        lines.append(f"I {v}[{capacity}]; for(I j=0;j<{length};++j) {v}[j]=s[{src}+j];")
                        value = f"{v}[j]"
                    else:
                        check(b.op!="update" and b.args[2] is not None,"expected fill")
                        fill = expression(rhs)
                        value = temp()
                        lines.append(f"I {value}={fill};")
                    pending.append(f"for(I j=0;j<{length};++j) s[{start}+j]={value};")
                    continue
                dest = slots[k]
                if idx is not None:
                    start,addr = address(k,expression(idx))
                    for other in indices.setdefault(k,[]):
                        lines.append(f"if ({addr}=={other}) return -8;")
                    indices[k].append(addr)
                    dest = f"s[{start}+{addr}]"
                expr = expression(rhs)
                v = temp()
                lines.append(f"I {v} = {expr};")
                pending.append(f"{dest} = {v};")
            lines.extend(pending)
            lines.append(f"s[0] = {target};")
        elif b.op == "assert":
            error = -10 if b.path.endswith("/limit") else -9
            lines.append(f"if (!({expression(b.args[0])})) return {error}; s[0]={target};")
        elif b.op in ("while","if"):
            test = b.args[0]
            if b.op == "while":
                if b.path.startswith("/body/"):
                    check(test.op == "<", "expected increasing cursor")
                for inv in b.args[1]:
                    lines.append(f"if (!{expression(inv,True)}) return -4;")
                term = b.args[2]
                if term.op == "-" and term.args[0].op == "global" and term.args[0].value == "n":
                    rhs = expression(term.args[1])
                    val = temp()
                    lines.append(f"I {val}; if (__builtin_sub_overflow(n,{rhs},&{val})) return -3;")
                else:
                    val = expression(term)
                rank = ranks[pc]
                lines.append(f"if ({val}<0 || ({rank}>=0 && {rank}<={val})) return -5;")
            end = (b.path.startswith("/body/") and test.op == "==" and
                   any(t.op == "global" and t.value == "n" for t in test.args))
            guard = expression(test, end or b.op == "while")
            other = number(b.alternate)
            if end:
                # An end-of-stream return is a yield. Resume on the continuation
                # edge of the same test after extending the input by one frame.
                ret = proc.blocks[target]
                check(ret.op == "return", "end guard must yield")
                lines.append(f"if {guard} {{")
                result = expression(ret.args[0][1])
                lines.append(f"s[0]={other}; ++s[1]; return {result}; }} s[0]={other};")
            else:
                if b.op == "while":
                    lines.append(f"{rank}={guard} ? {val} : -1;")
                lines.append(f"s[0]={guard} ? {target} : {other};")
        elif b.op == "return":
            lines.append(f"s[0]=-1; return {expression(b.args[0][1])};")
        else:
            raise Unsupported(b.path,"unsupported native instruction "+b.op)
        lines.append("break; }")
    return "\n".join(lines+["default: return -6; } } return -7; }\n"])


def _close_windows(handle, folder):
    from _ctypes import FreeLibrary
    FreeLibrary(handle)
    folder.cleanup()


def _controller(source):
    windows = sys.platform == "win32"
    if windows:
        # The Windows Lean toolchain includes a GNU-targeting Clang.
        compiler = shutil.which("clang.exe") or shutil.which("gcc.exe")
        if not compiler:
            raise RuntimeError("need a GNU-targeting C compiler on PATH (Lean bin or MinGW)")
        flags = ["-shared", "-Wl,--export-all-symbols"]
    else:
        compiler = "/usr/bin/cc"
        flags = ["-fPIC", "-dynamiclib" if sys.platform == "darwin" else "-shared"]
    folder = TemporaryDirectory()
    try:
        path = Path(folder.name)/("controller.dll" if windows else "controller.so")
        subprocess.run([compiler,"-std=c11","-O2",*flags,"-x","c","-","-o",str(path)],
                       input=source,text=True,timeout=30,check=True)
        library = CDLL(str(path))
    except BaseException:
        folder.cleanup()
        raise
    if windows:
        # A loaded DLL cannot be removed. The function keeps its library alive.
        finalize(library, _close_windows, library._handle, folder)
    else:
        folder.cleanup()
    return library.resume


class Native:
    def __init__(self, algorithm):
        start = perf_counter_ns()
        self.policy = lab.ctl.compile_policy(algorithm)
        self.source = emit(self.policy[0])
        self.digest = kernel.digest(self.source)
        self.resume = _controller(self.source)
        word = c_longlong
        self.resume.argtypes = [POINTER(word),word,word,*([POINTER(word)]*3)]
        self.resume.restype = word
        self.compile_ns = perf_counter_ns()-start

    def session(self, width):
        return Session(self,width)


class Session:
    def __init__(self, native, width):
        check(type(width) is int and 1 <= width <= 64, "feedback width")
        self.native, self.width, self.frames = native, width, -1
        proc = flatten(native.policy[0])
        ranks = [-1 for b in proc.blocks if b.op == "while"]
        initial = [proc.entry,0]+[0]*len(proc.layout)+ranks
        _,size = storage(proc)
        self.state = (c_longlong*size)(*initial)
        self.closed = False

    def send(self, frame):
        check(not self.closed and (frame is None) == (self.frames == -1), "invalid continuation")
        width = self.width
        data = []
        for k in ("hits","gaps","costs"):
            xs = [0]*width if frame is None else frame[k]
            check(len(xs)==width and (k=="costs" or min(xs)>=0), "invalid feedback")
            data.append((c_longlong*width)(*map(number,xs)))
        self.frames += 1
        self.closed = True
        move = self.native.resume(self.state,self.frames*width,width,*data)
        if move==-10:
            raise ValueError("recursive frame budget")
        check(0 <= move <= width+1 and ((move==0) == (self.state[0]==-1)), f"native exit {move}")
        self.closed = move == 0
        return move


def execute(model, native, *, serve=lab.port, budget_ms=10000):
    width = len(model["scenarios"])
    session = native.session(width)
    frame,active = None,None
    history,moves,frames = [],[],[]
    start = perf_counter_ns()
    runtime = 0
    for _ in range(width+2):
        before = perf_counter_ns()
        move = session.send(frame)
        runtime += perf_counter_ns()-before
        moves.append(move)
        remaining = budget_ms-(perf_counter_ns()-start)//1000000
        check(remaining>0,"native deadline")
        if move == 0:
            check(history,"empty return")
            return dict(history=history,frames=frames,moves=moves,steps=session.state[1],
                        runtime_ns=runtime,total_ns=perf_counter_ns()-start)
        active,point,reply = serve(model,active,move,remaining)
        frame = lab.ctl.feedback(model,point)
        frames.append(frame)
        history.append(dict(point=point,cost=frame["costs"][0],active=[s["name"] for s in active],reply=reply))
    raise ValueError("request budget")


def reference(native, run):
    """Offline differential replay, separate from the native execution budget."""
    calls = []
    data = dict(n=0, loaded=run["frames"][0]["n"], hits=[], gaps=[], costs=[])
    for i,move in enumerate(run["moves"]):
        if i:
            frame = run["frames"][i-1]
            data = dict(n=data["n"]+frame["n"],loaded=data["loaded"],
                        **{k:data[k]+frame[k] for k in ("hits","gaps","costs")})
        call = lab.ctl.step(native.policy,data)
        check(call["move"] == move,"native and interpreter disagree")
        calls.append(call)
    return calls
