"""Stage dependency-closed Lean checks."""
from formal import kernel
from . import cut_modules


class Partition:
    """Move complete generated declarations, never text from a saved IR."""
    def __init__(self,changes):
        self.common = {d["name"] for d in changes if d["change"]=="unchanged"}
        self.blocks = []

    def begin(self,lines,names):
        self.header = "import ORProof.Expected\n"+"\n".join(lines)+"\n"
        self.options = "\n".join(lines[1:])+"\n"
        self.bridge = names[0]

    def mark(self,d,lines,names,host):
        self.blocks.append((d["name"],lines[-1]+"\n",host.body[-1],
                            names[-1] if d["kind"]=="lemma" else None))

    def audit(self,code,names,revision):
        hits = [n for n,*_ in self.blocks if n in self.common]
        changed = [n for n,*_ in self.blocks if n not in self.common]
        work = dict(hits=[],changed=changed)
        if not hits or kernel.transport.get() is not None:
            return dict(work=work)
        seed,root = self.header,code[len(self.header):]
        declared = [self.bridge]
        checks = []
        for name,chunk,check,lemma in self.blocks:
            if name in self.common:
                if root.count(chunk)!=1 or root.count(check)!=1:
                    raise ValueError("missing math declaration")
                root = root.replace(chunk,"").replace(check,"")
                seed += chunk
                checks.append(check)
                if lemma:
                    declared.append(lemma)
        for name in declared:
            audit = f"run_cmd ORProof.audit `{name}\n"
            if root.count(audit)!=1:
                raise ValueError("missing math audit")
            root = root.replace(audit,"")
            seed += audit
        seed += "".join(checks)
        declared += ["host_"+n for n in declared[1:]]
        remaining = [n for n in names if n not in declared]
        if not code.startswith(self.header) or len(names)!=len(remaining)+len(declared):
            raise ValueError("invalid math partition")
        version = kernel.build(kernel.ROOT)
        return cut_modules.compare("math.v1",revision,version,code,seed,declared,
                                   self.options+root,remaining,names,hits,work)
