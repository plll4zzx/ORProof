"""Development heuristic only. Fix binary hints and propose a grid point for Lean replay."""
from fractions import Fraction
import z3

from benchmarks.miplib.sparse_rows import read, scale


def propose(raw, hint, *, denominator=1, timeout=30000):
    """A failed restricted search says nothing about feasibility of the original MIP."""
    if type(denominator) is not int or not 0 < denominator <= 10**9:
        raise ValueError("invalid grid")
    columns,bounds,rows = read(raw,continuous_lower=True)
    suggestions = {}
    for line in hint.decode("ascii").splitlines():
        if not line.strip():
            continue
        name,token = line.split()
        if name=="=obj=":
            continue
        if name not in columns or name in suggestions:
            raise ValueError("unknown or repeated coordinate")
        suggestions[name] = Fraction(token)
    engine = z3.Solver()
    engine.set(timeout=timeout,rlimit=3000000)
    variables = {0:z3.IntVal(denominator)}
    for name,(index,integer) in columns.items():
        kind,value = bounds.get(name,("LO","0"))
        if integer:
            if (kind,value)!=("UP","1"):
                raise ValueError("binary columns only")
            bit = int(suggestions.get(name,0)>Fraction(1,2))
            variables[index] = z3.IntVal(bit*denominator)
        else:
            if kind not in ("LO","UP"):
                raise ValueError("unsupported bound")
            v = variables[index] = z3.Int(f"v{index}")
            lo = Fraction(value) if kind=="LO" else Fraction(0)
            engine.add(v*lo.denominator >= lo.numerator*denominator)
            if kind=="UP":
                engine.add(v <= denominator)
    for sense,terms in rows.values():
        multiplier,entries = scale(terms)
        total = z3.Sum([a*variables[j] for j,_,_,a in entries])
        if sense=="N":
            objective = total
            unit = multiplier*denominator
        elif sense=="E":
            engine.add(total==0)
        elif sense=="L":
            engine.add(total<=0)
        else:
            engine.add(total>=0)
    if engine.check()!=z3.sat:
        return None
    witness = engine.model()

    def decimal(term,divisor):
        value = Fraction(witness.eval(term,model_completion=True).as_long(),divisor)
        scale10 = 1
        for places in range(33):
            if scale10%value.denominator==0:
                digits = str(abs(value.numerator)*(scale10//value.denominator)).zfill(places+1)
                return ("-" if value<0 else "")+(digits[:-places]+"."+digits[-places:] if places else digits)
            scale10 *= 10
        raise ValueError("not a bounded decimal")

    lines = ["=obj= "+decimal(objective,unit)]
    for name,(j,_) in columns.items():
        value = decimal(variables[j],denominator)
        if value!="0":
            lines.append(name+" "+value)
    return ("\n".join(lines)+"\n").encode("ascii")
