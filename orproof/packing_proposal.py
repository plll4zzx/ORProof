"""Optional SciPy proposal for orproof.packing. No mathematical verdict here."""
import argparse
from collections import defaultdict
import json
from pathlib import Path

from .packing import digest, read


def supports(rows, rhs, terms):
    """Select a bounded number of overlapping triples per anchor row."""
    sets = {}
    owners = defaultdict(set)
    for i,(row,kind) in enumerate(rows.items()):
        entries = terms[row]
        if (kind not in ("L","E") or rhs.get(row)!=1 or len(entries)<2
                or any(v!=1 for v in entries.values())):
            continue
        sets[i] = set(entries)
        for j in entries:
            owners[j].add(i)

    def neighbors(i):
        return set().union(*(owners[j] for j in sets[i])) - {i}

    names = list(rows)
    cuts = {}
    for i,a in sets.items():
        adjacent = neighbors(i)
        # For large models prefer overlapping exact covers, then a packing row.
        # Inequality anchors also allow triples without any exact covers.
        exact = rows[names[i]]=="E"
        peers = [j for j in adjacent if j>i and (rows[names[j]]=="E")==exact]
        peers.sort(key=lambda j:(-len(a & sets[j]),j))
        for j in peers[:1]:
            b = sets[j]
            shared = a & b
            if len(shared)<max(len(a),len(b))//2:
                continue
            pool = []
            for h in sorted(adjacent & neighbors(j)):
                if rows[names[h]]!="L" or (not exact and h<=j):
                    continue
                c = sets[h]
                if not shared-c or not (a & c)-b or not (b & c)-a:
                    continue
                support = tuple(sorted(shared | (a & c) | (b & c)))
                pool.append((support,h))
            for support,h in sorted(pool,key=lambda pair:-len(pair[0]))[:2]:
                cuts[support] = (names[i],names[j],names[h])
    return cuts


def parse(model):
    """Proposal subset: integral MPS with one RHS and explicit upper bounds."""
    rows, terms, rhs, upper, lower = {}, defaultdict(dict), {}, {}, {}
    columns = {}
    stage = None
    for line in model.decode("ascii").splitlines():
        if not line.strip() or line.startswith("*"):
            continue
        parts = line.split()
        if not line.startswith(" "):
            stage = parts[0]
            if stage not in ("NAME","ROWS","COLUMNS","RHS","BOUNDS","ENDATA"):
                raise ValueError("unsupported MPS section")
        elif stage=="ROWS":
            kind,row = parts
            rows[row] = kind
        elif stage in ("COLUMNS","RHS"):
            name,*pairs = parts
            if stage=="COLUMNS" and pairs[0]=="'MARKER'":
                continue
            if len(pairs) not in (2,4):
                raise ValueError("expected one or two coefficients")
            for row,value in zip(pairs[::2],pairs[1::2]):
                if stage=="RHS":
                    rhs[row] = int(value)
                else:
                    terms[row][columns.setdefault(name,len(columns))] = int(value)
        elif stage=="BOUNDS":
            if len(parts)==3 and parts[0]=="BV":
                _,_,name = parts
                if name in lower or name in upper:
                    raise ValueError("repeated binary bound")
                lower[name],upper[name] = 0,1
                continue
            if len(parts)!=4 or parts[0] not in ("UP","LO","FX"):
                raise ValueError("unsupported bound")
            kind,_,name,value = parts
            if (kind!="LO" and name in upper) or (kind!="UP" and name in lower):
                raise ValueError("repeated variable bound")
            if kind!="LO":
                upper[name] = int(value)
            if kind!="UP":
                lower[name] = int(value)
    bounds = [(lower.get(j,0),upper[j]) for j in columns]
    return rows,terms,rhs,bounds


def propose(model, use_cuts=True, scale=10**9):
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix

    rows,terms,rhs,bounds = parse(model)
    cuts = supports(rows,rhs,terms) if use_cuts else {}
    names = list(rows)
    obj, = [r for r in names if rows[r]=="N"]
    eq = [r for r in names if rows[r]=="E"]
    le = [r for r in names if rows[r] in ("L","G")]
    sign = [1 if rows[r]=="L" else -1 for r in le]

    def matrix(items):
        indices,values,offsets = [],[],[0]
        for entries,m in items:
            for j,v in entries.items():
                indices.append(j)
                values.append(float(m*v))
            offsets.append(len(indices))
        return csr_matrix((values,indices,offsets),shape=(len(offsets)-1,len(bounds)))

    inequalities = [(terms[r],s) for r,s in zip(le,sign)]
    inequalities.extend((dict.fromkeys(q,1),1) for q in cuts)
    result = linprog(matrix([(terms[obj],1)]).toarray()[0],
                     matrix(inequalities),[s*rhs.get(r,0) for r,s in zip(le,sign)]+[1]*len(cuts),
                     matrix((terms[r],1) for r in eq),[rhs.get(r,0) for r in eq],
                     bounds=bounds,method="highs")
    if not result.success:
        raise ValueError(result.message)
    # Only multipliers cross the trust boundary. Fixed-width products and
    # floating point objective values must never be used as certified bounds.
    def weight(v):
        return round(float(v)*scale)

    y = {r:weight(v) for r,v in zip(eq,result.eqlin.marginals)}
    dual = result.ineqlin.marginals
    y.update({r:s*weight(v) for r,s,v in zip(le,sign,dual)})
    return dict(model_sha256=digest(model),scale=scale,
                weights={r:y[r] for r in names if y.get(r)},
                triangles=[[list(source),weight(v)] for source,v in zip(cuts.values(),dual[len(le):])
                           if weight(v)<0])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("model",type=Path)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--no-cuts",action="store_true")
    a = p.parse_args()
    doc = propose(read(a.model),not a.no_cuts)
    with a.out.open("x",encoding="utf8") as f:
        json.dump(doc,f,indent=2)
        f.write("\n")


if __name__=="__main__":
    main()
