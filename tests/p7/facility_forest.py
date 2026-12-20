"""Bound-driven facility search with separate logical trees and physical flow certificates."""
from hashlib import sha256
from pathlib import Path

from core.math import canonical, identity
from library.flow import solve
from tests.p7.bounds import Fact, combine
from tests.p7.branch_cover import encode
from tests.p7.evidence import compare, require
from tests.p7.facility import network, parse, recover
from tests.p7.facility_merge import TWICE
from tests.p7.facility_pair import stamp


def unit_prices(net, m, n):
    """Exact proposal for unit demands with nonbinding site capacities.

    Each customer picks one cheapest available route, including its relaxed
    opening charge. A closed site's potential dominates all customer prices.
    The existing flow checker still checks every arc and every balance.
    """
    sites = net.arcs[:m]
    available = [i for i,a in enumerate(sites) if a.upper >= n]
    if not available:
        return solve(net)
    flow,prices = [0]*len(net.arcs),[]
    for j in range(n):
        start = m + j*m
        price,i = min((sites[i].cost+net.arcs[start+i].cost,i) for i in available)
        prices.append(price)
        flow[start+i] = 1
        flow[i] += 1
    ceiling = max(prices)
    p = [0]+[a.cost if a.upper else ceiling for a in sites]+prices
    return dict(network=net.id,kind="potential",flow=flow,potential=p)


def schedule(plan, cap):
    """Host-validated action language. Never evaluate a callback from an archive."""
    require(type(cap) is int and 1 <= cap <= 2049, "/cap", "positive flow-node limit")
    require(type(plan) is dict, "/plan", "expected a plan")
    kind = plan.get("kind")
    if kind == "single":
        require(set(plan) == {"kind","rule"} and plan["rule"] in ("index","max_loss"),
                "/plan", "unknown single-tree rule")
        return [(plan["rule"],(cap-1)//2)]
    if kind == "continue":
        require(set(plan) == {"kind","patience"} and type(plan["patience"]) is int
                and 1 <= plan["patience"] <= (cap-1)//2, "/plan", "invalid stagnation limit")
        return [("continue",(cap-1)//2)]
    require(kind in ("restart","shared") and set(plan) == {"kind","first"},
            "/plan", "unknown budget plan")
    n = (cap-(2 if kind=="restart" else 1))//2
    k = plan["first"]
    require(type(k) is int and 0 <= k <= n,"/plan/first","allocation exceeds budget")
    return [("max_loss",k),("index",n-k)]


class _Pool:
    """One physical root can be read twice only within the same run and instance."""
    def __init__(self, instance, cap, archive):
        self.instance = instance
        self.cap = cap
        self.archive = archive
        self.entries = []
        data = dict(instance.parameters)
        self.m,self.n = data["m"],data["n"]
        self.unit = all(x==1 for x in data["demand"]) and min(data["capacity"]) >= self.n

    def get(self, path, shared):
        net,scale,offset = network(self.instance,path)
        if shared:
            require(not path and self.entries,"/root","root-only reuse")
            ref = 0
            proof = self.entries[0]
        else:
            ref = len(self.entries)
            require(ref < self.cap,"/work","node limit exhausted")
            if self.archive is None:
                proof = unit_prices(net,self.m,self.n) if self.unit else solve(net)
            else:
                require(ref < len(self.archive),"/pool","missing physical evidence")
                proof = self.archive[ref]
            self.entries.append(proof)
        # Recheck the certificate even on a cache hit, against this exact network.
        checked = recover(self.instance,path,net,scale,offset,proof)
        entry = dict(path=[list(step) for step in path], ref=ref, scale=scale, offset=canonical(offset),
                     evidence=identity("flow-certificate",proof), lower=canonical(checked["lower"]),
                     upper=canonical(checked["upper"]), split=None, decision=identity("facility-point",checked["point"]))
        return entry, checked


def _by_index(instance, node, proof):
    fixed = dict(instance.parameters)
    decided = dict(node["path"])
    return next(i for i,t in enumerate(proof["flow"][:fixed["m"]])
                if i not in decided and fixed["fixed"][i]>0 and 0<t<fixed["capacity"][i])


def _tree(pool, name, splits, plan, reuse):
    nodes, live, moves = [], {}, []
    start = len(pool.entries)

    def add(path):
        entry, checked = pool.get(path,reuse and not path)
        if checked["lower"] is not None:
            live[len(nodes)] = checked
        nodes.append(entry)
        return checked

    best = add(())
    stale = 0
    for _ in range(splits):
        if not live:
            break
        i = min(live,key=lambda k:(live[k]["lower"],k))
        row, leaf = nodes[i], live[i]
        if leaf["lower"] >= best["upper"]:
            break
        choice = name
        if name == "continue":
            # After a run of no incumbent improvements try one index split,
            # then return to largest opening loss, retaining the same frontier.
            choice = "index" if stale >= plan["patience"] else "max_loss"
        j = leaf["split"] if choice == "max_loss" else _by_index(pool.instance,row,pool.entries[row["ref"]])
        require(j is not None,"/split","no positive opening loss")
        row["split"] = j
        path = tuple(map(tuple,row["path"]))
        old = best["upper"]
        children = [add(path+((j,b),)) for b in (0,1)]
        del live[i]
        for child in children:
            if child["upper"] is not None and child["upper"] < best["upper"]:
                best = child
        moves.append(dict(node=i,choice=choice,stale=stale,before=canonical(old),
                          after=canonical(best["upper"])))
        stale = 0 if choice=="index" or best["upper"] < old else stale+1
    lo = min((v["lower"] for v in live.values()), default=None)
    hi = best["upper"]
    require(lo is None and hi is None or lo is not None and hi is not None and 0 <= lo <= hi,
            "/bounds","inconsistent region bounds")
    tree = dict(nodes=nodes,moves=moves,leaves=sorted(live),work=len(pool.entries)-start,
                checks=len(nodes),lower=canonical(lo),upper=canonical(hi),decision=best["point"])
    encode(tree)  # Independently reconstruct every pair of children, including cut leaves.
    return tree, Fact(pool.instance.id,tree["work"],len(nodes),lo,best["point"],lo is None)


def run(raw, plan, cap, *, saved=None):
    jobs = schedule(plan,cap)
    instance = parse(raw)
    scope = dict(instance=instance.id, problem=instance.problem.id, input_sha256=sha256(raw).hexdigest(),
                 plan=dict(plan), cap=cap, implementation=stamp(Path(__file__)))
    archive = None
    if saved is not None:
        require(type(saved) is dict and type(saved.get("pool")) is list,"/forest","missing certificate pool")
        compare(saved.get("scope"),scope,"/scope")
        archive = saved["pool"]
    pool = _Pool(instance,cap,archive)
    backend = "unit_prices" if pool.unit else "transshipment"
    trees, checks = {},{}
    for i,(name,n) in enumerate(jobs):
        tree,fact = _tree(pool,name,n,plan,i==1 and plan["kind"]=="shared")
        trees[name] = tree
        checks[name] = lambda _, verified=fact: verified
    if len(trees)==2 and plan["kind"]=="shared":
        a,b = (t["nodes"][0] for t in trees.values())
        compare({k:v for k,v in a.items() if k!="split"},
                {k:v for k,v in b.items() if k!="split"},"/root")
    merged = combine(instance,TWICE,dict(metric="flow_nodes",limit=cap),checks,trees)
    require(merged["usage"]["work"]==len(pool.entries),"/usage","physical count mismatch")
    result = dict(schema="orproof.facility-forest.v1",scope=scope,backend=backend,
                  pool=pool.entries,trees=trees,merge=merged)
    if saved is not None:
        compare(saved,result,"/report")
    return result


def combined_tree(checked):
    """Export the strongest complete tree and best original decision for Lean replay."""
    merged = checked["merge"]
    source = merged["providers"]["lower"]
    if source is None:
        source = merged["infeasibility_sources"][0]
    tree = checked["trees"][source]
    nodes = [dict(n,certificate=checked["pool"][n["ref"]]) for n in tree["nodes"]]
    return dict(scope=checked["scope"],nodes=nodes,leaves=tree["leaves"],lower=merged["lower"],
                upper=merged["upper"],decision=merged["decision"],providers=merged["providers"],
                trials=identity("facility-forest",checked))
