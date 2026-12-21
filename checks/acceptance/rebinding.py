"""Audit environment-dependent proof identifiers without executing the candidate."""
import ast
from hashlib import sha256
import json

from . import migration, oracle, replay
from .oracle import identity, require

TASK_RUNS = "c651fca33853733b010ea4dcfa83feec9dfb7c90e4259e439257be8f76271f4c"
TASK_ARCHIVE = "78554e363577bbd9ca306ed1c047e5eb5972b890087e8e901da5064c9893704a"
CLIENT_RUNS = "38f663c34a82be457ec8e82b5fccc594034fcf6a042e1decc1fa5577f14e9030"
CLIENT_ARCHIVE = "adf80b726ad06200802f0a41410442286c974fabd8c96ff9cb73e6c244b553f4"
TASK_RESULT = "86c195c2779bbbd0e7f9a9fb6c1f995e99ade0e919e46fdcfa5e3c525e1112f0"
FRONTEND = "../frontends/task.py"


def same(a, b, where):
    def canonical(row):
        return json.dumps(row,sort_keys=True,allow_nan=False)
    require(canonical(a)==canonical(b),where)


def rest(a,b,fields,where):
    require(set(a)==set(b) and set(fields)<=set(b),where+"/fields")
    same({k:v for k,v in a.items() if k not in fields},
         {k:v for k,v in b.items() if k not in fields},where)


def file_hash(path):
    return sha256(path.read_text(encoding="utf8").encode()).hexdigest()


def literals(root):
    tree = ast.parse((root/"formal/local_proofs.py").read_text(encoding="utf8"))
    values = {n.targets[0].id:ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign)
              and isinstance(n.targets[0],ast.Name) and n.targets[0].id in ("HEADER","TACTIC")}
    return values["HEADER"],values["TACTIC"]


def check_exit(root, before, after, index, header, tactic):
    rest(before,after,{"id","local"},"instance exit")
    require(after["id"]==identity("orproof.instance-exit.v1",{k:v for k,v in after.items() if k!="id"}),
            "instance exit identity")
    old,new = before["local"],after["local"]
    rest(old,new,{"environment","scope","goals"},"local status")
    env = new["environment"]
    rest(old["environment"],env,{"sources"},"runtime")
    sources = old["environment"]["sources"]
    rest(sources,env["sources"],{FRONTEND},"dependencies")
    for path in sources:  # The inventory comes only from the pinned reference archive.
        require(env["sources"][path]==file_hash(root/"formal"/path),"environment file "+path)
    scope = identity("local-context.v1",[index["dependencies"]["scope"],env,header,tactic])
    require(scope==new["scope"]!=old["scope"],"local context")
    require(len(old["goals"])==len(new["goals"])>0,"local coverage")
    keys,statements = {},{}
    for a,b in zip(old["goals"],new["goals"]):
        rest(a,b,{"key","theorem"},"local proposition")
        require(not b["strides"] and b["status"]=="proved","unsupported local proof form")
        key = identity("local-implication.v2",[scope,b["site"],b["uses"],b["proposition"],tactic])
        name = "localGoal"+key
        require(key==b["key"] and name==b["theorem"] and a["key"] not in keys,"local key")
        keys[a["key"]] = key
        statements[name] = f"theorem {name} {b['proposition']} := {tactic}\n"
    return keys,statements


def check_work(old,new,exits,header):
    require(len(old)==len(new)==len(exits),"work count")
    for a,b,(keys,statements) in zip(old,new,exits):
        rest(a,b,{"modules"},"local work")
        require(len(a["modules"])==len(b["modules"])==1,"module count")
        x,y = a["modules"][0],b["modules"][0]
        rest(x,y,{"declarations","module"},"module status")
        renaming = {"localGoal"+k:"localGoal"+v for k,v in keys.items()}
        names = [renaming[k] for k in x["declarations"]]
        require(names==y["declarations"],"local declaration order")
        code = header+"".join(statements[n] for n in names)
        code += "".join(f"run_cmd ORProof.audit `{name}\n" for name in names)
        require(sha256(code.encode()).hexdigest()==y["module"],"local module identity")


def compare(root, old, fresh):
    """Check every field, including old/new links and warm and cold module hashes."""
    require(set(old)==set(fresh)==replay.FILES,"task file set")
    same(old["transfer"],fresh["transfer"],"transfer")
    header,tactic = literals(root)
    counts = {}
    for name in replay.TASKS:
        a,b = old[name],fresh[name]
        index = fresh[name+"-index"]
        same(old[name+"-index"],index,name+"/index")
        if "local" not in a["proof"]:
            for suffix in ("","-run","-replay"):
                same(old[name+suffix],fresh[name+suffix],name+suffix)
            continue
        rest(a,b,{"proof","history"},name+"/report")
        require(len(a["history"])==len(b["history"])<=1,"revision count")
        final = check_exit(root,a["proof"],b["proof"],b["compiled"],header,tactic)
        exits = [final]
        if a["history"]:
            x,y = a["history"][0],b["history"][0]
            rest(x,y,{"prior_exit","local"},"revision history")
            prior = check_exit(root,x["prior_exit"],y["prior_exit"],index,header,tactic)
            exits.insert(0,prior)
            rest(x["local"],y["local"],{"changed"},"local reuse")
            same([dict(row,old=prior[0][row["old"]],new=final[0][row["new"]])
                  for row in x["local"]["changed"]],y["local"]["changed"],"revision links")
        for suffix in ("-run","-replay"):
            x,y = old[name+suffix],fresh[name+suffix]
            rest(x,y,{"digest","proof","local_work"},name+suffix)
            same(y["proof"],b["proof"],"reported proof")
            require(y["digest"]==identity(b["schema"],b),"report identity")
            check_work(x["local_work"],y["local_work"],exits,header)
        counts[name] = sum(len(keys) for keys,_ in exits)
    return counts


def verify_fresh(root, commit, original, fresh, digest):
    tasks = oracle.verify_tasks(root,fresh)
    baseline = oracle.verify_tasks(root,original)
    if commit in (migration.TASK_FIX,migration.CLIENT_FIX):
        compare(root,original,fresh)
        require(digest==task_pin(commit),"unknown task repair transcript")
        for name in replay.TASKS:
            rest(baseline[name],tasks[name],{"digest"},"task conclusion "+name)
    else:
        same(original,fresh,"unchanged proof environment")
    return tasks


def task_pin(commit):
    if commit==migration.TASK_FIX:
        return TASK_RUNS
    require(commit==migration.CLIENT_FIX,"unregistered task candidate")
    return CLIENT_RUNS


def archive_pin(commit):
    if commit==migration.TASK_FIX:
        return TASK_ARCHIVE
    require(commit==migration.CLIENT_FIX,"task repair archive on different candidate")
    return CLIENT_ARCHIVE
