"""Typed proof drafts. A missing preference is never an executable score."""
from copy import deepcopy
from dataclasses import replace

from core.math import Diagnostic, Term
from .lower import lower


def compile_draft(problem, source):
    """Use the regular binder, then restore holes before exposing the typed CFG."""
    holes = {}

    def walk(body, prefix):
        if type(body) is not list:
            return
        for i, stmt in enumerate(body):
            if type(stmt) is not list or not stmt:
                continue
            path = f"{prefix}/{i}"
            if stmt[0]=="choose" and len(stmt)==6:
                score = stmt[4]
                if type(score) is list and score[:1]==["hole"]:
                    if len(score)!=2 or type(score[1]) is not str or not score[1].isidentifier():
                        raise Diagnostic("E_HOLE",path+"/4","named score hole",score)
                    holes[path] = score[1]
                    # The binder needs a numeric expression to type-check the rest.
                    # The temporary literal cannot reach execution or a proof goal.
                    stmt[4] = 0
                walk(stmt[5],path+"/5")
            elif stmt[0]=="if" and len(stmt)==4:
                walk(stmt[2],path+"/2")
                walk(stmt[3],path+"/3")
            elif stmt[0]=="while" and len(stmt)==5:
                walk(stmt[4],path+"/4")

    draft = deepcopy(source)
    if type(draft) is dict:
        walk(draft.get("body"),"/body")
    program = lower(problem,draft)
    if not holes:
        return program
    main, *others = program.procedures
    blocks = []
    for block in main.blocks:
        if block.path in holes:
            score = Term("score_hole","Rat",value=holes.pop(block.path),path=block.path+"/4")
            block = replace(block,args=(*block.args[:3],score,block.args[4]))
        blocks.append(block)
    if holes:
        raise Diagnostic("E_HOLE","/body","resolved score sites",sorted(holes))
    return replace(program,procedures=(replace(main,blocks=tuple(blocks)),*others))
