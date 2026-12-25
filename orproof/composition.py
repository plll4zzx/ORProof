"""Compose typed procedure and loop contracts with the existing Lean family semantics."""
from types import SimpleNamespace
from pathlib import Path

from formal import family_cost as fc, kernel, stack_paths
from formal.expected import literal
from core.math import Diagnostic, identity
from core.wire import REPORT
from frontends.family_cost import observe
from .language import render
from .cost import compilation
from . import cut_modules, diagnosis, construction


class Generator(fc.Generator):
    def post(self, cut, env, name):
        if cut.pc >= 0 or cut.proc.result is None:
            return super().post(cut,env,name)
        result = fc.var(name+".out")
        scope = dict(env,result=result)
        items = [fc.natural(result)] if cut.proc.result=="Nat" else []
        for claim in cut.proc.ensures:
            try:
                items.append(fc.term(claim,scope))
            except Diagnostic as error:
                if error.code!="E_ENCODING" or error.expected!="constant multiplier":
                    raise
                # Omit nonlinear hypotheses from potential search only. Lean still
                # checks the entire postcondition against every returning branch.
                items.append(fc.Value(render(claim,{k:v.text for k,v in scope.items()}),self.z.BoolVal(True)))
        return fc.conjunction(items)

    def walk(self,pc,env,path,calls,ticks,depth=0):
        block = self.site.proc.blocks[pc]
        if block.op in ("call","while"):
            key = (block.args[1],-1) if block.op=="call" else (self.site.proc.name,pc)
            edge = self.site.index,self.cuts[key].index
            self.edges.setdefault(edge,set()).add(block.path)
        node = (block,[])
        if self.stack:
            self.stack[-1][1].append(node)
        else:
            self.traces[self.site.index] = node
        self.stack.append(node)
        try:
            return super().walk(pc,env,path,calls,ticks,depth)
        except Diagnostic as error:
            if block.op!="return" or error.code!="E_ENCODING" or error.expected!="constant multiplier":
                raise
            # A return value does not enter the potential search. Keep the
            # complete expression in Lean and the independent segment check.
            value = block.args[0] if self.site.proc.result is not None else block.args[0][1]
            text = render(value,{k:v.text for k,v in env.items()})
            if len(text)>8192:
                raise Diagnostic("E_BUDGET",block.path,"bounded return term",len(text))
            self.charge(path,calls,ticks+1)
            return f"(Code.tick (Code.done {self.store({},fc.Value(text,None))}))"
        finally:
            self.stack.pop()


# Reuse the generator's partition interface. All additional declarations are
# attached before Expectations seals the complete module and its audit list.
class Composition:
    def __init__(self,program,task,solves,revision,spec,math=None):
        self.math = math or {}
        self.annotations = None
        self.facts,self.proof_refs = {},{}
        self.spec = spec
        self.gen = Generator(program,task)
        self.gen.edges = {}
        self.gen.traces,self.gen.stack = {},[]
        self.sites = list(self.gen.cuts.values())
        self.procs = list(program.procedures)
        self.solves = solves
        self.revision = revision
        self.goals = {}
        self.enc = stack_paths.Encode.from_program(program,SimpleNamespace(
            parameters=[(name,0) for name in self.gen.inputs]))

    def path(self,c):
        if c.pc>=0:
            return c.proc.blocks[c.pc].path
        index = self.procs.index(c.proc)
        if self.solves and index==len(self.procs)-1:
            return next(iter(self.solves))
        return f"/procedures/{index-1}" if index else ""

    def theorem(self,name,statement,proof,path="",context=(),route=()):
        if name.startswith(("cut","requires")):
            i = int(name.removeprefix("cut").removeprefix("requires").split("_")[0])
            facts = "".join(self.facts.get(i,[]))
            if facts:
                # Match the entire goal up to definitional equality before arithmetic.
                proof = proof.replace("| omega","| assumption | omega",1)
            proof = proof.replace("  intro p s h\n","  intro p s h\n"+facts)
        self.chunks.append(f"theorem {name} : {statement} := {proof}\n")
        self.checks.theorem(name,statement)
        self.names.append(name)
        self.goals[name] = dict(kind=name,path=path,proposition=statement,context=list(context),
            route=list(route),key=identity("composition.goal",[self.revision,name,statement]))

    def data(self,name,kind,expr):
        self.chunks.append(f"def {name} : {kind} := {expr}\n")
        self.checks.data(name,kind,expr)

    def mark(self,label,chunks,names,checks):
        self.chunks,self.names,self.checks = chunks,names,checks
        if label=="trials":
            self.theorem("instanceTranslation","cfg0.procs = decoded.procs","rfl")
            return
        lib = kernel.ROOT.parent/"library/p7"
        source = (lib/"ScalarSource.lean").read_text(encoding="utf8")
        chunks[0] = ((lib/"ScalarExecution.lean").read_text(encoding="utf8")+
                     source.removeprefix("import ORProof.StackDecode\n")+
                     "\nopen ORProof.FamilyCost ORProof.ScalarExecution\n"+
                     "set_option maxHeartbeats 20000000\nset_option maxRecDepth 16000\n"+
                     "set_option linter.unusedVariables false\n")
        if self.solves:
            bridge = (lib/"ExecutionBridge.lean").read_text(encoding="utf8")
            imports,body = bridge.split("namespace ORProof.ExecutionBridge",1)
            chunks[0] = imports + chunks[0] + "namespace ORProof.ExecutionBridge" + body
            names.append("ORProof.ExecutionBridge.endpoint")
            checks.require("ExecutionBridge","endpoint")
        names.append("ORProof.ScalarExecution.stable")
        checks.require("ScalarExecution","stable")
        index = next(i for i,v in enumerate(chunks) if v.startswith("theorem localCuts "))
        tail = chunks[index+1:]
        del chunks[index:]
        if self.annotations:
            construction.attach(self,self.annotations)
        self.contracts()
        cut_modules.capture(self)
        chunks.extend(tail)
        if self.solves:
            helper = self.gen.cuts[self.procs[-1].name,-1]
            site = f"({helper.label} s)"
            self.theorem("solverOptimal",f"""∀ p s, before p {site} →
    ∀ r n, Runs (body p) (body p {site}) r n →
      s.v0 ≤ r.out ∧ r.out ≤ s.v1 ∧
      ∀ y : Int, s.v0 ≤ y → y ≤ s.v1 → s.v2*r.out ≤ s.v2*y""",
                f"""by
  intro p s pre r n run
  have h := ((sound (localCuts p) {site} pre).2 r n run).1
  exact ⟨h.1.1,h.1.2,ORProof.ExecutionBridge.endpoint _ _ _ _ h.2⟩""",
                self.path(helper),route=sorted(self.solves))
        self.refinement()

    def contracts(self):
        for (i,j),paths in self.gen.edges.items():
            c,d = self.sites[i],self.sites[j]
            test = "(fun site => match site with | Site.c"+str(j)+" _ => true | _ => false)"
            statement = (f"∀ p s, before p ({c.label} s) → demands (specification p) "
                         f"{test} (body p ({c.label} s))")
            self.theorem(f"requires{i}_{j}",statement,"""by
  intro p s h
  simp [demands, specification, before, body, after] at *
  <;> repeat' first | (intro) | (apply And.intro) | (exact True.intro) | omega""",
                sorted(paths)[0],[self.gen.pre(d,self.gen.state(d)).text],sorted(paths))
        for c in self.sites:
            site = f"({c.label} s)"
            statement = (f"∀ p s, before p {site} → 0 ≤ budget p {site} ∧ "
                         f"wp (specification p) (budget p {site}) (after p {site}) "
                         f"(body p {site}) (budget p {site})")
            self.theorem(f"cut{c.index}",statement,"""by
  intro p s h
  simp only [specification, before, after, budget, body, wp, decide_eq_true_eq] at *
  repeat' first
    | (intro)
    | (apply And.intro)
    | (exact True.intro)
    | omega
    | (simp_all only [not_true_eq_false] <;> done)
    | (apply Int.mul_le_mul_of_nonneg_left <;> omega)
    | (apply Int.mul_le_mul_of_nonpos_left <;> omega)""",
                self.path(c),[self.gen.pre(c,self.gen.state(c)).text])
        # localCuts is already registered by the frozen generator.
        self.chunks.append("theorem localCuts : ∀ p, Obligations (body p) (specification p) := by\n"
            "  intro p site\n  cases site with\n"+"".join(
                f"  | c{c.index} s => exact cut{c.index} p s\n" for c in self.sites))

    def refinement(self):
        keys = literal(REPORT.encode(self.enc.keys(),"/keys").decode())
        zeros = literal(REPORT.encode(self.enc.inputs,"/inputs").decode())
        self.data("decoded","ORProof.StackMachine.Program",f"readStackMachine {keys} {zeros}")
        self.data("emitted","ORProof.StackMachine.Program",self.enc.model())
        raw = literal(REPORT.encode(self.spec,"/program").decode())
        inputs = literal(REPORT.encode(list(self.gen.inputs),"/parameters").decode())
        output = literal(self.gen.problem.decisions[0].name)
        self.data("structured","List ORProof.StackMachine.Proc",f"readScalarSource {raw} {inputs} {output}")
        self.theorem("sourceTranslation","structured = decoded.procs","rfl")
        self.theorem("translation","decoded = emitted","rfl")
        branches,execution = [],[]
        for c in self.sites:
            proc = self.procs.index(c.proc)
            head = "none" if c.pc<0 else f"(some {c.pc})"
            branches.append(f"  | {proc}, {head} => {c.label}")
            execution.append(f"  | {c.label} s => segmentOf layout structured inputs {proc} {head} s")
        fields = " ".join(f"(xs.getD {i} 0)" for i in range(self.gen.width))
        slots = ", ".join(f"s.v{i}" for i in range(self.gen.width))
        self.data("layout","Layout Site Store","⟨(fun i pc => match i,pc with\n"+
            "\n".join(branches)+f"\n  | _,_ => Site.c0), (fun xs v => Store.mk {fields} v), "+
            f"(fun s => [{slots}]), Store.out⟩")
        params = ", ".join(f"p.i{i}" for i in range(len(self.gen.inputs)))
        self.data("executeBlocks","Inputs → Site → Code Site Store",
            f"fun p site => let inputs := [{params}]\n  match site with\n"+"\n".join(execution))
        self.theorem("segments","∀ p, executeBlocks p = body p",
                     "by intro p; funext site; cases site <;> rfl")
        self.theorem("executionFamily","""∀ p, validInput p →
    ∃ depth xs, (∀ n ≥ depth, compute (executeBlocks p) n (executeBlocks p initial) = some xs) ∧
      (∀ y k, (y,k) ∈ xs ↔ Runs (body p) (body p initial) y k) ∧
      (∀ y k, (y,k) ∈ xs → optimal p y.out ∧ (k : Int) ≤ budget p initial)""","""by
  intro p hp
  rw [segments]
  obtain ⟨safe,_,bound⟩ := familyBound p hp
  obtain ⟨d,xs,ok⟩ := stable safe
  have eq := compute_exact (ok d (by omega))
  exact ⟨d,xs,ok,eq,fun y k h => bound y k ((eq y k).mp h)⟩""")


def prove(program,task,solves,revision,instance,standard,spec,previous=None,math=None,shared_policy="isolate",annotations=None):
    composition = Composition(program,task,solves,revision,spec,math)
    composition.annotations = annotations
    trials,records = [],[]
    observation_error = None
    if instance is not None:
        try:
            record,enc,bundle = observe(program,task,instance)
            raw = Path(standard[3][0]).read_bytes().decode("utf8")
            contract = Path(standard[1]).read_bytes().decode("utf8")
            trials.append((instance,enc,raw,contract,bundle))
            records.append(record)
        except Diagnostic as error:
            # Preserve the universal diagnosis even for a failing supplied example.
            observation_error = error
    try:
        code,names,bounds = composition.gen.generate(trials=trials,parts=composition)
    except Diagnostic as error:
        if error.path=="/potential":
            error.sites = [composition.path(c) if c.pc>=0 else composition.path(c)+"/decreases"
                           for c in composition.sites if c.rank is not None]
        raise
    version = kernel.build(kernel.ROOT)
    kernel.lake(kernel.ROOT,"build","ORProof.FamilyCost","ORProof.StackPaths","ORProof.Expected",
                "ORProof.Semantics").check_returncode()
    reuse = cut_modules.incremental(composition,previous,task,code,names,version,shared_policy) if previous and not annotations else {}
    status,axioms,log = compilation("composition","cold",code,kernel.audited_module,kernel.ROOT,code,names)
    cut_modules.crosscheck(reuse,status,axioms,code)
    accepted = status=="accepted"
    if accepted and observation_error:
        raise observation_error
    verdict = "proved" if accepted else "open"
    composition.statements = {}
    for chunk in composition.checks.body:
        if chunk.startswith("theorem host_"):
            name = chunk.split()[1][5:]
            composition.statements[name] = chunk.split(" : ",1)[1].split(" := "+name+"\n",1)[0]
    goals = diagnosis.explain(composition,code,log,axioms,accepted)
    direct = next((g for g in goals if g["status"]=="direct_failure"),None)
    return dict(backend="composition",status=status,program_theorem=verdict,step_bounds=bounds,
                bindings=diagnosis.bindings(composition),target_source=code,goals=goals,axioms=axioms,**reuse,
                failure=direct,log="" if accepted else log,
                observations=records,boundary=dict(quantifier="all_valid_inputs",
                source_elaboration="trusted_python",structured_source=verdict,typed_blocks=verdict,segment_translation=verdict,
                reference_execution=verdict,runtime_refinement="open",
                trace_replay=verdict if trials else "not_requested"))
