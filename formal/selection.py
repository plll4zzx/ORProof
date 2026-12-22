"""Join an ordered decision search and a monitored table on the same binary domain."""
from core.revision import require
from formal import enclosure, queue_proof as queue, table_work
from formal.expected import Expectations, literal
from library import pack_trace

LIBRARY = ["ORProof.Queue.Policy."+n for n in ("drain","uniqueExit","extend")] + [
    "ORProof.Selection."+n for n in ("inside","dot","mass","agrees","forward","backward",
                                      "exhaust","cube","recover","compare","observed")] + [
    "ORProof.QueueSource.Stmt.length", "ORProof.QueueSource.decisionCode"]


def source_links(expected, documents, search_source, n, cap, value):
    model, contract, instance = (literal(documents[k]) for k in ("problem","contract","instance"))
    keys = literal('[["capacity","n","v","w"],["x"]]')
    definitions = [
        ("searchText","String",literal(search_source)),
        ("requested","Nat → Nat → Knapsack.Values → Indexed.Vec → Indexed.Vec → Prop × Int × Prop",
         f"readDecisionSpec {model} {contract} {keys}"),
        ("submittedData","List (List Int)",f"readDecisionData {model} {instance}"),
    ]
    lines, names = [], []
    for name, kind, expr in definitions:
        expected.data(name,kind,expr)
        lines.append(f"def {name} : {kind} := {expr}")

    def claim(name, statement, proof):
        expected.theorem(name,statement)
        names.append(name)
        lines.append(f"theorem {name} : {statement} := {proof}")

    claim("searchRaw","QueueSource.read searchText = some rawCode","by rfl")
    claim("searchProgram","QueueSource.interpret searchText = some program",
          "by rw [QueueSource.decisionCode searchRaw]; rfl")
    claim("dataLink",f"""submittedData = [[{cap}], [{n}],
    List.ofFn (fun i : Fin {n} => Observed.values i.val),
    List.ofFn (fun i : Fin {n} => Int.ofNat (Observed.weights i.val))]""","by decide +kernel")
    meaning = """∀ (n W : Nat) (w : Indexed.Vec) (v : Knapsack.Values) (x : Indexed.Vec),
    ((requested W n v w x).1 ↔ Knapsack.feasible w n W x) ∧
    (requested W n v w x).2.1 = Knapsack.value v n x ∧
    ((requested W n v w x).2.2 ↔ Selection.Optimal w v n W x)"""
    claim("decisionMeaning",meaning,"""by
  intro n W w v x
  have sums (k : Nat) (a : Knapsack.Values) : FamilySource.sumI k a = Knapsack.sumI k a := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [FamilySource.sumI, Knapsack.sumI, ih]
  have bin (a : Nat) : 0 ≤ a ∧ a ≤ 1 ↔ a < 2 := by omega
  simp only [requested, Selection.Optimal, Knapsack.feasible, Knapsack.weight, Knapsack.value, sums, bin]
  exact ⟨trivial, rfl, Iff.rfl⟩""")
    claim("sourcePair",f"""∃ code p, QueueSource.interpret searchText = some code ∧
    TableSource.interpret FromText.submitted FromText.names = some p ∧
    Selection.Equivalent code p ∧ ({meaning})""",
          "⟨_, _, searchProgram, FromText.link, allInputs, decisionMeaning⟩")
    req = f"requested {cap} {n} Observed.values Observed.weights"
    claim("sourceResult",f"""∃ z f,
    target.best = some (Selection.encode {n} z, -Knapsack.value Observed.values {n} z) ∧
    Extracted.program {n} {cap} Observed.weights Observed.values {{}} = some f ∧
    ({req} z).2.2 ∧ ({req} f.answer).2.2 ∧
    ({req} z).2.1 = ({value} : Int) ∧ ({req} f.answer).2.1 = ({value} : Int)""",f"""by
  obtain ⟨z,f,exec,_,_,_,best,hz,hf,same,_,price⟩ := compared
  have spec := decisionMeaning {n} {cap} Observed.weights Observed.values
  exact ⟨z,f,best,exec,(spec z).2.2.mpr hz,(spec f.answer).2.2.mpr hf,
    (spec z).2.1.trans (same.trans price),(spec f.answer).2.1.trans price⟩""")
    return lines, names


def generate(search, branch, table, dynamic, source, data, search_source):
    proc = search.revision.program.procedures[0]
    original = queue.instruction_set(proc)
    shape = queue.policy_shape(proc, original)
    require(shape is not None, "E_CAPABILITY", "/search", "complete ordered queue policy", "unrecognized")
    tail, last, reserve = shape
    lines,names,info,layout,_,ledger = queue.encode(search,branch,decision=True)
    require(info["unit"] == 1 and info["exit"] == "solution" and not ledger.pending,
            "E_EVIDENCE", "/search", "closed integral solution", "open")
    n, cap = data["n"], data["capacity"]
    point = dynamic["output"]["point"]["x"]
    prefix, trace_names, quality = pack_trace.render(table.revision.program, data, dynamic["trace"], point, source)
    require(quality == "optimal", "E_SCOPE", "/table", "optimal table program", quality)
    model,meter,bound = enclosure.model_and_meter(ledger,layout,1)
    info["region_work"]["interval_cap"] = bound
    lines += [f"def intervalModel : Enclosure.Model := {model}",
              f"def intervalMeter : Work.Meter := {meter}",
              "def batch := seed :: Queue.introduced steps",
              f"theorem rootRank : rank startState.queue = {ledger.root.rank} := by decide +kernel"]
    lines.append(f"theorem progressCount : transitions steps = {len(ledger.events)} := by decide +kernel")
    names += ["rootRank","progressCount"]
    queue.work_theorems(lines,names,info["region_work"])
    value = -info["normalized_lower"]
    bits = info["incumbent"]["x"]
    reported = f"""target.best = some ({bits}, -({value} : Int)) ∧
    Queue.lower target.queue target.best = some (-({value} : Int)) ∧
    Observed.observedAnswer = {point}"""
    compared = f"""∃ z f, Extracted.program {n} {cap} Observed.weights Observed.values {{}} = some f ∧
      Observed.solution f = Observed.observedAnswer ∧
      Observed.trace.run {{}} [] = some (f, Observed.events.reverse) ∧
      target.queue = [] ∧ target.best = some (Selection.encode {n} z, -Knapsack.value Observed.values {n} z) ∧
      Selection.Optimal Observed.weights Observed.values {n} {cap} z ∧
      Selection.Optimal Observed.weights Observed.values {n} {cap} f.answer ∧
      Knapsack.value Observed.values {n} z = Knapsack.value Observed.values {n} f.answer ∧
      Knapsack.value Observed.values {n} f.answer = f.table ({n}*({cap}+1)+{cap}) ∧
      Knapsack.value Observed.values {n} f.answer = ({value} : Int)"""
    table_source = f"""∃ p, TableSource.interpret FromText.submitted FromText.names = some p ∧
    Selection.Equivalent program p"""
    expected = Expectations()
    work = table_work.summary(data,dynamic)
    work_proof, work_names = table_work.emit(data,work,expected)
    names.extend(work_names)
    expected.data("rawCode","List Op",original)
    expected.data("program","List Op",queue.instruction_set(proc,decision=True))
    expected.data("FromText.submitted","String",literal(source))
    expected.data("Observed.weights","Indexed.Vec",f"fun i => ({list(data['w'])} : List Nat)[i]?.getD 0")
    expected.data("Observed.values","Knapsack.Values",f"fun i => ({list(data['v'])} : List Int)[i]?.getD 0")
    expected.theorem("allBoxes","Selection.Drains program")
    expected.theorem("allInputs","Selection.Equivalent program Extracted.program")
    expected.theorem("tableSource",table_source)
    expected.theorem("checkedRun","Queue.run program limit startState steps = some target")
    expected.theorem("reported",reported)
    expected.theorem("compared",compared)
    lines.append(f"""
open ORProof.Queue.Policy
def rawCode : List Op := {original}
def plan : Plan := ⟨{str(tail).lower()}, {str(last).lower()}, {reserve}⟩
theorem submittedPolicy : rawCode = plan.code := rfl
theorem decisionPolicy : program = plan.compile false := rfl
theorem allBoxes : Selection.Drains program := by
  rw [decisionPolicy]
  exact Selection.exhaust plan
theorem allInputs : Selection.Equivalent program Extracted.program :=
  Selection.compare allBoxes Extracted.optimal
theorem tableSource : {table_source} := ⟨_, FromText.link, allInputs⟩

theorem sharedModel : intervalModel = Selection.model {n} {cap} Observed.weights Observed.values := rfl
theorem sharedBox : seed.box = Selection.box {n} := rfl
theorem exactLabels : batch.all (fun r => decide (intervalModel.annotate r.box = r)) = true :=
  by decide +kernel
theorem reported : {reported} := by decide +kernel
theorem compared : {compared} := by
  have labels := List.all_eq_true.mp exactLabels
  have root : intervalModel.annotate seed.box = seed := of_decide_eq_true (labels seed (by simp [batch]))
  rw [sharedModel, sharedBox] at root
  have exactRows : Exact (Selection.model {n} {cap} Observed.weights Observed.values) steps := by
    rw [← sharedModel]
    exact fun r hr => (of_decide_eq_true (labels r (List.mem_cons_of_mem _ hr))).symm
  obtain ⟨_,f,exec,out,log,_⟩ := Observed.checked
  have ran : Queue.run program (8 * 3^{n} + 5)
      (initial ((Selection.model {n} {cap} Observed.weights Observed.values).annotate (Selection.box {n})) 0)
      steps = some target := by
    rw [root]
    exact checkedRun
  obtain ⟨z,empty,best,legal,upper,same,cell⟩ :=
    Selection.observed allInputs exactRows ran (by decide +kernel) exec
  refine ⟨z,f,exec,out,log,empty,best,legal,upper,same,cell,?_⟩
  have price := congrArg Prod.snd (Option.some.inj (best.symm.trans reported.1))
  change -Knapsack.value Observed.values {n} z = -({value} : Int) at price
  omega
""")
    names += ["submittedPolicy", "decisionPolicy", "allBoxes", "allInputs", "tableSource",
              "sharedModel", "sharedBox", "exactLabels", "reported", "compared"]
    links, extra = source_links(expected,dict(search.documents),search_source,n,cap,value)
    lines.extend(links)
    names.extend(extra)
    checks = "".join(f"run_cmd ORProof.audit `{k}\n" for k in names+LIBRARY)
    code = ("import ORProof.TableWork\nimport ORProof.Selection\nimport ORProof.QueueWork\n"
            "import ORProof.QueueSource\nimport ORProof.FamilySource\n"
            +prefix+"\n"+work_proof+"\n"+"\n".join(lines)+checks)
    expected.library.update(set(trace_names+names+LIBRARY)-set(expected.goals))
    code,audits = expected.attach(code,trace_names+names+LIBRARY)
    info["preservation"] = dict(scope="decision_queue", transitions=len(ledger.events),
                                initial_rank=ledger.root.rank, annotations=ledger.nodes,
                                labels="lean_interval_model", totality="proved")
    info.update(policy=dict(tail=tail,last=last,reserve=reserve), checked_points=0, enumeration_control=False)
    return code,audits,info,work
