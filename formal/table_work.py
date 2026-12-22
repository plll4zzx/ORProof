"""Prove charge identities directly over the submitted, instrumented block definitions."""
from core.math import identity
from core.revision import require

LIBRARY = ["ORProof.Monitor."+n for n in ("Program.complete","walk_complete","balance",
                                          "seqRun","branchRun","atomRun","cost_one")] + [
    "ORProof.TableWork."+n for n in ("selected","upper","ones","account","unitValue","sharp")] + [
    "Observed."+n for n in ("cellWork","rowWork","recoveryWork","priced","measured")]


def summary(data, execution):
    n, cap = data["n"], data["capacity"]
    cells = n*(cap+1)
    fits = sum(max(0,cap+1-w) for w in data["w"])
    picks = sum(execution["output"]["point"]["x"])
    phases = dict(preprocess=4, compute=2+4*n+5*cells+fits,
                  postprocess=5+5*n+picks, verify=4, train=0, query=0)
    steps = sum(phases.values())
    writes = dict.fromkeys(phases,0)
    writes.update(compute=cells, postprocess=picks)
    meter = execution["cost"]
    loops = [(5,n),(7,cells),(18,n)]
    expected = dict(steps=steps, phases=phases, updates=writes, vectors=cells+picks,
                    loops=[(pc,k) for pc,k in loops if k])
    actual = dict(steps=execution["counts"]["steps"],
                  phases={k:v["steps"] for k,v in meter["phases"].items()},
                  updates={k:v["vector_updates"] for k,v in meter["phases"].items()},
                  vectors=execution["counts"]["vector_updates"],
                  loops=[(r["block"],r["iterations"]) for r in meter["loop_iterations"]])
    require(identity("table-work",actual) == identity("table-work",expected)
            and len(execution["trace"]) == steps, "E_EVIDENCE","/table/work",
            "exact stage, update and loop totals", "mismatch")
    return dict(steps=steps,bound=15+10*n+6*cells,phases=phases,cells=cells,
                fit_updates=fits, selected=picks, vector_updates=cells+picks)


def emit(data, work, expected):
    n, cap = data["n"], data["capacity"]
    family = "TableWork.Measured Observed.program Extracted.program"
    worst = """∀ n W, ∃ t log,
    (Observed.program n W (fun _ => 0) (fun _ => 1)).run {} [] = some (t,log) ∧
    log.length = TableWork.bound n W"""
    sample = f"""∃ t, Observed.trace.run {{}} [] = some (t, Observed.events.reverse) ∧
    Observed.solution t = Observed.observedAnswer ∧
    TableWork.Counts {n} {cap} Observed.weights t.answer Observed.events.reverse"""
    numeric = [f"Observed.events.length = {work['steps']}",
               f"TableWork.bound {n} {cap} = {work['bound']}"]
    parts = [(0,4,work["phases"]["preprocess"]), (4,14,work["phases"]["compute"]),
             (14,24,work["phases"]["postprocess"]), (24,28,work["phases"]["verify"]),
             (5,6,n+1),(7,8,work["cells"]+n),(18,19,n+1),
             (10,11,work["cells"]),(11,12,work["fit_updates"]),
             (12,13,work["cells"]),(22,23,work["selected"])]
    numeric.extend(f"TableWork.spanCost {lo} {hi} Observed.events.reverse = {k}" for lo,hi,k in parts)
    totals = " ∧\n    ".join(numeric)
    expected.theorem("tableFamilyWork",family)
    expected.theorem("tableWorst",worst)
    expected.theorem("tableRunWork",sample)
    expected.theorem("tableTotals",totals)
    source = PROOF + f"""
open ORProof
theorem tableFamilyWork : {family} := Observed.measured
theorem tableWorst : {worst} := TableWork.sharp tableFamilyWork
theorem tableRunWork : {sample} := by
  obtain ⟨_,t,_,out,log,valid,_⟩ := Observed.checked
  exact ⟨t,log,out,TableWork.account valid (fun p => Observed.priced p log)⟩
set_option maxRecDepth 10000
set_option maxHeartbeats 14000000
theorem tableTotals : {totals} := by decide +kernel
"""
    return source, [*LIBRARY,"tableFamilyWork","tableWorst","tableRunWork","tableTotals"]


# The rules refer to the monitored blocks under verification. In particular the
# price of a branch comes from its logged PC, not from the erased table theorem.
PROOF = """
namespace Observed
open ORProof ORProof.Monitor ORProof.TableWork ORProof.Indexed ORProof.Knapsack
open ORProof.TableProgram (Frame)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {n W : Nat} {w : Vec} {v : Values} {s t : Frame} {es log : Log}

theorem cellWork (p : Price) (init : s.c = 0)
    (ran : (pc7 n W w v).run s es = some (t,log)) :
    t.i = s.i ∧ cost (bill p) log = cost (bill p) es + columns p w s.i (W+1) + p 7 := by
  unfold pc7 at ran
  have start : s.i = s.i ∧ s.c ≤ W+1 := ⟨rfl,by omega⟩
  have loop := balance (bill p) (p 7) (fun x : Frame => x.i = s.i ∧ x.c ≤ W+1)
    (fun x => columns p w s.i x.c) (fun _ _ _ => rfl) (by
      intro x before y after hx go h
      obtain ⟨a,la,aRun,rest⟩ := seqRun h
      obtain ⟨b,lb,bRun,rest⟩ := seqRun rest
      obtain ⟨c,lc,cRun,dRun⟩ := seqRun rest
      obtain ⟨rfl,rfl⟩ := atomRun dRun
      obtain ⟨rfl,rfl⟩ := atomRun bRun
      obtain ⟨rfl,rfl⟩ := atomRun aRun
      rcases branchRun cRun with ⟨fit,yes⟩ | ⟨miss,no⟩
      · obtain ⟨rfl,rfl⟩ := atomRun yes
        change w x.i ≤ x.c at fit
        rw [hx.1] at fit
        have sub : x.c + 1 - w s.i = (x.c - w s.i)+1 := by omega
        refine ⟨⟨hx.1,Nat.succ_le_succ go⟩,?_⟩
        simp [cost,bill,columns,sub,Nat.succ_mul,cell,hx.1]
        omega
      · change some _ = some _ at no
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj no)
        change ¬w x.i ≤ x.c at miss
        rw [hx.1] at miss
        have sub : x.c + 1 - w s.i = 0 := by omega
        refine ⟨⟨hx.1,Nat.succ_le_succ go⟩,?_⟩
        simp [cost,bill,columns,sub,Nat.sub_eq_zero_of_le
          (show x.c ≤ w s.i by omega),Nat.succ_mul,Nat.zero_mul,cell,hx.1]
        omega) start ran
  obtain ⟨⟨eq,le⟩,_,exit,billEq⟩ := loop
  have last : t.c = W+1 := by omega
  exact ⟨eq,by simpa [init,last,columns] using billEq⟩

theorem rowWork (p : Price) (init : s.i = 0)
    (ran : (pc5 n W w v).run s es = some (t,log)) :
    cost (bill p) log = cost (bill p) es + rows p w W n + p 5 := by
  unfold pc5 at ran
  have loop := balance (bill p) (p 5) (fun _ : Frame => True)
    (fun x => rows p w W x.i) (fun _ _ _ => rfl) (by
      intro x before y after _ go h
      obtain ⟨a,la,aRun,rest⟩ := seqRun h
      obtain ⟨b,lb,bRun,last⟩ := seqRun rest
      obtain ⟨rfl,rfl⟩ := atomRun last
      obtain ⟨rfl,rfl⟩ := atomRun aRun
      obtain ⟨row,eq⟩ := cellWork p rfl bRun
      change b.i = x.i at row
      refine ⟨trivial,?_⟩
      simp [cost,bill,columns,rows,row,fits,sumN,Nat.succ_mul,Nat.add_mul] at eq ⊢
      omega) trivial ran
  obtain ⟨_,le,exit,eq⟩ := loop
  have last : t.i = n := by omega
  simpa [init,last,rows,fits,sumN] using eq

def ready (n : Nat) (s : Frame) :=
  0 ≤ s.j ∧ s.j ≤ n ∧ ∀ k : Nat, (k : Int) < s.j → s.chosen k = 0

theorem recoveryWork (p : Price) (init : s.j = n) (zero : s.chosen = fun _ => 0)
    (ran : (pc18 n W w v).run s es = some (t,log)) :
    cost (bill p) log = cost (bill p) es + n * back p + sumN n t.chosen * p 22 + p 18 := by
  unfold pc18 at ran
  have start : ready n s := by simp [ready,init,zero]
  have loop := balance (bill p) (p 18) (ready n) (recovery p n) (fun _ _ _ => rfl) (by
      intro x before y after hx go h
      obtain ⟨a,la,aRun,rest⟩ := seqRun h
      obtain ⟨b,lb,bRun,rest⟩ := seqRun rest
      obtain ⟨c,lc,cRun,dRun⟩ := seqRun rest
      obtain ⟨rfl,rfl⟩ := atomRun dRun
      obtain ⟨rfl,rfl⟩ := atomRun bRun
      obtain ⟨rfl,rfl⟩ := atomRun aRun
      obtain ⟨nonneg,small,fresh⟩ := hx
      change (0 : Int) < x.j at go
      have diff : n - (x.j.toNat - 1) = n - x.j.toNat + 1 := by omega
      have idx : x.j.toNat - 1 < n := by omega
      rcases branchRun cRun with ⟨_,yes⟩ | ⟨_,no⟩
      · obtain ⟨rfl,rfl⟩ := atomRun yes
        refine ⟨?_,?_⟩
        · simp only [ready,Int.ofNat_eq_coe,Int.natCast_one]
          refine ⟨by omega,by omega,?_⟩
          intro j hj
          rw [if_neg (show j ≠ (x.j - 1).toNat by omega)]
          exact fresh j (by omega)
        · have hit := selected idx (fresh _ (by omega))
          simp [cost,bill,recovery,diff,hit,Nat.succ_mul,back]
          omega
      · change some _ = some _ at no
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj no)
        refine ⟨?_,?_⟩
        · simp only [ready,Int.ofNat_eq_coe,Int.natCast_one]
          exact ⟨by omega,by omega,fun j hj => fresh j (by omega)⟩
        · simp [cost,bill,recovery,diff,Nat.succ_mul,back]
          omega) start ran
  obtain ⟨last,_,exit,eq⟩ := loop
  have stop : t.j = 0 := by have := last.1; change ¬ (0 : Int) < t.j at exit; omega
  simpa [recovery,init,zero,stop,sumZero,Nat.add_assoc] using eq

theorem priced (p : Price) (ran : (program n W w v).run {} [] = some (t,log)) :
    cost (bill p) log = charge p n W w t.answer := by
  unfold program at ran
  obtain ⟨s0,l0,h0,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h0
  obtain ⟨s1,l1,h1,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h1
  obtain ⟨s2,l2,h2,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h2
  obtain ⟨s3,l3,h3,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h3
  obtain ⟨s4,l4,h4,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h4
  obtain ⟨s5,l5,h5,ran⟩ := seqRun ran
  obtain ⟨s14,l14,h14,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h14
  obtain ⟨s15,l15,h15,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h15
  obtain ⟨s16,l16,h16,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h16
  obtain ⟨s17,l17,h17,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h17
  obtain ⟨s18,l18,h18,ran⟩ := seqRun ran
  obtain ⟨s24,l24,h24,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h24
  obtain ⟨s25,l25,h25,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h25
  obtain ⟨s26,l26,h26,ran⟩ := seqRun ran
  obtain ⟨rfl,rfl⟩ := atomRun h26
  obtain ⟨rfl,rfl⟩ := atomRun ran
  have pre := rowWork p rfl h5
  have post := recoveryWork p (by simp) rfl h18
  simp [cost,bill,charge] at pre post ⊢
  omega

theorem measured : Measured program Extracted.program := by
  intro n W w v
  obtain ⟨t,run,_,_,valid,_,optimal,_⟩ := Extracted.optimal n W w v
  have exec : (program n W w v).code {} = some t := by rw [erase]; exact run
  obtain ⟨log,trace⟩ := (program n W w v).complete _ [] _ exec
  exact ⟨t,log,trace,run,valid,optimal,account valid (fun p => priced p trace)⟩

end
end Observed
"""
