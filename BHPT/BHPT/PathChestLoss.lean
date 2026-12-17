module
public import BHPT.PathChestTrim
public import BHPT.PathChestBudget

@[expose] public section

/-! Four types of tests convert a spread menu into a simultaneous
load bound for every row and column of every original fibre. -/
namespace BHPT.PathCase
open SmallCore
variable {b j n p : Nat}

/-- Select x on false, y on true. -/
def Triangle.endAt (t : Triangle b) : Bool → Fin b
  | false => t.x
  | true => t.y

def Diamond.site (u : Diamond b j) (s : Bool) := (u.s, u.physical.endAt s)

theorem Diamond.same_of_row {u v : Diamond b j} (same : u.physical = v.physical)
    (gs : u.s = v.s) : u = v := by
  cases u
  cases v
  simp [Diamond.physical] at same
  simp [same]
  exact gs

theorem Chest.Physical.fibre_end {C : Chest b j} {L : List (Triangle b)}
    (P : C.Physical L) (z : Fin b) (s : Bool) :
    ((fibre L z).map fun t => t.endAt s).Nodup := by
  cases s
  · exact P.fibre_left z
  · exact P.fibre_right z

namespace Chest

def rowMask (C : Chest b j) (t : Triangle b) (g : Fin j) : Bool :=
  decide ((g,t.z) ∈ C.pending ∧ C.openSlot [] t (g,t.z))

def rowAlarm (C : Chest b j) (t : Triangle b) : Bool → Probe b j
  | false => .left t.x (C.rowMask t)
  | true => .right t.y (C.rowMask t)

def colMask (C : Chest b j) (L : List (Triangle b)) (a : Fin j × Fin b)
    (s : Bool) (u : Triangle b) : Bool :=
  (fibre L a.2).any fun t => decide (C.openSlot [] t a ∧ t.endAt s = u.endAt s)

def colAlarm (C : Chest b j) (L : List (Triangle b)) (a : Fin j × Fin b)
    (s : Bool) : Probe b j := .guest a.1 (C.colMask L a s)

def alarms (C : Chest b j) (L : List (Triangle b)) : List (Probe b j) :=
  L.map (fun t => C.rowAlarm t false) ++ L.map (fun t => C.rowAlarm t true) ++
    C.pending.map (fun a => C.colAlarm L a false) ++
    C.pending.map (fun a => C.colAlarm L a true)

variable {C : Chest b j} {L : List (Triangle b)} {z : Fin b}
    {D : List (Diamond b j)}

theorem row_mem {t : Triangle b} (ht : t ∈ L) (s : Bool) :
    C.rowAlarm t s ∈ C.alarms L := by
  cases s <;> simp only [alarms,List.mem_append,List.mem_map] <;> grind

theorem col_mem {a : Fin j × Fin b} (ha : a ∈ C.pending) (s : Bool) :
    C.colAlarm L a s ∈ C.alarms L := by
  cases s <;> simp only [alarms,List.mem_append,List.mem_map] <;> grind

theorem alarms_size (P : C.Physical L) : (C.alarms L).length = 4*C.pending.length := by
  simp only [alarms,List.length_append,List.length_map,P.size]
  omega

theorem hits_row {u v : Diamond b j} (s : Bool)
    (old : u.site s = v.site s) (job : u.req ∈ C.pending)
    (h : C.openSlot [] u.physical u.req) :
    (C.rowAlarm u.physical s).hit v = true := by
  have guest : u.s = v.s := congrArg Prod.fst old
  have label := congrArg Prod.snd old
  have yes : C.rowMask u.physical v.s = true := by
    rw [←guest]
    exact decide_eq_true ⟨job,h⟩
  cases s
  · exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (Eq.symm label),yes⟩
  · exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (Eq.symm label),yes⟩

theorem hits_col {u v : Diamond b j} (s : Bool) (old : u.site s = v.site s)
    (row : u.physical ∈ L) (h : C.openSlot [] u.physical u.req) :
    (C.colAlarm L u.req s).hit v = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨beq_iff_eq.mpr (Eq.symm (congrArg Prod.fst old)),?_⟩
  exact List.any_eq_true.mpr
    ⟨u.physical,mem_fibre.mpr ⟨row,h.1⟩,decide_eq_true ⟨h,congrArg Prod.snd old⟩⟩

namespace Net

variable (A : C.Net L z [] n p)
theorem row_mem_fibre (i : Fin n) : A.row i ∈ fibre L z :=
  A.rows.subset (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)

theorem col_mem_jobs (i : Fin n) : A.col i ∈ C.jobs z :=
  A.cols.subset (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)

theorem clash {e : Fin p} (h : e ∈ A.banned D) :
    ∃ s, (A.link e).site s ∈ D.map (fun v => v.site s) := by
  have bad : ¬C.openSlot D (A.link e).physical (A.link e).req := by
    have hh := (List.mem_filter.mp h).2
    simp [live] at hh
    exact hh
  by_cases q : (A.link e).site false ∈ D.map (fun v => v.site false)
  · exact ⟨false,q⟩
  by_cases r : (A.link e).site true ∈ D.map (fun v => v.site true)
  · exact ⟨true,r⟩
  have m := A.openLink e
  exact False.elim (bad ⟨m.1,m.2.1,m.2.2.1,q,r⟩)

theorem loss_bound {cap : Nat} (E : List (Fin p)) (hn : E.Nodup)
    (ban : E ⊆ A.banned D) (probes : Bool → Probe b j)
    (small : ∀ s, D.countP (probes s).hit < cap)
    (inject : ∀ s e, e ∈ E → ∀ f ∈ E,
      (A.link e).site s = (A.link f).site s → e = f)
    (detect : ∀ s e, e ∈ E → ∀ v : Diamond b j,
      (A.link e).site s = v.site s → (probes s).hit v = true) :
    E.length ≤ 2*cap := by
  let used (s : Bool) (e : Fin p) := decide
    ((A.link e).site s ∈ D.map (fun v => v.site s))
  have side (s : Bool) (F : List (Fin p)) (nf : F.Nodup) (sub : F ⊆ E)
      (u : ∀ e ∈ F, used s e = true) : F.length < cap := by
    let g := fun e => (A.link e).site s
    have ng : (F.map g).Nodup := nodup_key nf
      fun e he f hf eq => inject s e (sub he) f (sub hf) eq
    have sub' : F.map g ⊆ (D.filter (probes s).hit).map (fun v => v.site s) := by
      intro a ha
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp (of_decide_eq_true (u e he))
      exact List.mem_map.mpr ⟨v,List.mem_filter.mpr
        ⟨hv,detect s e (sub he) v eq.symm⟩,eq⟩
    have k := ng.length_le_of_subset sub'
    rw [List.length_map,List.length_map,←List.countP_eq_length_filter] at k
    exact Nat.lt_of_le_of_lt k (small s)
  have a := side false (E.filter (used false)) (hn.filter _)
    (fun _ h => (List.mem_filter.mp h).1) (fun _ he => (List.mem_filter.mp he).2)
  have c : ∀ e ∈ E.filter (fun e => !used false e), used true e = true := by
    intro e he
    obtain ⟨hem,hf⟩ := List.mem_filter.mp he
    obtain ⟨s,hs⟩ := A.clash (ban hem)
    cases s
    · have hh : used false e = true := decide_eq_true hs
      simp [hh] at hf
    · exact decide_eq_true hs
  have k := side true _ (hn.filter _) (fun _ h => (List.mem_filter.mp h).1) c
  have part := Graph.length_filter_split E (used false)
  omega

theorem left_loss {cap : Nat}
    (ok : ∀ t ∈ C.alarms L, D.countP t.hit < cap) (i : Fin n) :
    (bucket (A.banned D) A.graph.left i).length ≤ 2*cap := by
  have hrow := (mem_fibre.mp (A.row_mem_fibre i)).1
  have rb (e : Fin p) (he : e ∈ bucket (A.banned D) A.graph.left i) :
      (A.link e).physical = A.row i := (A.left e).trans
        (congrArg A.row ((mem_bucket ..).mp he).2)
  apply A.loss_bound (bucket (A.banned D) A.graph.left i) (((List.nodup_finRange p).filter _).filter _)
    (fun _ h => (List.mem_filter.mp h).1) (C.rowAlarm (A.row i)) (fun s => ok _ (row_mem hrow s))
  · intro s e he f hf eq
    apply A.unique
    exact Diamond.same_of_row ((rb e he).trans (rb f hf).symm) (congrArg Prod.fst eq)
  · intro s e he v eq
    rw [←rb e he]
    apply hits_row s eq _ (A.openLink e)
    rw [A.right]
    exact (mem_jobs.mp (A.col_mem_jobs _)).1

theorem right_loss (P : C.Physical L) {cap : Nat}
    (ok : ∀ t ∈ C.alarms L, D.countP t.hit < cap) (i : Fin n) :
    (bucket (A.banned D) A.graph.right i).length ≤ 2*cap := by
  have hcol := (mem_jobs.mp (A.col_mem_jobs i)).1
  have rb (e : Fin p) (he : e ∈ bucket (A.banned D) A.graph.right i) :
      (A.link e).req = A.col i := (A.right e).trans
        (congrArg A.col ((mem_bucket ..).mp he).2)
  have useRow (e : Fin p) : (A.link e).physical ∈ fibre L z := by
    rw [A.left]
    exact A.row_mem_fibre _
  apply A.loss_bound (bucket (A.banned D) A.graph.right i) (((List.nodup_finRange p).filter _).filter _)
    (fun _ h => (List.mem_filter.mp h).1) (C.colAlarm L (A.col i)) (fun s => ok _ (col_mem hcol s))
  · intro s e he f hf eq
    apply A.unique
    apply Diamond.same_of_row _ (congrArg Prod.fst eq)
    exact key_injective (P.fibre_end z s) (useRow e) (useRow f) (congrArg Prod.snd eq)
  · intro s e he v eq
    rw [←rb e he]
    exact hits_col s eq (mem_fibre.mp (useRow e)).1 (A.openLink e)

end Net

/-- Static version: the cut is evaluated on the original graph in
each fibre, BEFORE any choice of guest. Only the physical triangle
selection, multiplicity ceiling of the alarms, and original cuts are
inputs. The output assigns all actual jobs with both slot constraints. -/
theorem solve_of_static (P : C.Physical L) {d h q cap : Nat}
    (hd : d = 8*h) (hp : 0 < h)
    (quota : ∀ t ∈ C.alarms L, mass (List.finRange b) (C.fee L t) ≤ d*q)
    (count : 3^q * (4*C.pending.length) < 2^cap)
    (base : ∀ z, ∃ n k, ∃ A : C.Net L z [] n k, CutRoom A.graph d (2*cap)) :
    C.Solved := by
  rw [←alarms_size P] at count
  apply solve_of_budget P (C.alarms L) d cap
    (Monitor.safe_start hd hp _ _ _ _ quota count)
  intro z _ D _ _ ok
  obtain ⟨n,k,A,room⟩ := base z
  exact ⟨n,_,A.trim D,A.surviving D room (A.left_loss ok) (A.right_loss P ok)⟩

end Chest
end BHPT.PathCase
