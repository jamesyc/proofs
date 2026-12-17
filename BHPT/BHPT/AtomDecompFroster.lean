module
public import BHPT.AtomDecompFprune
public import BHPT.AtomDecompRegistry
public import BHPT.PathCaseStageB

@[expose] public section

/-! Exact quota of parity-leaf names outside a predetermined path pool.
The selected guests need not have disjoint leaf parents within a row. -/
namespace BHPT.AtomPrep.Parity
open Decomp PathCase

structure Batch {g : Nat} (F : Family g) where
  rows : ∀ i,Row (F i)

namespace Batch

variable {g n : Nat} {F : Family g} (W : Batch F)

abbrev family (i) := (W.rows i).body
abbrev Site := AtomDecomposition.Site F

def ids : List (Site (F:=F)) := (List.finRange g).flatMap fun i =>
  (W.rows i).gone.map (Sigma.mk i)

theorem mem_ids {i x} : (⟨i,x⟩ : Site (F:=F))∈W.ids ↔ x∈(W.rows i).gone := by
  constructor
  · intro m
    obtain ⟨j,_,n⟩ := List.mem_flatMap.mp m
    obtain ⟨y,h,e⟩ := List.mem_map.mp n
    cases e
    exact h
  · intro m
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨x,m,rfl⟩⟩

theorem ids_distinct : W.ids.Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    exact List.Pairwise.map (Sigma.mk i) (fun x y ne e => by cases e; exact ne rfl)
      (W.rows i).distinct
  · exact (List.nodup_finRange g).imp (fun {i j} ne x hx y hy eq => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Sigma.fst eq))

theorem length : W.ids.length = Series (fun i => (W.rows i).gone.length) := by
  simp only [ids,List.length_flatMap,List.length_map,List.finRange,List.map_ofFn,
    Function.comp_def,Series]

theorem budget : totalEdges W.family + W.ids.length = totalEdges F := by
  rw [W.length]
  unfold totalEdges
  rw [←series_add]
  exact congrArg Series (funext (fun i => (W.rows i).edges))

theorem orders (s : NormalStock n F) : ∀ i,(W.family i).order≤hostOrder n :=
  fun i => Nat.le_trans (Nat.le.intro (W.rows i).size) (s.within i)

def parent (s : Site (F:=F)) := (W.rows s.1).number ((W.rows s.1).parent s.2)

def blank (T : Tree) : BarePacking T := ⟨0,Fin.elim0,fun {a} => a.elim0⟩

def adapt (P : (i : Fin g)→BarePacking (F i)) (pool : List (Fin g))
    (keep : ∀ i∈pool,W.family i=F i) (i : Fin g) : BarePacking (W.family i) :=
  if m : i∈pool then (keep i m).symm ▸ P i else blank _

theorem adapt_size (P : (i : Fin g)→BarePacking (F i)) (pool : List (Fin g))
    (keep : ∀ i∈pool,W.family i=F i) (i) :
    (W.adapt P pool keep i).count=if i∈pool then (P i).count else 0 := by
  by_cases m : i∈pool
  · rw [adapt,dite_eq_left m,ite_eq_left m]
    have eq : ∀ A B : Tree,∀ h : A=B,∀ a : BarePacking A,
        (show BarePacking B from h ▸ a).count=a.count := by
      intro A B h a
      cases h
      rfl
    exact eq _ _ _ _
  · rw [adapt,dite_eq_right m,ite_eq_right m]
    rfl

theorem available (s : NormalStock n F) (big : 3≤n) (pool : List (Fin g)) :
    hostOrder n-1 ≤ pool.length+
      ((List.finRange g).filter (fun i => decide (2≤(F i).size ∧ i∉pool))).length := by
  let E := (List.finRange g).filter (fun i => decide (2≤(F i).size))
  have d : E.Nodup := (List.nodup_finRange _).filter _
  apply Nat.le_trans (s.nontrivial big)
  rw [←List.length_append]
  apply d.length_le_of_subset
  intro i hi
  by_cases p : i∈pool
  · exact List.mem_append_left _ p
  · exact List.mem_append_right _ (List.mem_filter.mpr
      ⟨List.mem_finRange _,decide_eq_true ⟨of_decide_eq_true (List.mem_filter.mp hi).2,p⟩⟩)

theorem quota (s : NormalStock n F) (big : 3≤n) (pool : List (Fin g))
    (q : Nat) (room : q+2*pool.length≤2*(hostOrder n-1)) :
    ∃ W : Batch F, W.ids.length=q ∧ ∀ i∈pool,W.rows i=Row.fixed _ := by
  let ok := fun i => 2≤(F i).size ∧ i∉pool
  let cap := fun i => if ok i then 2 else 0
  have h := available s big pool
  have enough : q ≤ Series cap := by
    let E := List.finRange g
    let b := fun i => decide (ok i)
    have e : Series cap=2*(E.filter b).length := by
      rw [←DegreeLedger.count_eq_length_filter]
      change Series cap = 2*SmallCore.mass E (fun i => if b i then 1 else 0)
      rw [←SmallCore.mass_scale]
      have eq : cap=(fun i => 2*(if b i then 1 else 0)) := by
        funext i
        by_cases m : ok i <;> simp [cap,b,m]
      rw [eq]
      simp only [Series,SmallCore.mass,E,List.finRange,List.map_ofFn,Function.comp_def]
    rw [e]
    change hostOrder n-1 ≤ pool.length+(E.filter b).length at h
    omega
  obtain ⟨f,limit,total⟩ := series_restrict cap q enough
  have bound : ∀ i,f i≤2 := by
    intro i
    apply Nat.le_trans (limit i)
    unfold cap
    split <;> omega
  let R := fun i => if hi : ok i then (Tips.choose hi.1 (f i) (bound i)).row else Row.fixed (F i)
  have eq : ∀ i,(R i).gone.length=f i := by
    intro i
    by_cases hi : ok i
    · rw [show R i = _ from dite_eq_left hi]
      exact Tips.length_choose hi.1 (f i) (bound i)
    · have h := limit i
      rw [show cap i=0 from ite_eq_right hi] at h
      rw [show R i = _ from dite_eq_right hi]
      exact (Nat.eq_zero_of_le_zero h).symm
  refine ⟨⟨R⟩,?_,?_⟩
  · rw [length,(show (fun i => (R i).gone.length)=f from funext eq)]
    exact total
  · intro i hi
    exact dite_eq_right (show ¬ok i from fun h => h.2 hi)

theorem ignore_crop (P : (i : Fin g)→BarePacking (F i)) (pool : List (Fin g))
    (stay : ∀ i∈pool,W.rows i=Row.fixed _)
    (C : Plans (W.adapt P pool (fun i m => congrArg Row.body (stay i m))))
    (i) (m : (W.rows i).gone≠[]) : ∀ x, ¬(C i).cutInterior x := by
  have w : i∉pool := by
    intro h
    apply m
    rw [stay i h]
    rfl
  rintro x ⟨a,_⟩
  have h := ((C i).source a).isLt
  have z := W.adapt_size P pool (fun j h => congrArg Row.body (stay j h)) i
  rw [ite_eq_right w] at z
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq h z)

variable {B : (i : Fin g)→BarePacking (W.family i)} {C : Plans B} (A : Exterior C n)

def Clear := ∀ i,(W.rows i).gone≠[]→∀ x,¬(C i).cutInterior x

/-- Any actual subset of unused guest slots, for example a raw-mask
subgraph. No assumption that every vacant slot is acceptable. -/
structure Ports (A : Exterior C n) where
  ok : Fin g→Fin (hostOrder n)→Bool
  unused : ∀ i y,ok i y=true→∀ t,¬(C i).cutInterior t→A.image i t≠y

variable (V : W.Ports A)

def roster (V : W.Ports A) : LeafRoster (hostOrder n) g where
  count := W.ids.length
  guest k := (W.ids.get k).1
  parent k := A.image (W.ids.get k).1 (W.parent (W.ids.get k))
  allowed := V.ok

theorem guest_bound (i) : (W.roster A V).guestCount i ≤ 2 := by
  unfold LeafRoster.guestCount
  rw [List.countP_eq_length_filter]
  refine Nat.le_trans ?_ (W.rows i).cap
  apply inject_bound ((List.nodup_finRange _).filter _) _
    (fun k x => W.ids.get k=(⟨i,x⟩ : Site (F:=F)))
  · intro k hk
    have e : (W.ids.get k).1=i := eq_of_beq (List.mem_filter.mp hk).2
    subst i
    exact ⟨_,W.mem_ids.mp (W.ids.get_mem k),rfl⟩
  · exact fun _ _ _ _ _ _ e f => get_inj W.ids_distinct (e.trans f.symm)

end Batch
end BHPT.AtomPrep.Parity
