module
public import BHPT.AtomBulkFinishSeed

@[expose] public section

/-! # All conditional bare-role prices before the crop

The finite list below does not depend on which sublist of each
original job survives, which vertex is on the path, or which label
will be the image of its primary.  The only input is the allowed
family of transition laws.  Overcounting all parent words costs a
fixed power of the job-size bound.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern
variable {v g K : Nat} {p α : Rat} {S : AtomTemplate v g} {E : EdgeLaw v}

structure BulkWriter (v : Nat) (p : Rat) where
  source : EdgeLaw v
  trials : TrialBounds source p

namespace BulkWriter

def readUp (x : List (Fin (K+1))) (t : Nat) :=
  if h : t<x.length then x[t].val else x.length

def parents (A : RootedBulk S) (rank : S.free≤K) : List (Fin (K+1)) :=
  (List.finRange S.free).map fun t =>
    ⟨A.stem t.val,Nat.lt_succ_of_le (Nat.le_trans (A.stemOrder t.val t.isLt).2 rank)⟩

theorem parents_size (A : RootedBulk S) (rank : S.free≤K) :
    (parents A rank).length=S.free := by
  rw [parents,List.length_map,List.length_finRange]

theorem read_parents (A : RootedBulk S) (rank : S.free≤K) :
    readUp (parents A rank)=A.stem := by
  funext t
  by_cases h : t<(parents A rank).length
  · rw [readUp,dite_eq_left h]
    simp only [parents,List.getElem_map,List.getElem_finRange]
    rfl
  rw [readUp,dite_eq_right h,parents_size]
  rw [parents_size] at h
  exact (ite_eq_right (show ¬t+1<S.free by omega)).symm

open scoped Classical in
noncomputable def write (J : BulkWriter v p) (X : BulkPattern v)
    (x : List (Fin (K+1))) (u : Fin v) : Rat :=
  if order : GoesUp (readUp x) X.length then
    (v:Rat)^(pins X).length *
      price ((BulkChain.create J.trials true _ _ order).conditional u) X
  else 0

theorem recognized (A : RootedBulk S) (B : TrialBounds E p)
    (rank : S.free≤K) (fixed : 0<S.fixed) (X : BulkPattern v) (size : X.length=S.free) :
    write (⟨E,B⟩ : BulkWriter v p) X (parents A rank) = unitPrice A B X := by
  funext u
  unfold write unitPrice RootedBulk.atAnchor
  rw [ite_eq_left fixed]
  have ok : GoesUp (readUp (parents A rank)) X.length := by
    rw [read_parents,size]; exact A.stemOrder
  rw [dite_eq_left ok]
  have q (m : Nat) (π : Nat→Nat) (o : GoesUp π m) (hm : m=S.free) (hp : π=A.stem) :
      (BulkChain.create B true m π o).conditional u = (A.trunk B).conditional u := by
    subst m; subst π; rfl
  change (v:Rat)^(pins X).length * price ((BulkChain.create B true _ _ ok).conditional u) X=_
  rw [q _ _ ok size (read_parents _ _)]

variable (J : List (BulkWriter v p)) (K : Nat) (α : Rat) (X : BulkPattern v)

open scoped Classical in
noncomputable def table : List (Fin v→Rat) :=
  (J.flatMap fun L => (labelTuples (K+1) X.length).map (write L X)).filter
    (fun f => decide (∀ u,Box (f u) (α^(pins X).length)))

theorem table_box : ∀ f∈table J K α X,∀ u,Box (f u) (α^(pins X).length) := by
  classical
  intro f m
  exact of_decide_eq_true (List.mem_filter.mp m).2

theorem table_count : (table J K α X).length≤J.length*(K+1)^X.length := by
  unfold table
  apply Nat.le_trans (List.length_filter_le _ _)
  apply flatMap_length_bound
  intro a _
  rw [List.length_map,label_tuple_count]
  exact Nat.le_refl _

theorem table_mem (A : RootedBulk S) (B : TrialBounds E p)
    (listed : (⟨E,B⟩ : BulkWriter v p)∈J) (rank : S.free≤K)
    (fixed : 0<S.fixed) (free : 0<S.free) (size : X.length=S.free) (rate : (v:Rat)*p≤α) :
    unitPrice A B X∈table J K α X := by
  classical
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,listed,
    List.mem_map.mpr ⟨parents A rank,?_,recognized A B rank fixed X size⟩⟩,
    decide_eq_true (unit_price_bound A B free X size α rate)⟩
  rw [size,←parents_size A rank]
  exact label_tuple_complete _

end BulkWriter
end BHPT.AtomPrep.PinMerge
