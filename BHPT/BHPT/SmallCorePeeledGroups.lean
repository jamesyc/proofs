module
public import BHPT.SmallCorePeeledSeed
public import BHPT.SmallCoreDebrisLedger
public import BHPT.SmallCoreGroupLengths

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted MultiLeaf ClosedTransfers
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (r : RosterSource F G)

noncomputable def debrisIndex (x : Fin (m+1+p)) (hx : x∈Z.exceptionActive) : Fin (m+1) :=
  Classical.choose (List.mem_map.mp hx)

theorem debrisIndex_for (x : Fin (m+1+p)) (hx : x∈Z.exceptionActive) :
    Z.debrisIndex x hx∈Z.roster.debris ∧ activeHost p (Z.debrisIndex x hx)=x :=
  Classical.choose_spec (List.mem_map.mp hx)

theorem debris_tree (x : Fin (m+1+p)) (hx : x∈Z.exceptionActive) :
    Z.exceptionalFamily x=G (Z.debrisIndex x hx) := by
  have here : Z.exceptionalFamily (activeHost p (Z.debrisIndex x hx))=G (Z.debrisIndex x hx) := by
    simp [activeHost]
  exact (congrArg Z.exceptionalFamily (Z.debrisIndex_for x hx).2).symm.trans here

noncomputable def peeledGroup (t : OriginalFrame Z.exceptionalFamily) (hx : t.1∈Z.exceptionActive) :
    LeafGroup F (m+1+p) where
  tree := Z.exceptionalFamily t.1
  ids := r.bin (Z.debrisIndex t.1 hx)
  expand := fun ok => r.expand _ ((Z.debris_tree t.1 hx) ▸ ok)
  frame := t.2

theorem peeledGroup_wait (t : OriginalFrame Z.exceptionalFamily) (hx : t.1∈Z.exceptionActive)
    (y : Fin (m+1+p)) : ((Z.peeledGroup r t hx).atTail y).length=t.2.waitAt y := by
  change ((t.2.pending.map (t.2.placed.image ∘ t.2.parent)).filter (fun x => decide (x=y))).length=_
  rw [List.filter_map,List.length_map]
  rfl

theorem peeledGroup_inactive (t : OriginalFrame Z.exceptionalFamily) (hx : t.1∈Z.exceptionActive) :
    (Z.peeledGroup r t hx).old=bill t := rfl

theorem no_wait_of_ne {T : Tree} {H : Graph w} (A : Frame T H) {y : Fin w}
    (ne : ∀ u∈A.pending,A.placed.image (A.parent u)≠y) :
    A.waitAt y=0 := by
  unfold Frame.waitAt
  have q : A.pending.filter (fun u => decide (A.placed.image (A.parent u)=y))=[] := by
    apply List.filter_eq_nil_iff.mpr
    exact fun u um eq => ne u um (of_decide_eq_true eq)
  rw [q]
  rfl

/-- An address left on the original exceptional panel can occur as
unspent source in at most its own original guest. -/
theorem one_wait_per_owner (L : List (OriginalFrame Z.exceptionalFamily))
    (nd : (L.map Sigma.fst).Nodup) (k : Nat)
    (cap : ∀ t∈L,t.2.pending.length≤k)
    (only : ∀ t∈L,∀ u∈t.2.pending,t.2.placed.image (t.2.parent u)∉Z.restLabels→
      t.2.placed.image (t.2.parent u)=t.1) (y : Fin (m+1+p)) (out : y∉Z.restLabels) :
    mass L (fun t => t.2.waitAt y)≤k := by
  induction L with
  | nil => simp [mass]
  | cons t L ih =>
    have dd := List.nodup_cons.mp nd
    change t.2.waitAt y + mass L (fun t => t.2.waitAt y)≤k
    have lost (s) (sm : s∈t::L) (neq : s.1≠y) : s.2.waitAt y=0 :=
      no_wait_of_ne s.2 (fun u um e => neq ((only s sm u um (e.symm ▸ out)).symm.trans e))
    by_cases owns : t.1=y
    · have zero : mass L (fun t => t.2.waitAt y)=0 := by
        unfold mass
        rw [show L.map (fun t => t.2.waitAt y)=L.map (fun _=>0) by
          apply List.map_congr_left
          intro s sm
          exact lost s (List.mem_cons_of_mem _ sm) (fun eq => dd.1 (owns.symm ▸ (eq ▸ List.mem_map_of_mem sm)))]
        change mass L (fun _=>0)=0
        rw [mass_const,Nat.zero_mul]
      rw [zero,Nat.add_zero]
      exact Nat.le_trans (List.length_filter_le _ _) (cap _ List.mem_cons_self)
    · rw [lost _ List.mem_cons_self owns,Nat.zero_add]
      exact ih dd.2 (fun s sm => cap s (List.mem_cons_of_mem _ sm))
        (fun s sm => only s (List.mem_cons_of_mem _ sm))

end BHPT.SmallCore.Regular.Layout
