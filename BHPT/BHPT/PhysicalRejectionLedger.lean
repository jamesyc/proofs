module
public import BHPT.PhysicalChargeStrict

@[expose] public section

/-! A single final rejection list covers every earlier test, without
assuming that the final masks were fixed before the sample. -/
namespace BHPT.AtomPrep.PinMerge.AnchorGuardStock
variable {v g : Nat} (S : AnchorGuardStock v g)

theorem monotone (i : Fin g) (y : Fin v) (a d : List (Fin v))
    (ha : ∀ x∈a,x≠y) (hd : ∀ x∈d,x≠y) (k : Nat)
    (j : Fin g) (n p q : List (Fin v)) :
    S.targets j n p q⊆(S.updated i y a d ha hd k).targets j n p q := by
  intro z m
  simp only [targets,updated,List.mem_append] at m ⊢
  rcases m with ((((m|m)|m)|m)|m)|m
  · left;left;left;left;left
    split
    · exact List.mem_cons_of_mem _ m
    exact m
  · exact .inl (.inl (.inl (.inl (.inr m))))
  · exact .inl (.inl (.inl (.inr m)))
  · obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp m
    left;left;right
    refine List.mem_flatMap.mpr ⟨x,hx,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩⟩
    rw [decide_eq_true_eq,label_mult_neighbors_append]
    exact Nat.le_trans (of_decide_eq_true (List.mem_filter.mp h).2) (Nat.le_add_right _ _)
  · obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp m
    left;right
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,?_⟩
    rw [oldNeighbors,List.filterMap_append]
    exact List.mem_append_left _ h
  · right
    refine List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩
    rw [decide_eq_true_eq,labelMultiplicity,List.countP_append]
    exact Nat.le_trans (of_decide_eq_true (List.mem_filter.mp m).2) (Nat.le_add_right _ _)

end BHPT.AtomPrep.PinMerge.AnchorGuardStock

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge Coins Nibble AtomDecomposition Binary
variable {v g K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
    {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

theorem targets_persist (N : NativeAnchorRun good p A W) (hit : N.Reaches Z tr)
    (j : Fin g) (n a d : List (Fin v)) :
    A.cur.S.targets j n a d⊆Z.cur.S.targets j n a d := by
  induction N generalizing tr with
  | finish P _ =>
    cases tr with
    | nil => rw [show Z=P from hit];exact List.Subset.refl _
    | cons _ _ => exact False.elim hit
  | draw P i W hk row next ih =>
    cases tr with
    | nil => exact False.elim hit
    | cons y tail =>
      obtain ⟨pos,rest⟩ := hit
      let r := (row.paid y pos).val
      exact List.Subset.trans (P.cur.S.monotone i r.site _ _ r.earlierNe r.directNe row.charge j n a d)
        (ih y pos rest)

def closer (D : AtomDecomposition F K) (i : Fin g) (x : Fin (F i).order) :=
  (D i).nonhubIDs++(D i).earlier x++((D i).earlier x).flatMap (D i).direct

def guards (Z : NativeAnchorState D v O E) (i : Fin g) (x : Fin (F i).order) :=
  Z.cur.S.targets i ((closer D i x).map (Z.cur.label i))
    (((D i).earlier x).map (Z.cur.label i)) (((D i).direct x).map (Z.cur.label i))

theorem reject_at (N : NativeAnchorRun good p A W) (hit : N.Reaches Z tr)
    (i : Fin g) (hk : (A.cur.A i).1<(D i).newOrder.length) :
    A.cur.S.targets i ((A.cur.A i).2.predecessorGuard hk) ((A.cur.A i).2.earlierLabels hk)
      ((A.cur.A i).2.directLabels hk) ⊆ guards Z i ((D i).current (A.cur.A i).1 hk) := by
  let x := (D i).current (A.cur.A i).1 hk
  have earlier : ((D i).earlier x).map (Z.cur.label i)=(A.cur.A i).2.earlierLabels hk :=
    List.map_congr_left fun _ m=>BulkPulse.retained N hit ((D i).all_earlier_placed (good i) _ hk m)
  have eq : (closer D i x).map (Z.cur.label i)=(A.cur.A i).2.predecessorGuard hk := by
    rw [closer,List.map_append,List.map_append,earlier,AnchorPrefix.predecessorGuard]
    have left : (D i).nonhubIDs.map (Z.cur.label i)=(D i).nonhubIDs.map (A.cur.label i) :=
      List.map_congr_left fun _ m=>BulkPulse.retained N hit (List.mem_append_left _
        (List.mem_append_left _ (List.mem_filter.mp m).1))
    have right : (((D i).earlier x).flatMap (D i).direct).map (Z.cur.label i)=
        (((D i).earlier x).flatMap (D i).direct).map (A.cur.label i) :=
      List.map_congr_left fun _ m=>BulkPulse.retained N hit
        ((D i).direct_predecessors_of_predecessors_placed (good i) _ hk m)
    rw [left,right]
    rfl
  have last := direct_read N hit i hk
  rw [directIndex] at last
  rw [guards,eq,earlier,last]
  exact targets_persist N hit _ _ _ _

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
