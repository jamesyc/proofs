module
public import BHPT.TerminalMarkReadout

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinMerge PinColor Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)

private theorem weight_ordinary (q : D.LeafID→Fin v→Rat) (s : D.Cell) (y : Fin v) :
    J.route.weight (fun u x => if J.ordinaryOwner u then q u x else 0) (.inr s) y=
      J.route.weight q (.inr s) y := by
  unfold Routing.weight Routing.sent
  split
  next h =>
    have note : J.ordinaryOwner (Classical.choose h)=true := by
      unfold ordinaryOwner
      rw [Classical.choose_spec h]
    simp [note]
  rfl

private theorem weight_pin_zero (q : D.LeafID→Fin v→Rat) (h : A.HostHub) (j : Fin h.val.pins) (y : Fin v) :
    J.route.weight (fun u x => if J.ordinaryOwner u then q u x else 0) (.inl ⟨h,j⟩) y=0 := by
  unfold Routing.weight Routing.sent
  split
  next z =>
    have note : J.ordinaryOwner (Classical.choose z)=false := by
      unfold ordinaryOwner
      rw [Classical.choose_spec z]
    simp [note]
  rfl

/-- The ordinary-only projection of the original goal is exactly
the atom goal used by the installed-matching receipt. -/
theorem ordinary_goal_eq_atomGoal (q : D.LeafID→Fin v→Rat) :
    J.goal (fun u y => if J.ordinaryOwner u then q u y else 0)=J.atomGoal q := by
  rw [J.estimates]
  have zp : J.pinGoal (fun u y => if J.ordinaryOwner u then q u y else 0)=0 := by
    unfold pinGoal testMean Routing.pinPart
    simp only [weight_pin_zero,Rat.mul_zero,Rat.zero_mul,Rat.div_def,rat_sum_const]
  have xa : J.atomGoal (fun u y => if J.ordinaryOwner u then q u y else 0)=J.atomGoal q := by
    unfold atomGoal testMean Routing.atomPart
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    unfold sortedPayer
    rw [J.weight_ordinary]
  rw [zp,xa,Rat.zero_add]

theorem ordinary_column_eq_atomGoal (f : D.LeafID→Rat) (y : Fin v) (b : Fin g→Rat) :
    J.goal (column (D:=D) y (fun u => if J.ordinaryOwner u then f u else 0) b)=
      J.atomGoal (column (D:=D) y f b) := by
  rw [←J.ordinary_goal_eq_atomGoal]
  apply congrArg (fun q => J.goal q)
  funext u x
  unfold column
  cases h : J.ordinaryOwner u <;> simp [h,Rat.mul_zero]

end BHPT.AtomPrep.AtomDecomposition.TipBook
