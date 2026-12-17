module
public import BHPT.AtomBulkFinishGatePort

@[expose] public section

/-! # Regroup primary weights by their original fixed endpoint -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {v g c j K w : Nat} {S : AtomTemplate v g} {F : Family g}
    {D : AtomDecomposition F K} {R : D.Expansion} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

open scoped Classical in
theorem source_at_job (cost : D.Costed w v limit)
    (q : Fin D.jobs.length→Rat) (z : Fin v) (i : Fin g) :
    ((D i).anchors.map fun p => if B.label i p=z then priceAt R q i p else 0).sum =
      ((D.atGuest i).map fun a => if B.primaryAt a z then q a else 0).sum := by
  have p := R.post_mask cost i .primary [] (fun a _ => q a)
    (fun p => decide (B.label i p=z))
  simp only [decide_eq_true_eq,Expansion.roster_here] at p
  apply Eq.trans p
  apply congrArg List.sum
  apply List.map_congr_left
  intro a m
  have gi : (D.job a).1=i := B.here m
  subst i
  by_cases att : 0<(B.job a).fixed
  · obtain ⟨x,k,r⟩ := B.start_eq a att
    rw [k,List.map_singleton,List.sum_singleton]
    have eq : B.label (D.job a).1 x=z ↔ B.primaryAt a z := by
      rw [primaryAt,r]
      exact ⟨fun h => ⟨att,h⟩,And.right⟩
    exact ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)
  rw [B.empty_port a att,List.map_nil,List.sum_nil,ite_eq_right (fun h => att h.1)]

open scoped Classical in
theorem source_paid (cost : D.Costed w v limit)
    (W : Fin g→Rat) (q : Fin D.jobs.length→Rat) (z : Fin v) :
    B.atSource W q z =
      ((List.finRange D.jobs.length).map fun a =>
        if B.primaryAt a z then W (B.job a).guest*q a else 0).sum := by
  rw [atSource,←all_guests]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [B.source_at_job cost,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a m
  rw [B.here m]
  split
  · rfl
  exact Rat.mul_zero _

theorem arrivals_at_source (cost : D.Costed w v limit) (y z : Fin v) :
    B.arrivals y z=B.atSource (fun i => B.slotPrice i y) (B.firstFare z y) z := by
  classical
  rw [B.source_paid cost]
  exact congrArg List.sum (List.map_congr_left fun a _ => B.at_arm a y z)

noncomputable def primaryCount (z : Fin v) := B.atSource (fun _ => 1) (fun _ => 1) z

noncomputable def sourcePlan (q : Fin D.jobs.length→Rat) (z : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    if 0<(B.job a).fixed then (B.cell a).source.first z*q a else 0).sum

theorem ideal_fare (y z : Fin v) :
    B.sourcePlan (B.firstFare z y) z=
      ((List.finRange D.jobs.length).map fun a =>
        if 0<(B.job a).fixed then (B.cell a).source.joint (z,y) else 0).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  split
  · unfold firstFare EdgeLaw.forward
    have n := Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr (B.cell a).trials.order_pos)
      ((B.cell a).source.first_pos z))
    rw [←Rat.mul_assoc,Rat.mul_comm ((B.cell a).source.first z),Rat.mul_comm,
      Rat.div_mul_cancel n]
  rfl

end BulkBoard
end BHPT.AtomPrep.PinMerge
