module
public import BHPT.PathCaseAPairIdealLink

@[expose] public section

/-! The actual cropped interior ideal has a uniform row density cap
from the original cost ledger; it does not assume full-tree coverage
after the cut. Both orientations share the same ample per-edge bound. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (B : BulkBoard R v c) (M : B.Changes)

theorem path_pair_density_cap (cost : D.Costed w v limit) (i : Fin g) (y z : Fin v)
    (within : (F i).order≤v) (A : Rat) (a0 : 0≤A)
    (joint : ∀ a,BulkBoard.joint (B.readSeat.law a) y z≤A)
    (profile : ∀ a x,(B.readSeat.profile a x).first y+(B.readSeat.profile a x).first z≤A) :
    0≤B.readSeat.pathPairInterior (fun a t=>(M a).marked t) i y z ∧
    B.readSeat.pathPairInterior (fun a t=>(M a).marked t) i y z≤A*(6*(v:Rat)) := by
  refine ⟨B.readSeat.path_pair_interior_nonneg _ _ _ _,?_⟩
  have point (a : Fin D.jobs.length) (u w : Nat) :
      B.readSeat.pathPairKernel (fun a t=>(M a).marked t) a y z u w≤A := by
    unfold SeatPlan.pathPairKernel
    split
    · split
      · exact profile a _
      · exact a0
    · exact joint a
  have h : B.readSeat.pathPairInterior (fun a t=>(M a).marked t) i y z≤A*B.pathInWidth i := by
    unfold SeatPlan.pathPairInterior pathInWidth
    rw [←rat_sum_map_scale]
    apply rat_sum_map_le
    intro a _
    rw [Rat.mul_comm A,←rat_sum_const]
    apply rat_sum_map_le
    intro t _
    exact point a t.low.val t.high.val
  have q := Rat.le_trans (B.path_inside_width_le i)
    (Rat.mul_le_mul_of_nonneg_left (B.path_width_le cost i within) (by decide : (0:Rat)≤2))
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left (by grind : B.pathInWidth i≤6*(v:Rat)) a0)

end BHPT.AtomPrep.PinMerge.BulkBoard
