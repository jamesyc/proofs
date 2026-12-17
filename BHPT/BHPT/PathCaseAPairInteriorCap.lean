module
public import BHPT.PathCaseAPairInteriorMenu

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.SeatPlan
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g K : Nat} {F : Family g} {U : AtomDecomposition F K}
    (C : U.Trim) {R : C.body.Expansion} (S : SeatPlan R v)
    (mark : Fin C.body.jobs.length→Nat→Bool)

/-- A single size-independent amplitude works for every original guest
and both orientations of its marked interior row. -/
theorem path_predraw_interior_cap (within : ∀ i,(F i).order≤v)
    {κ H t : Rat} (κ0 : 0≤κ) (t0 : 0≤t) (p0 : 0≤S.p) (rate : (v:Rat)*S.p≤t)
    (limit : ∀ a,(S.law a).Envelope κ H) (i : Fin g) (y z : Fin v) :
    S.pathPairInterior mark i y z≤(2*t^2+4)*(v:Rat) := by
  have s0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=v)) p0
  have square : ((v:Rat)*S.p)^2≤t^2 := by
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right rate s0)
      (Rat.mul_le_mul_of_nonneg_left rate t0)
  have q := Rat.mul_le_mul_of_nonneg_left square (by decide : (0:Rat)≤2)
  have q0 : 0≤2*t^2 := Rat.mul_nonneg (by decide) (Rat.pow_nonneg t0)
  apply S.path_predraw_interior_bound C mark within (Rat.add_nonneg q0 (by decide))
  · intro a x y
    have h := S.joint_cap a x y
    grind
  · intro a x y z
    have a1 : (S.profile a x).first y≤2-κ := ((limit a).turn (S.side a x)).left y |>.2
    have a2 : (S.profile a x).first z≤2-κ := ((limit a).turn (S.side a x)).left z |>.2
    grind

end BHPT.AtomPrep.PinMerge.SeatPlan
