module
public import BHPT.SmallCoreExceptionalLightChronology
public import BHPT.SmallCoreWeightedNormalize

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open SafePairs BlockEligibility.Weighted

/-- State-dependent selection is exactly uniform on the legal live
menu. The denominator is the actual menu’s length, not the cell size. -/
def uniform {A : List (Fin w)} (pos : 0<A.length) : Law A :=
  Law.normalize pos (fun _=>1) (fun _=>by decide)

theorem uniform_hit {A : List (Fin w)} (nd : A.Nodup) (pos : 0<A.length)
    (t : Fin w) (val : Rat) :
    (uniform pos).average (fun a => if a.val=t then val else 0)=
      if t∈A then val/(A.length:Rat) else 0 := by
  unfold uniform
  simpa only [rowMass_const,Rat.mul_one,Rat.one_mul] using
    Law.named_hit_mean nd pos (fun _=>1) (fun _ _=>by decide) val t

/-- An exact uniform conditional mean for the two mutually exclusive
causes. It is one singleton average per live step, even for a pair:
either the earlier head is already present, or it occurs now. -/
theorem uniform_pair {A : List (Fin w)} (nd : A.Nodup) (pos : 0<A.length)
    (before : Book w) (x y : Fin w) (u : Nat) (apart : x≠y) :
    (uniform pos).average (fun a => (increment before x y a.val u:Rat))=
      if planted before y then (if x∈A then (u:Rat)/(A.length:Rat) else 0)
      else (if y∈A then (load before x:Rat)/(A.length:Rat) else 0) := by
  by_cases h : planted before y
  · rw [ite_eq_left h, ←uniform_hit nd pos x (u:Rat)]
    apply Law.average_eq
    intro a
    by_cases eq : a.val=x <;> simp [increment,eq,h]
  · rw [ite_eq_right h,←uniform_hit nd pos y (load before x:Rat)]
    apply Law.average_eq
    intro a
    by_cases aX : a.val=x <;> by_cases aY : a.val=y
    · exact (apart (aX.symm.trans aY)).elim
    all_goals simp [increment,aX,aY,h,apart,Ne.symm apart]

theorem uniform_pair_cap {A : List (Fin w)} (nd : A.Nodup) (pos : 0<A.length)
    (before : Book w) (x y : Fin w) (u f : Nat) (apart : x≠y)
    (floorPos : 0<f) (room : f≤A.length) :
    (uniform pos).average (fun a => (increment before x y a.val u:Rat))≤
      if planted before y then (u:Rat)/(f:Rat) else (load before x:Rat)/(f:Rat) := by
  rw [uniform_pair nd pos before x y u apart]
  have f0 : 0<(f:Rat) := Rat.natCast_pos.mpr floorPos
  have a0 : 0<(A.length:Rat) := Rat.natCast_pos.mpr pos
  have recip : (A.length:Rat)⁻¹≤(f:Rat)⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos f0 a0)
    have first : (A.length:Rat)⁻¹*((f:Rat)*(A.length:Rat))=(f:Rat) := by
      rw [Rat.mul_comm (f:Rat),←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt a0),Rat.one_mul]
    rw [first,←Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt f0),Rat.one_mul]
    exact Rat.natCast_le_natCast.mpr room
  have go (a : Nat) (b : Fin w) :
      (if b∈A then (a:Rat)/(A.length:Rat) else 0)≤(a:Rat)/(f:Rat) := by
    rw [Rat.div_def]
    by_cases h : b∈A
    · rw [ite_eq_left h,Rat.div_def]
      exact Rat.mul_le_mul_of_nonneg_left recip Rat.natCast_nonneg
    · rw [ite_eq_right h]
      exact Rat.mul_nonneg Rat.natCast_nonneg
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr floorPos)))
  split <;> apply go

end BHPT.SmallCore.ExceptionalSelected.Light
