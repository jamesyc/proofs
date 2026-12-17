module
public import BHPT.AtomDecompAGjoin

@[expose] public section

/-! Pointwise range estimates after replacing unavailable rows or
columns by the flat row and normalizing. Both conclusions apply even
on those replaced names. -/
namespace BHPT.AtomPrep.PinMerge.PinFill
open Coins Nibble Binary
variable {κ b e t x M : Rat}

theorem normalized (k0 : 0<κ) (b1 : b≤1) (e0 : 0≤e)
    (gap : κ+5*e≤b) (mass : Box (t-1) (2*e))
    (row : b-e≤x ∧ x≤2-b+e) : κ≤t⁻¹*x ∧ t⁻¹*x≤2-κ := by
  obtain ⟨lo,hi⟩ := mass
  obtain ⟨a,d⟩ := row
  have k1 : κ≤1 := by grind
  have t0 : 0<t := by grind
  have low : κ*t≤x := by
    have r := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt k0)
    have q := Rat.mul_le_mul_of_nonneg_right k1 (Rat.mul_nonneg (by decide : (0:Rat)≤2) e0)
    grind
  have high : x≤(2-κ)*t := by
    have r := Rat.mul_le_mul_of_nonneg_left lo (show 0≤2-κ by grind)
    have q := Rat.mul_le_mul_of_nonneg_right (show 2-κ≤2 by grind)
      (Rat.mul_nonneg (by decide : (0:Rat)≤2) e0)
    grind
  have id : t⁻¹*x*t=x := by
    rw [Rat.mul_comm t⁻¹,Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt t0),Rat.mul_one]
  exact ⟨Rat.le_of_mul_le_mul_right (by rwa [id]) t0,
    Rat.le_of_mul_le_mul_right (by rwa [id]) t0⟩

theorem entry (k0 : 0<κ) (b1 : b≤1) (gap : κ+5*e≤b)
    (mass : Box (t-1) (2*e)) (m0 : 0≤M) (u : x≤M) :
    t⁻¹*x≤2*M := by
  have l := mass.1
  have h : 1≤2*t := by grind
  have t0 : 0<t := by grind
  have c := Rat.mul_le_mul_of_nonneg_right h m0
  apply Rat.le_of_mul_le_mul_right _ t0
  rw [Rat.mul_comm t⁻¹,Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt t0),Rat.mul_one]
  grind

theorem range_of_box {z : Rat} (r : b≤z ∧ z≤2-b) (p : Box (x-z) e) :
    b-e≤x ∧ x≤2-b+e := by
  obtain ⟨a,d⟩ := r
  obtain ⟨l,u⟩ := p
  grind

end BHPT.AtomPrep.PinMerge.PinFill
