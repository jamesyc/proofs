module
public import BHPT.PathChestApprox

@[expose] public section

/-! Arithmetical guarantees for a draw. We do not condition on its
cardinality: the realized size is used for all three classes. -/

namespace BHPT.PathCase.Engine
variable {a n u : Nat}

def toll (n : Nat) := (n.log2:Rat)⁻¹

theorem inv_less {x y : Rat} (hx : 0 < x) (e : x ≤ y) : y⁻¹ ≤ x⁻¹ := by
  have hy : 0 < y := by grind
  apply Rat.le_of_mul_le_mul_left _ hx
  have t := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt (Rat.inv_pos.mpr hy))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hx)]
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt hy)] at t
  exact t

theorem toll_limit {m : Nat} (mp : 0 < m) (k : m ≤ n.log2) :
    0 < toll n ∧ toll n ≤ (m:Rat)⁻¹ := by
  have x := Rat.natCast_pos.mpr mp
  have y := Rat.natCast_le_natCast.mpr k
  exact ⟨Rat.inv_pos.mpr (by grind), inv_less x y⟩

theorem resolution_eq (a n : Nat) :
    (resolution a n : Rat) = 8*(a:Rat)*((n.log2:Rat)*(n.log2:Rat)) := by
  simp only [resolution,Rat.natCast_mul,Rat.natCast_ofNat]

theorem small_step (ha : 1 ≤ a) (big : shrinkCut a ≤ n) :
    2*(a:Rat)*stepError a n ≤ 1 := by
  have k : 1 ≤ n.log2 := Nat.le_trans (by decide) (dyadic_index ha big).2.1
  have u := Nat.mul_le_mul k k
  have h : 2*a ≤ resolution a n := by
    rw [resolution]
    exact Nat.le_trans (show 2*a ≤ 8*a by omega)
      (Nat.le_mul_of_pos_right _ (show 0 < n.log2*n.log2 from u))
  have v := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at v
  have p := Rat.natCast_pos.mpr (positive_resolution ha big)
  have e := Rat.mul_le_mul_of_nonneg_right v (Rat.le_of_lt (Rat.inv_pos.mpr p))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt p)] at e
  exact e

theorem sample_size (ha : 1 ≤ a) (big : shrinkCut a ≤ n)
    (e : Near u ((a:Rat)⁻¹*n) (stepError a n*n)) :
    n ≤ 2*a*u ∧ a*u ≤ 2*n := by
  have p := Rat.natCast_pos.mpr (show 0 < a from ha)
  have z := e.scale (Rat.le_of_lt p)
  have t := Rat.mul_le_mul_of_nonneg_right (small_step ha big)
    (Rat.natCast_nonneg (a:=n))
  have c := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  rw [← Rat.mul_assoc,c,Rat.one_mul] at z
  rcases z with ⟨j,k⟩
  constructor <;> apply Rat.natCast_le_natCast.mp <;>
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] <;> grind

theorem halves (ha : 4 ≤ a) (h : a*u ≤ 2*n) : 2*u ≤ n := by
  have q := Nat.mul_le_mul_right u ha
  omega

theorem strict_toll (up : 0 < u) (h : 2*u ≤ n) :
    u.log2 + 1 ≤ n.log2 := by
  have y := Nat.log2_self_le (show 2*u ≠ 0 by omega)
  rw [Nat.log2_two_mul (by omega)] at y
  exact (Nat.le_log2 (n:=n) (by omega)).mpr (Nat.le_trans y h)

theorem inv_drop {l j : Rat} (lp : 0 < l) (jp : 0 < j) (h : j+1 ≤ l) :
    1 ≤ (j⁻¹-l⁻¹)*(l*l) := by
  have jl : j ≤ l := by grind
  have a := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt lp)
  have e := Rat.inv_mul_cancel _ (Rat.ne_of_gt lp)
  apply Rat.le_of_mul_le_mul_left _ jp
  have d := Rat.mul_inv_cancel _ (Rat.ne_of_gt jp)
  calc
    j*1 ≤ l*l-j*l := by grind
    _ = (j*j⁻¹)*(l*l)-j*(l⁻¹*l)*l := by rw [d,e];grind
    _ = j*((j⁻¹-l⁻¹)*(l*l)) := by grind

theorem toll_shift (ha : 1 ≤ a) (big : shrinkCut a ≤ n) (up : 1 ≤ u.log2)
    (lo : n ≤ 2*a*u) (hi : 2*u ≤ n) :
    3*(stepError a n*n) ≤ (toll u-toll n)*u := by
  let l : Rat := n.log2
  let j : Rat := u.log2
  have up' : 0 < u := Nat.lt_of_lt_of_le up (Nat.log2_le_self u)
  have s := Rat.natCast_le_natCast.mpr (strict_toll up' hi)
  rw [Rat.natCast_add,Rat.natCast_ofNat] at s
  have lp : 0 < l := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 1024)
    (dyadic_index ha big).2.1)
  have jp : 0 < j := Rat.natCast_pos.mpr up
  have diff := inv_drop lp jp s
  have w := Rat.natCast_le_natCast.mpr lo
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at w
  have pos := Rat.natCast_pos.mpr (positive_resolution ha big)
  have neq := Rat.ne_of_gt pos
  have z := Rat.inv_mul_cancel _ neq
  have nonneg := Rat.le_of_lt (Rat.natCast_pos.mpr (show 0 < a from ha))
  have u0 := Rat.natCast_nonneg (a:=u)
  have r := Rat.mul_le_mul_of_nonneg_left diff (Rat.mul_nonneg nonneg u0)
  have k := Rat.mul_nonneg nonneg u0
  change 3*((resolution a n:Rat)⁻¹*n) ≤ (j⁻¹-l⁻¹)*u
  apply Rat.le_of_mul_le_mul_right _ pos
  calc
    _ = 3*(n:Rat)*((resolution a n:Rat)⁻¹*resolution a n) := by grind
    _ ≤ 8*((a:Rat)*u)*((j⁻¹-l⁻¹)*(l*l)) := by rw [z];grind
    _ = _ := by rw [resolution_eq];unfold l;grind

end BHPT.PathCase.Engine
