module
public import BHPT.PathChestLogSize

@[expose] public section

/-! One simultaneous sample. The linear-width budget of the coin
table remains uniform; the shrinking tolerance is paid by the
actual local order, *not* by a union over all future stages. -/
namespace BHPT.PathCase.Engine
open Coins Nibble TerminalMoments

theorem scale_budget {n m : Nat} (n0 : 0 < n)
    (low : 4*m ≤ n) (high : 8*m*m ≤ n) :
    (m:Rat)*(2*(n:Rat)⁻¹) ≤ 1/2 ∧ 2*(m:Rat)*m*(2*(n:Rat)⁻¹) ≤ 1/2 := by
  have h : 4*(m:Rat) ≤ n := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr low
  have k : 8*(m:Rat)*m ≤ n := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr high
  have p : 0 < (n:Rat) := Rat.natCast_pos.mpr n0
  have e := Rat.inv_mul_cancel _ (Rat.ne_of_gt p)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.mul_assoc (m:Rat),Rat.mul_assoc (2:Rat),e,Rat.mul_one]
    grind
  · apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.mul_assoc (2*(m:Rat)*m),Rat.mul_assoc (2:Rat) (n:Rat)⁻¹,e,Rat.mul_one]
    grind

theorem sample_log {α ι : Type} [DecidableEq α] {a n : Nat}
    (ha : 1 ≤ a) (big : shrinkCut a ≤ n)
    (L : List α) (p : α → Rat) (T : List ι) (f : ι → (α → Bool) → Rat)
    (nd : L.Nodup) (law : ∀ x ∈ L, 0 ≤ p x ∧ p x ≤ 1) (size : T.length ≤ n^20)
    (bound : ∀ t ∈ T, Nonempty (ExposureBound L p ((n:Rat)⁻¹) 2 (f t))) :
    ∃ ω ∈ outcomes L, ∀ t ∈ T, -stepError a n < f t ω - expectation p L (f t) ∧
      f t ω - expectation p L (f t) < stepError a n := by
  have q := (dyadic_index ha big).2.2
  have n2 : 2 ≤ n := by omega
  let z := stepError a n
  have zp : 0 < z := err_pos ha big
  let r := dyadicScale n 20 z zp
  have budget : r.scale*(2*(n:Rat)⁻¹) ≤ 1/2 ∧
      2*r.scale*r.scale*(2*(n:Rat)⁻¹) ≤ 1/2 := by
    have s : r.scale = ((dyadicOrder n 20 * resolution a n:Nat):Rat) := by
      dsimp only [r,dyadicScale,z,stepError]
      rw [Rat.div_def,Rat.inv_inv,Rat.natCast_mul]
    rw [s]
    exact scale_budget (by omega) (clock_size ha big).1 (clock_size ha big).2
  apply sample_of_scale_budget (A := 2) (K := 20) zp n2 budget L p T f nd law size
  intro t ht
  obtain ⟨W⟩ := bound t ht
  exact ⟨W.width,W.each,W.square⟩

end BHPT.PathCase.Engine
