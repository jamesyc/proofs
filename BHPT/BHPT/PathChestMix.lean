module
public import BHPT.PathChestMagnitude

@[expose] public section

/-! Uniform routing on all admissible finite choices, with
individual congestion tracked as a multiple of uniform mass. -/
namespace BHPT.PathCase.Engine.Linear
open Coins
variable {α β : Type} {L : List α} {M : List β} {d : Rat}
  {P : α → Bool} {W : α → Rat}

def capacity (L : List α) (P : α → Bool) := mass (L.filter P)
def mix (L : List α) (P : α → Bool) (a : α) :=
  indicator (P a) * (capacity L P)⁻¹

structure Blend (L : List α) (P : α → Bool) (d : Rat) (W : α → Rat) : Prop where
  unit : total L W = 1
  nonneg : ∀ x ∈ L, 0 ≤ W x
  fits : ∀ x ∈ L, P x ≠ true → W x = 0
  cap : ∀ x ∈ L, mass L*W x ≤ d

theorem rich_blend (lp : 0 < mass L) (dp : 0 ≤ d)
    (enough : mass L ≤ d*capacity L P) :
    Blend L P d (mix L P) := by
  have cp : 0 < capacity L P := by
    apply Rat.lt_of_mul_lt_mul_left _ dp
    rw [Rat.mul_zero]
    grind
  have nz := Rat.ne_of_gt cp
  have inv := Rat.inv_pos.mpr cp
  constructor
  · unfold mix
    rw [total_mul,sum_indicator]
    exact Rat.mul_inv_cancel _ nz
  · intro x _
    unfold mix
    cases P x <;> simp [indicator] <;> grind
  · intro x _ no
    simp [mix,indicator,no]
  · intro x _
    unfold mix
    cases f : P x
    · simpa only [indicator,Bool.false_eq_true,ite_false,Rat.zero_mul,Rat.mul_zero] using dp
    · have e := Rat.mul_le_mul_of_nonneg_right enough (Rat.le_of_lt inv)
      rw [Rat.mul_assoc d,Rat.mul_inv_cancel _ nz,Rat.mul_one] at e
      simpa [indicator] using e

theorem capacity_sum (L : List α) (P : α → Bool) :
    capacity L P = total L (fun x => indicator (P x)) :=
  (sum_indicator L P).symm

theorem mix_grid (L : List α) (M : List β) (P : α × β → Bool) :
    capacity (grid L M) P = total L (fun x => capacity M (fun y => P (x,y))) := by
  rw [capacity_sum,total_grid]
  exact total_eq fun _ _ => (sum_indicator _ _)

theorem Blend.mean (p : Blend L P d W) (r : Rat) :
    total L (fun x => r*W x) = r := by
  rw [mul_total,p.unit,Rat.mul_one]

theorem Blend.weak (p : Blend L P d W) {f : α → Rat}
    (e : ∀ x ∈ L, P x = true → f x = 1) :
    total L (fun x => W x*f x) = 1 := by
  rw [←p.unit]
  apply total_eq
  intro x hx
  by_cases h : P x = true
  · rw [e x hx h,Rat.mul_one]
  · rw [p.fits _ hx h,Rat.zero_mul]

theorem Blend.constant (q : Blend L P d W) (r : Rat) :
    total L (fun x => W x*r) = r := by rw [total_mul,q.unit,Rat.one_mul]

theorem Blend.bound (q : Blend L P d W) (x : α) (hx : x ∈ L)
    {e r : Rat} (h : Small e r) : Small (e*d) (mass L*(r*W x)) := by
  rw [scale_permute]
  exact h.weigh (Rat.mul_nonneg (mass0 L) (q.nonneg _ hx)) (q.cap _ hx)

theorem Blend.on_box {P : α × β → Bool} {W : α × β → Rat}
    (q : Blend (grid L M) P d W) (x : α) (hx : x ∈ L)
    (y : β) (hy : y ∈ M) {e r : Rat} (h : Small e r) :
    Small (e*d) (mass L*mass M*(r*W (x,y))) := by
  rw [←grid_mass]
  exact q.bound _ (grid_mem.mpr ⟨hx,hy⟩) h

end BHPT.PathCase.Engine.Linear
