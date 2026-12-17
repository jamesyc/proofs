module
public import BHPT.PathChestRows

@[expose] public section

/-! Bounds on signed rational exchanges. Keeping the size
on the left avoids manufacturing positive denominators at
empty intermediate rows. -/
namespace BHPT.PathCase.Engine.Linear

structure Small (e x : Rat) : Prop where
  lo : -e ≤ x
  hi : x ≤ e

variable {α β : Type} {e d x y r u v : Rat}
theorem Small.zero (he : 0 ≤ e) : Small e 0 := by constructor <;> grind
theorem Small.absorb (h : Small e x) (d' : e ≤ d) : Small d x := by
  rcases h with ⟨l,k⟩;constructor <;> grind
theorem Small.of_pos (h0 : 0 ≤ x) (h : x ≤ e) : Small e x := by
  constructor <;> grind
theorem Small.add (h : Small e x) (k : Small d y) : Small (e+d) (x+y) := by
  rcases h with ⟨l,r⟩;rcases k with ⟨a,b⟩;constructor <;> grind
theorem Small.sub (h : Small e x) (k : Small d y) : Small (e+d) (x-y) := by
  rcases h with ⟨l,r⟩;rcases k with ⟨a,b⟩;constructor <;> grind
theorem Small.neg (h : Small e x) : Small e (-x) := by
  rcases h with ⟨l,r⟩;constructor <;> grind

theorem Small.scale (h : Small e x) (p : 0 ≤ r) : Small (r*e) (r*x) := by
  have l := Rat.mul_le_mul_of_nonneg_left h.lo p
  rw [Rat.mul_neg] at l
  exact ⟨l,Rat.mul_le_mul_of_nonneg_left h.hi p⟩

theorem Small.cancel (h : Small (r*e) (r*x)) (p : 0 < r) : Small e x := by
  have l := h.lo
  rw [←Rat.mul_neg] at l
  exact ⟨Rat.le_of_mul_le_mul_left l p,Rat.le_of_mul_le_mul_left h.hi p⟩

theorem Small.divide (h : Small (r*e) x) (p : 0 < r) : Small e (x/r) := by
  apply Small.cancel (r:=r) _ p
  rw [Rat.mul_comm r (x/r),Rat.div_mul_cancel (Rat.ne_of_gt p)]
  exact h

theorem Small.weigh (h : Small e x) (p : 0 ≤ y) (q : y ≤ d) :
    Small (e*d) (x*y) := by
  rw [Rat.mul_comm x y]
  have h0 : 0 ≤ e := by have hl := h.lo;have hr := h.hi;grind
  apply (h.scale p).absorb
  rw [Rat.mul_comm y e];exact Rat.mul_le_mul_of_nonneg_left q h0

theorem total_small {L : List α} {f : α → Rat} (h : ∀ x ∈ L, Small e (f x)) :
    Small (mass L*e) (total L f) := by
  have l := total_floor (fun x hx => (h x hx).lo)
  rw [Rat.mul_neg] at l
  exact ⟨l,total_bound (fun x hx => (h x hx).hi)⟩

theorem small_average {L : List α} {f : α → Rat} (lp : 0 < mass L)
    (h : ∀ x ∈ L, Small e (mass L*f x)) : Small e (total L f) := by
  apply Small.cancel _ lp
  rw [←mul_total]
  exact total_small h

theorem small_box {L : List α} {M : List β} {f : α → β → Rat}
    (lp : 0 < mass L) (mp : 0 < mass M)
    (h : ∀ x ∈ L, ∀ y ∈ M, Small e (mass L*mass M*f x y)) :
    Small e (total L (fun x => total M (f x))) := by
  apply small_average lp
  intro x hx
  rw [←mul_total]
  apply small_average mp
  intro y hy
  rw [←Rat.mul_assoc,Rat.mul_comm (mass M)]; exact h x hx y hy

theorem scale_permute (a b c : Rat) : a*(b*c) = b*(a*c) := by grind

theorem small_factor (h : Small e (u*x)) (v0 : 0 ≤ v) (p : 0 ≤ y)
    (q : v*y ≤ d) : Small (e*d) (u*v*(x*y)) := by
  rw [show u*v*(x*y) = u*x*(v*y) by grind]
  exact h.weigh (Rat.mul_nonneg v0 p) q

theorem anchored (L : List α) (p : 0 < mass L) (x : Rat) :
    mass L*(x/mass L) = x := by
  rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt p)]

theorem mass_inv (L : List α) (p : 0 < mass L) :
    mass L*(mass L)⁻¹ = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)

end BHPT.PathCase.Engine.Linear
