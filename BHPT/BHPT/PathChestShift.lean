module
public import BHPT.PathChestQuotas

@[expose] public section

/-! Adding a small signed correction to a constant rate on
real edges, rather than exposing some arbitrary reserve first. -/
namespace BHPT.PathCase.Engine.Linear
open Coins
variable {α β : Type} {X : List α} {Y : List β} {r : α → Rat} {c : β → Rat}
  {G : α → β → Bool} {p d u ρ : Rat}

def rowMass (G : α → β → Bool) (Y : List β) (x : α) :=
  total Y (fun y => indicator (G x y))
def colMass (G : α → β → Bool) (X : List α) (y : β) :=
  total X (fun x => indicator (G x y))

def rowDefect (G : α → β → Bool) (Y : List β) (ρ : Rat)
    (r : α → Rat) (x : α) := r x-ρ*rowMass G Y x
def colDefect (G : α → β → Bool) (X : List α) (ρ : Rat)
    (c : β → Rat) (y : β) := c y-ρ*colMass G X y

theorem mass_equal (G : α → β → Bool) (X : List α) (Y : List β) :
    total X (rowMass G Y) = total Y (colMass G X) :=
  swap_total X Y (fun x y => indicator (G x y))

theorem same_difference (eq : total X r = total Y c) (ρ : Rat) (G : α → β → Bool) :
    total X (rowDefect G Y ρ r) = total Y (colDefect G X ρ c) := by
  unfold rowDefect colDefect
  rw [sub_total,sub_total,mul_total,mul_total,mass_equal,eq]

theorem drift_bound {q z w : Rat} (r0 : 0 ≤ ρ ∧ ρ ≤ 1)
    (a : Small (d*w) (z-p*w)) (h : Small (3*d*w) (q-ρ*(p*w))) :
    Small (w*(4*d)) (q-ρ*z) := by
  have e := a.weigh r0.1 r0.2
  have sum := h.sub e
  rw [show 3*d*w+d*w*1=w*(4*d) by grind,
    show q-ρ*(p*w)-(z-p*w)*ρ=q-ρ*z by grind] at sum
  exact sum

structure Offset (X : List α) (Y : List β) (G : α → β → Bool)
    (r : α → Rat) (c : β → Rat) (ρ e : Rat) (W : α → β → Rat) : Prop where
  margins : Margins X Y r c W
  legal : ∀ x ∈ X, ∀ y ∈ Y, G x y ≠ true → W x y = 0
  band : ∀ x ∈ X, ∀ y ∈ Y, Small e (W x y - ρ*indicator (G x y))

theorem offset_exists (xp : 0 < mass X) (yp : 0 < mass Y)
    (u0 : 0 ≤ u) (reach : Wide X Y G u) (rate : 0 ≤ ρ ∧ ρ ≤ 1)
    (eq : total X r = total Y c)
    (degreeX : ∀ x ∈ X, Small (d*mass Y) (rowMass G Y x-p*mass Y))
    (degreeY : ∀ y ∈ Y, Small (d*mass X) (colMass G X y-p*mass X))
    (row : ∀ x ∈ X, Small (3*d*mass Y) (r x-ρ*(p*mass Y)))
    (col : ∀ y ∈ Y, Small (3*d*mass X) (c y-ρ*(p*mass X))) :
    ∃ W, Offset X Y G r c ρ (36*d*u) W := by
  have h : Demand X Y (rowDefect G Y ρ r) (colDefect G X ρ c) (4*d) :=
    ⟨same_difference eq ρ G,fun x hx => drift_bound rate (degreeX x hx) (row x hx),
      fun y hy => drift_bound rate (degreeY y hy) (col y hy)⟩
  obtain ⟨f,g⟩ := solve_rectangle xp yp u0 reach h
  let W := fun x y => f x y + ρ*indicator (G x y)
  refine ⟨W,⟨?_,?_⟩,?_,?_⟩
  · intro x hx
    unfold W
    rw [add_total,mul_total,g.margins.rows _ hx]
    unfold rowDefect rowMass
    grind
  · intro y hy
    unfold W
    rw [add_total,mul_total,g.margins.cols _ hy]
    unfold colDefect colMass
    grind
  · intro x hx y hy no
    simp [W,g.edges x hx y hy no,no,indicator,Rat.zero_add]
  · intro x hx y hy
    rw [show W x y-ρ*indicator (G x y) = f x y by unfold W;grind,
      show 36*d*u = 9*(4*d)*u by grind]
    exact g.small x hx y hy

end BHPT.PathCase.Engine.Linear
