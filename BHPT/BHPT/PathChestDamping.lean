module
public import BHPT.PathChestCoverTransfer

@[expose] public section

/-! On all but the first layer the current outer degree tolerance can
exceed the vacancy density.  The *defect* of the constant price still
has size at most density times tolerance, because the inner degree
tests are on an untouched, more accurate part of the graph. -/
namespace BHPT.PathCase.Engine.Linear
open Coins
variable {α β : Type} {X : List α} {Y : List β} {r : α → Rat} {c : β → Rat}
  {G : α → β → Bool} {p d u ρ : Rat}

theorem scaled_drift {q z w : Rat} (r0 : 0 ≤ ρ)
    (a : Small (d*w) (z-p*w)) (h : Small (3*(ρ*d)*w) (q-ρ*(p*w))) :
    Small (w*(4*(ρ*d))) (q-ρ*z) := by
  have sum := h.sub (a.scale r0)
  rw [show 3*(ρ*d)*w+ρ*(d*w)=w*(4*(ρ*d)) by grind,
    show q-ρ*(p*w)-ρ*(z-p*w)=q-ρ*z by grind] at sum
  exact sum

theorem scaled_offset (xp : 0 < mass X) (yp : 0 < mass Y)
    (u0 : 0 ≤ u) (reach : Wide X Y G u) (rate : 0 ≤ ρ ∧ ρ ≤ 1)
    (eq : total X r = total Y c)
    (degreeX : ∀ x ∈ X, Small (d*mass Y) (rowMass G Y x-p*mass Y))
    (degreeY : ∀ y ∈ Y, Small (d*mass X) (colMass G X y-p*mass X))
    (row : ∀ x ∈ X, Small (3*(ρ*d)*mass Y) (r x-ρ*(p*mass Y)))
    (col : ∀ y ∈ Y, Small (3*(ρ*d)*mass X) (c y-ρ*(p*mass X))) :
    ∃ W, Offset X Y G r c ρ (36*(ρ*d)*u) W := by
  have h : Demand X Y (rowDefect G Y ρ r) (colDefect G X ρ c) (4*(ρ*d)) :=
    ⟨same_difference eq ρ G,fun x hx => scaled_drift rate.1 (degreeX x hx) (row x hx),
      fun y hy => scaled_drift rate.1 (degreeY y hy) (col y hy)⟩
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
      show 36*(ρ*d)*u = 9*(4*(ρ*d))*u by grind]
    exact g.small x hx y hy

theorem Offset.absorb {W : α → β → Rat} {h : Rat} (a : Offset X Y G r c ρ d W)
    (le : d ≤ h) : Offset X Y G r c ρ h W :=
  ⟨a.margins,a.legal,fun x hx y hy => (a.band x hx y hy).absorb le⟩

end BHPT.PathCase.Engine.Linear

namespace BHPT.PathCase.Engine.Vacancy
open Linear
variable {b : Nat} {v : Data b} {M : List (Fin b)} {u d : Rat}

structure Precise (v : Data b) (M : List (Fin b)) (u d : Rat) : Prop
    extends Adequate v M u d where
  touched : Regular v.E v.I v.I v.p (v.ρ*d)

namespace Precise
variable (q : Precise v M u d)
include q

theorem innerBudget : 0 ≤ v.ρ*d := Rat.mul_nonneg q.rate.1 q.budget

theorem outer_small (c : Role) (x : Fin b) :
    Small ((v.ρ*d)*mass v.I) (outer v c x - v.ρ*(v.p*mass v.I)) := by
  apply Small.cancel _ q.op
  have eq : mass v.O*(outer v c x-v.ρ*(v.p*mass v.I)) =
      weight v.E v.I c.next - mass v.I*(v.p*mass v.I) := by
    have e : mass v.O*outer v c x = pot v c := anchored _ q.op _
    calc
      _ = mass v.O*outer v c x - mass v.O*(v.ρ*(v.p*mass v.I)) := by grind
      _ = _ := by rw [e,pot];grind
  rw [eq]
  exact (regular_weight q.touched (List.Subset.refl _) c.next).absorb
    (Rat.mul_le_mul_of_nonneg_right q.half (Rat.mul_nonneg q.innerBudget (mass0 _)))

theorem leave_small (c : Role) (x : Fin b) :
    Small ((v.ρ*d)*mass v.O) (leave v c x - v.ρ*(v.p*mass v.O)) := by
  apply Small.cancel _ q.ip
  have eq : mass v.I*(leave v c x-v.ρ*(v.p*mass v.O)) =
      weight v.E v.I c.next.next - mass v.I*(v.p*mass v.I) := by
    have e : mass v.I*leave v c x = pot v c.next := anchored _ q.ip _
    calc
      _ = mass v.I*leave v c x - mass v.I*(v.ρ*(v.p*mass v.O)) := by grind
      _ = _ := by rw [e,pot];grind
  rw [eq]
  exact (regular_weight q.touched (List.Subset.refl _) c.next.next).absorb
    (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left q.half q.innerBudget) (mass0 _))

theorem enter_small (c : Role) (x : Fin b) (hx : x ∈ v.I) :
    Small (3*(v.ρ*d)*mass v.O) (enter v c x - v.ρ*(v.p*mass v.O)) := by
  have h := regular_out q.touched hx c
  have g := regular_in q.touched hx c
  have z := Rat.mul_le_mul_of_nonneg_left q.half q.innerBudget
  have r := (q.leave_small c x).add ((h.absorb z).sub (g.absorb z))
  have eq : enter v c x - v.ρ*(v.p*mass v.O) =
      (leave v c x - v.ρ*(v.p*mass v.O)) +
      ((degreeOut v.E v.I c x - v.p*mass v.I) - (degreeIn v.E v.I c x - v.p*mass v.I)) :=
    by rw [enter];grind
  rw [eq,show 3*(v.ρ*d)*mass v.O = (v.ρ*d)*mass v.O + ((v.ρ*d)*mass v.O + (v.ρ*d)*mass v.O) by grind]
  exact r

end Precise
end BHPT.PathCase.Engine.Vacancy
