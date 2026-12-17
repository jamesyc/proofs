module
public import BHPT.PathChestWeave

@[expose] public section

/-! Signed transport on the actual allowed edges. All three-walks
are used symmetrically, with no appeal to a matching or LP theorem. -/

namespace BHPT.PathCase.Engine.Linear
variable {α β : Type} {L : List α} {M : List β} {k e : Rat}
  {G : α → β → Bool} {r : α → Rat} {c : β → Rat}

def walk3 (G : α → β → Bool) (x : α) (y : β) (p : α × β) :=
  G x p.2 && (G p.1 y && G p.1 p.2)

def Wide (L : List α) (M : List β) (G : α → β → Bool) (k : Rat) :=
  ∀ x ∈ L, ∀ y ∈ M, mass L * mass M ≤ k * capacity (grid L M) (walk3 G x y)

structure Solution (L : List α) (M : List β) (G : α → β → Bool)
    (r : α → Rat) (c : β → Rat) (e : Rat) (W : α → β → Rat) : Prop where
  margins : Margins L M r c W
  edges : ∀ x ∈ L, ∀ y ∈ M, G x y ≠ true → W x y = 0
  small : ∀ x ∈ L, ∀ y ∈ M, Small e (W x y)

theorem solve_rectangle (l : 0 < mass L) (m : 0 < mass M)
    (k0 : 0 ≤ k) (wide : Wide L M G k) (d : Demand L M r c e) :
    ∃ W, Solution L M G r c (9*e*k) W := by
  let f := baseFlow L M r c
  let a := fun x y => mix (grid L M) (walk3 G x y)
  let S : Allocation α β := fun x y u v => f x y * a x y (u,v)
  have q (x) (hx : x ∈ L) (y) (hy : y ∈ M) :
      Blend (grid L M) (walk3 G x y) k (a x y) :=
    rich_blend (by rw [grid_mass];exact Rat.mul_pos l m) k0
      (by rw [grid_mass];exact wide x hx y hy)
  refine ⟨weave L M S,weave_margins (baseFlow.margins d l m) S ?_,
    weave_legal G S ?_,?_⟩
  · intro x hx y hy
    have h := (q x hx y hy).mean (f x y)
    rw [total_grid] at h
    exact h
  · intro x hx y hy u hu v hv nz
    have w : walk3 G x y (u,v) = true := by
      apply Classical.byContradiction; intro off
      have van := (q x hx y hy).fits (u,v) (grid_mem.mpr ⟨hu,hv⟩) off
      apply nz
      unfold S;rw [van,Rat.mul_zero]
    simpa only [walk3,Bool.and_eq_true_iff] using w
  · rw [show 9*e*k = 3*(3*e*k) by grind]
    apply weave_small l m S
    intro x hx y hy u hu v hv
    exact (q x hx y hy).on_box u hu v hv (baseFlow.bound d l m x hx y hy)

/-- A simple deterministic sufficient condition for the walk
hypothesis. Row/column coincidences are allowed in the walk, so
the common-neighbour estimate may count its entire support. -/
theorem wide_from_common (L : List α) (M : List β)
    (G : α → β → Bool) (u v : Rat) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (deg : ∀ y ∈ M, mass L ≤ u * capacity L (fun x => G x y))
    (meet : ∀ x ∈ L, ∀ z ∈ L, mass M ≤ v * capacity M (fun y => G x y && G z y)) :
    Wide L M G (u*v) := by
  intro x hx y hy
  rw [mix_grid]
  have entry (z) (hz : z ∈ L) :
      Coins.indicator (G z y) * mass M ≤
        v * capacity M (fun b => walk3 G x y (z,b)) := by
    cases h : G z y
    · have nn : 0 ≤ capacity M (fun b => walk3 G x y (z,b)) := mass0 _
      simpa only [Coins.indicator,Bool.false_eq_true,ite_false,Rat.zero_mul] using
        Rat.mul_nonneg v0 nn
    · simpa [walk3,h,Coins.indicator] using meet x hx z hz
  have c := total_le entry
  rw [total_mul,←capacity_sum,mul_total] at c
  have n := Rat.mul_le_mul_of_nonneg_right (deg _ hy) (mass0 M)
  rw [Rat.mul_assoc] at n ⊢
  exact Rat.le_trans n (Rat.mul_le_mul_of_nonneg_left c u0)

end BHPT.PathCase.Engine.Linear
