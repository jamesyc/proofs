module
public import BHPT.PathChestApex

@[expose] public section

/-! Exact fibres and bounds for the resulting cone. In particular,
we do not require an apex at coinciding labels from different
roles unless the corresponding four-cycle actually exists. -/
namespace BHPT.PathCase.Engine.Linear
variable {α β γ : Type} {L : List α} {M : List β} {N : List γ}
  {G : α → β → Bool} {A : α → γ → Bool} {B : β → γ → Bool} {u e : Rat}
  {D : Allocation α β}

namespace Peaks
variable (q : Peaks L M N G A B u) (p : Squares L M G e D)
include q p

theorem fibre (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M) :
    total N (membrane L M N A B D x y) = shadow L M D x y := by
  unfold membrane
  simp only [shadow,faces_corner]
  rw [turn N L M (fun z a b => corner D x y a b * apex N A B x y a b z)]
  apply total_eq
  intro a ha
  apply total_eq
  intro b hb
  by_cases h : Square G x y a b
  · exact (q.available x hx y hy a ha b hb h).mean _
  · rw [p.corner_zero x hx y hy a ha b hb h]
    exact total_zero fun _ _ => Rat.zero_mul _

theorem size (u0 : 0 ≤ u) (lp : 0 < mass L) (mp : 0 < mass M)
    (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M) (z : γ) (hz : z ∈ N) :
    Small (4*e*u) (mass N * membrane L M N A B D x y z) := by
  simp only [membrane,shadow,faces_corner,←mul_total]
  apply small_box lp mp
  intro a ha b hb
  have k := p.corner_bound x hx y hy a ha b hb
  rw [scale_permute (mass L*mass M) (mass N),
    ←Rat.mul_assoc (mass L*mass M)]
  by_cases h : Square G x y a b
  · exact (q.available x hx y hy a ha b hb h).bound z hz k
  · have zc := p.corner_zero x hx y hy a ha b hb h
    rw [zc,Rat.mul_zero,Rat.zero_mul,Rat.mul_zero]
    have ec := k.hi
    rw [zc,Rat.mul_zero] at ec
    exact Small.zero (Rat.mul_nonneg ec u0)

theorem fits (x : α) (hx : x ∈ L) (y : β) (hy : y ∈ M)
    (z : γ) (hz : z ∈ N) (bad : ¬(G x y ∧ A x z ∧ B y z)) :
    membrane L M N A B D x y z = 0 := by
  apply total_zero
  intro a ha
  apply total_zero
  intro b hb
  rw [faces_corner]
  by_cases h : Square G x y a b
  · have no : summit A B x y a b z ≠ true := by
      intro h'
      simp only [summit,Bool.and_eq_true_iff] at h'
      exact bad ⟨h.xy,h'.1.1,h'.2.1⟩
    rw [(q.available x hx y hy a ha b hb h).fits z hz no,Rat.mul_zero]
  · rw [p.corner_zero x hx y hy a ha b hb h,Rat.zero_mul]

end Peaks
end BHPT.PathCase.Engine.Linear
