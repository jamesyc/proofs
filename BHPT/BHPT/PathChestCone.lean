module
public import BHPT.PathChestMembrane

@[expose] public section

/-! A bounded, supported right inverse to one of the three
triangle projections, with both other projections zero. -/
namespace BHPT.PathCase.Engine.Linear
variable {α β γ : Type} {L : List α} {M : List β} {N : List γ}
  {G : α → β → Bool} {A : α → γ → Bool} {B : β → γ → Bool} {u e : Rat}
  {R : α → β → Rat}

structure Cone (L : List α) (M : List β) (N : List γ)
    (G : α → β → Bool) (A : α → γ → Bool) (B : β → γ → Bool)
    (R : α → β → Rat) (e : Rat) (J : α → β → γ → Rat) : Prop where
  project : ∀ x ∈ L, ∀ y ∈ M, total N (J x y) = R x y
  clear : ∀ z ∈ N, Margins L M (fun _ => 0) (fun _ => 0) (fun x y => J x y z)
  bound : ∀ x ∈ L, ∀ y ∈ M, ∀ z ∈ N, Small e (mass N * J x y z)
  fits : ∀ x ∈ L, ∀ y ∈ M, ∀ z ∈ N, ¬(G x y ∧ A x z ∧ B y z) → J x y z = 0

def coneRate (e u : Rat) := 4*squareRate e u*u

theorem cone_solution (u0 : 0 ≤ u)
    (h : Joint L M G u) (q : Peaks L M N G A B u) (r : Kernel L M G e R) :
    ∃ J, Cone L M N G A B R (coneRate e u) J := by
  have s := h.decompose r
  refine ⟨membrane L M N A B (fourCycles L M G R), ?_,fun z _ =>
    other_faces L M N A B (fourCycles L M G R) z,
    q.size s u0 h.left h.right,q.fits s⟩
  intro x hx y hy
  rw [q.fibre s x hx y hy,h.recover r x hx y hy]

end BHPT.PathCase.Engine.Linear
