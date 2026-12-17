module
public import BHPT.PathChestSquareDecomp

@[expose] public section

/-! Cone a signed rectangle on a uniformly chosen common neighbour.
The choice law depends on the four *vertices*, not the orientation
of the transfer; hence the projected auxiliary margins vanish. -/
namespace BHPT.PathCase.Engine.Linear
variable {α β γ : Type} {L : List α} {M : List β} {N : List γ}
  {G : α → β → Bool} {A : α → γ → Bool} {B : β → γ → Bool} {u e : Rat}

def summit (A : α → γ → Bool) (B : β → γ → Bool)
    (x : α) (y : β) (a : α) (b : β) (z : γ) :=
  (A x z && A a z) && (B y z && B b z)

def apex (N : List γ) (A : α → γ → Bool) (B : β → γ → Bool)
    (x : α) (y : β) (a : α) (b : β) :=
  mix N (summit A B x y a b)

theorem apex_swap_row (N : List γ) (A : α → γ → Bool) (B : β → γ → Bool)
    (x : α) (y : β) (a : α) (b : β) :
    apex N A B a y x b = apex N A B x y a b := by
  have eq : summit A B a y x b = summit A B x y a b := by
    funext z
    rw [summit,summit,Bool.and_comm (A a z)]
  rw [apex,apex,eq]

theorem apex_swap_col (N : List γ) (A : α → γ → Bool) (B : β → γ → Bool)
    (x : α) (y : β) (a : α) (b : β) :
    apex N A B x b a y = apex N A B x y a b := by
  have eq : summit A B x b a y = summit A B x y a b := by
    funext z
    rw [summit,summit,Bool.and_comm (B b z)]
  rw [apex,apex,eq]

def faces (N : List γ) (A : α → γ → Bool) (B : β → γ → Bool)
    (D : Allocation α β) (z : γ) : Allocation α β :=
  fun x y a b => D x y a b * apex N A B x y a b z

theorem faces_corner (N : List γ) (A : α → γ → Bool) (B : β → γ → Bool)
    (D : Allocation α β) (z : γ) (x : α) (y : β) (a : α) (b : β) :
    corner (faces N A B D z) x y a b = corner D x y a b * apex N A B x y a b z := by
  simp only [corner,wedge,faces]
  rw [apex_swap_col N A B x y a b,apex_swap_col N A B a y x b,
    apex_swap_row N A B x y a b]
  grind

structure Peaks (L : List α) (M : List β) (N : List γ)
    (G : α → β → Bool) (A : α → γ → Bool) (B : β → γ → Bool) (u : Rat) : Prop where
  available : ∀ x ∈ L, ∀ y ∈ M, ∀ a ∈ L, ∀ b ∈ M, Square G x y a b →
    Blend N (summit A B x y a b) u (apex N A B x y a b)

def membrane (L : List α) (M : List β) (N : List γ)
    (A : α → γ → Bool) (B : β → γ → Bool)
    (D : Allocation α β) (x : α) (y : β) (z : γ) :=
  shadow L M (faces N A B D z) x y

theorem other_faces (L : List α) (M : List β) (N : List γ)
    (A : α → γ → Bool) (B : β → γ → Bool)
    (D : Allocation α β) (z : γ) :
    Margins L M (fun _ => 0) (fun _ => 0)
      (fun x y => membrane L M N A B D x y z) :=
  swaps_zero .. 

end BHPT.PathCase.Engine.Linear
