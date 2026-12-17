module
public import BHPT.PathChestGallery

@[expose] public section

/-! Signed four-cycle algebra. Ordered corners may repeat;
repetitions simply cancel. The alternating shadow of any
array has zero row and column sums. -/
namespace BHPT.PathCase.Engine.Linear
variable {α β γ : Type}

def wedge (P : Allocation α β) (x : α) (y : β) (a : α) (b : β) :=
  P x y a b - P x b a y

def corner (P : Allocation α β) (x : α) (y : β) (a : α) (b : β) :=
  wedge P x y a b - wedge P a y x b

def direct (L : List α) (M : List β) (P : Allocation α β) (x : α) (y : β) :=
  total L (fun a => total M (fun b => wedge P x y a b))

def moved (L : List α) (M : List β) (P : Allocation α β) (x : α) (y : β) :=
  total L (fun a => total M (fun b => wedge P a y x b))

def shadow (L : List α) (M : List β) (P : Allocation α β) (x : α) (y : β) :=
  total L (fun a => total M (fun b => corner P x y a b))

theorem shadow_eq (L : List α) (M : List β) (P : Allocation α β) (x : α) (y : β) :
    shadow L M P x y = direct L M P x y - moved L M P x y := by
  simp only [shadow,corner,direct,moved,sub_total]

theorem row_cancel (L : List α) (f : α → α → Rat)
    (anti : ∀ x ∈ L, ∀ y ∈ L, f x y = -f y x) :
    total L (fun x => total L (f x)) = 0 := by
  let u := total L (fun x => total L (f x))
  have e : u + u = 0 := by
    unfold u
    conv => rhs; rw [← show total L (fun _ => (0:Rat)) = 0 from
      total_zero (fun _ _ => rfl)]
    conv => lhs; rhs; rw [swap_total]
    rw [←add_total]
    apply total_eq
    intro x hx
    rw [←add_total]
    apply total_zero
    intro y hy
    rw [anti x hx y hy]; grind
  have n : u = 0 := by grind
  exact n

theorem corner_swap1 (P : Allocation α β) (x : α) (y : β) (a : α) (b : β) :
    corner P x y a b = -corner P a y x b := by unfold corner;grind

theorem corner_swap2 (P : Allocation α β) (x : α) (y : β) (a : α) (b : β) :
    corner P x y a b = -corner P x b a y := by unfold corner wedge;grind

theorem moves_zero (L : List α) (M : List β) (P : Allocation α β) (x : α) :
    total M (moved L M P x) = 0 := by
  unfold moved
  rw [swap_total M L (fun y a => total M (fun b => wedge P a y x b))]
  apply total_zero
  intro a _
  apply row_cancel M (fun y b => wedge P a y x b)
  intro y _ b _
  unfold wedge;grind

theorem moves_same (L : List α) (M : List β) (P : Allocation α β) (y : β) :
    total L (fun x => moved L M P x y) = total L (fun x => direct L M P x y) :=
  swap_total L L (fun x a => total M (fun b => wedge P a y x b))

theorem swaps_zero (L : List α) (M : List β) (P : Allocation α β) :
    Margins L M (fun _ => 0) (fun _ => 0) (shadow L M P) := by
  constructor
  · intro x _
    unfold shadow
    rw [swap_total M L (fun y a => total M (fun b => corner P x y a b))]
    apply total_zero
    intro a _
    exact row_cancel M (fun y b => corner P x y a b) (fun _ _ _ _ => corner_swap2 ..)
  · intro y _
    simp only [shadow_eq,sub_total,moves_same,Rat.sub_self]

end BHPT.PathCase.Engine.Linear
