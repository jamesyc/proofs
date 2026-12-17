module
public import BHPT.PathChestStart

@[expose] public section

/-! Signed finite matrix bookkeeping, over the core rationals.
All sums are over the actual finite index lists. No completeness
of an ordered field or infinite limiting argument is needed. -/
namespace BHPT.PathCase.Engine.Linear
open Coins Nibble

variable {α β γ : Type}
def mass (L : List α) := (L.length:Rat)
def total (L : List α) (f : α → Rat) := (L.map f).sum

theorem mass0 (L : List α) : 0 ≤ mass L := Rat.natCast_nonneg
theorem mass_pos {L : List α} (h : 0 < L.length) : 0 < mass L :=
  Rat.natCast_pos.mpr h

theorem total_eq {S : List α} {f g : α → Rat} (h : ∀ x ∈ S, f x = g x) :
    total S f = total S g :=
  congrArg List.sum (List.map_congr_left h)

theorem total_le {S : List α} {f g : α → Rat} (h : ∀ x ∈ S, f x ≤ g x) :
    total S f ≤ total S g := rat_sum_map_le _ _ _ h

theorem constant (S : List α) (r : Rat) : total S (fun _ => r) = mass S*r :=
  rat_sum_const S r

theorem total_zero {S : List α} {f : α → Rat} (h : ∀ x ∈ S, f x = 0) :
    total S f = 0 :=
  (total_eq (g:=fun _ => 0) h).trans ((constant S 0).trans (Rat.mul_zero _))

theorem total_bound {S : List α} {f : α → Rat} {r : Rat} (h : ∀ x ∈ S, f x ≤ r) :
    total S f ≤ mass S*r := by
  rw [←constant];exact total_le h

theorem total_floor {S : List α} {f : α → Rat} {r : Rat} (h : ∀ x ∈ S, r ≤ f x) :
    mass S*r ≤ total S f := by
  rw [←constant];exact total_le h

theorem total_nonneg {S : List α} {f : α → Rat} (h : ∀ x ∈ S, 0 ≤ f x) :
    0 ≤ total S f := sum_nonneg _ _ h

theorem add_total (L : List α) (f g : α → Rat) :
    total L (fun x => f x+g x) = total L f + total L g :=
  rat_sum_map_add _ _ _

theorem sub_total (L : List α) (f g : α → Rat) :
    total L (fun x => f x-g x) = total L f - total L g :=
  rat_sum_map_sub _ _ _

theorem mul_total (L : List α) (r : Rat) (f : α → Rat) :
    total L (fun x => r*f x) = r * total L f :=
  rat_sum_map_scale _ _ _

theorem total_mul (L : List α) (f : α → Rat) (r : Rat) :
    total L (fun x => f x*r) = total L f*r := by
  rw [Rat.mul_comm (total L f),←mul_total]
  exact total_eq fun _ _ => Rat.mul_comm .. 

theorem total_div (L : List α) (f : α → Rat) (r : Rat) :
    total L (fun x => f x/r) = total L f/r := by
  simp only [Rat.div_def,total_mul]

theorem swap_total (L : List α) (M : List β) (f : α → β → Rat) :
    total L (fun x => total M (f x)) = total M (fun y => total L (fun x => f x y)) :=
  rat_sum_map_swap _ _ _

theorem turn (L : List α) (M : List β) (N : List γ)
    (f : α → β → γ → Rat) :
    total L (fun x => total M (fun y => total N (fun z => f x y z))) =
      total M (fun y => total N (fun z => total L (fun x => f x y z))) := by
  rw [swap_total L M (fun x y => total N (fun z => f x y z))]
  exact total_eq fun y _ => swap_total L N (fun x z => f x y z)

theorem sum_indicator (L : List α) (P : α → Bool) :
    total L (fun x => indicator (P x)) = mass (L.filter P) := by
  unfold total mass;rw [sum_events,List.countP_eq_length_filter]

theorem total_filter (L : List α) (P : α → Bool) (f : α → Rat) :
    total (L.filter P) f = total L (fun x => if P x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    unfold total at ih ⊢
    rw [List.filter_cons]
    cases h : P x <;> simp [h,ih,Rat.zero_add]

theorem total_grid (L : List α) (M : List β) (f : α × β → Rat) :
    total (grid L M) f = total L (fun x => total M (fun y => f (x,y))) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    change total (M.map (x,·) ++ grid L M) f = _
    unfold total at ih ⊢
    rw [List.map_append,List.map_map,List.sum_append,List.map_cons,List.sum_cons,ih]
    rfl

theorem grid_mass (L : List α) (M : List β) :
    mass (grid L M) = mass L * mass M := by
  unfold mass;rw [grid_size,Rat.natCast_mul]

end BHPT.PathCase.Engine.Linear
