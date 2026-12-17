module
public import BHPT.PathChestWedgeRemoval

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

variable {a l u : Rat} {v : Data b} {IO OI : Sheets b} {U : Pages b} {W : Volume b}

variable {Z : ArcStock b}

theorem sum_errors {α : Type} {f g : α → Rat} (M : List α)
    (h : ∀ x ∈ M, Small (f x) (g x)) : Small (total M f) (total M g) := by
  induction M with
  | nil => exact Small.zero Rat.le_refl
  | cons x M ih =>
    have p := (h x (by simp)).add (ih fun y hy => h y (by simp [hy]))
    simpa only [total,List.map_cons,List.sum_cons] using p

theorem spent (S : List (Fin b)) :
    total (List.finRange b) (fun y => total (List.finRange b)
      (fun z => charge S y + charge S z)) ≤ 2*b*mass S := by
  simp only [add_total,constant,mass_all,mul_total]
  have z := lt_scale (charge_bound S) (Rat.natCast_nonneg (a:=b))
  grind only

def reducedCount (R : ArcStock b) (O : List (Fin b)) (C : Chest b j)
    (g : Option (Fin j)) (c : Role) (x : Fin b) :=
  total (List.finRange b) (fun y => total (List.finRange b)
    (fun z => indicator (reduced R O C g c x y z)))

theorem board_error (part : (I++O).Perm (List.finRange b))
    (removed : (Z++R).Perm E) (a0 : 0 ≤ a) (r : a*mass (I++labels Z) ≤ 4*b)
    (C : Chest b j) (g : Option (Fin j)) (c : Role) (x : Fin b) :
    Small (8*b*b) (a*(reducedCount R O C g c x - wedgeCount E C g c x)) := by
  have e := sum_errors (List.finRange b) fun y _ =>
      sum_errors (List.finRange b) fun z _ => erased (C:=C) part removed g c x y z
  simp only [sub_total] at e
  have s := (e.absorb (spent (I++labels Z))).scale a0
  apply s.absorb
  have h := lt_scale r (Rat.natCast_nonneg (a:=b))
  grind only


end BHPT.PathCase.Engine.Measure
