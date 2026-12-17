module
public import BHPT.PathChestEVariation

@[expose] public section

/-! A bounded word may contain correlated survival tests. This
telescopes the *weights in each fixed panel term*, not the law of
a collection of paths. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Nibble Engine Wire

theorem product_unit_interval {α : Type} (X : List α) {f : α→Rat}
    (unit : ∀ x∈X,0≤f x ∧ f x≤1) :
    0≤(X.map f).prod ∧ (X.map f).prod≤1 := by
  induction X with
  | nil => exact ⟨show (0:Rat)≤1 by decide, Rat.le_refl⟩
  | cons x X ih =>
    obtain ⟨a,b⟩ := unit x (by simp)
    obtain ⟨c,d⟩ := ih (fun _ hx => unit _ (List.mem_cons_of_mem _ hx))
    have m := Rat.mul_le_mul_of_nonneg_right b c
    rw [Rat.one_mul] at m
    exact ⟨Rat.mul_nonneg a c,Rat.le_trans m d⟩

theorem panel_product {α : Type} (X : List α) {f g : α→Rat} {e : Rat}
    (e0 : 0≤e)
    (fit : ∀ x∈X,(0≤f x ∧ f x≤1) ∧ (0≤g x ∧ g x≤1) ∧ Near (f x) (g x) e) :
    Near (X.map f).prod (X.map g).prod ((X.length:Rat)*e) := by
  induction X with
  | nil =>
    rw [List.length_nil,Rat.natCast_ofNat,Rat.zero_mul]
    exact Near.refl _
  | cons x X ih =>
    obtain ⟨⟨a,b⟩,_,ne⟩ := fit x (by simp)
    have tail := fun y h => fit y (List.mem_cons_of_mem _ h)
    obtain ⟨g0,g1⟩ := product_unit_interval X (f:=g) (fun y h => (tail y h).2.1)
    have main := (ih tail).scale a
    have t := ne.scale g0
    rw [Rat.mul_comm _ (f x),Rat.mul_comm _ (g x)] at t
    have lo := Rat.mul_le_mul_of_nonneg_right g1 e0
    have hi := Rat.mul_le_mul_of_nonneg_right b
      (Rat.mul_nonneg (Rat.natCast_nonneg (a:=X.length)) e0)
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,
      List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    exact (main.combine t).grow (by grind only)

variable {b j : Nat}
theorem price_retained (k f : Literal b j→Rat) (w : List (Literal b j)) :
    (w.map k).prod * predict f w = predict (fun l => k l*f l) w := by
  induction w with
  | nil => exact Rat.one_mul _
  | cons x w ih =>
    simp only [List.map_cons,List.prod_cons,predict]
    rw [←ih]
    grind only

end BHPT.PathCase.StageG
