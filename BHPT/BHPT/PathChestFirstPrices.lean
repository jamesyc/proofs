module
public import BHPT.PathChestRayBudget

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

variable {a l u : Rat} {v : Data b} {IO OI : Sheets b} {U : Pages b} {W : Volume b}

variable {s : Cascade.Scale}

theorem casts (z : 6 ≤ s.a) : (6:Rat) ≤ s.a := by
  simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr z

theorem price_order (r : Plain s p) :
    (s.a:Rat) ≤ s.R ∧ (1:Rat) ≤ s.R ∧ 0 < p := by
  have v := r.toTariff.L_a
  have q := casts r.base6
  refine ⟨by grind only,by grind only,?_⟩
  have p0 := r.density.1
  have nz : p ≠ 0 := by
    intro e
    have z := r.thick
    rw [e,Rat.mul_zero] at z
    grind
  grind

theorem budget (r : Plain s p) :
    (s.a:Rat)*s.η ≤ 1 ∧ (s.a:Rat)*levelFee s.k s.t ≤ 1 ∧
    (s.a:Rat)*s.ρ ≤ 1 ∧ (s.a:Rat)*(s.T:Rat)⁻¹ ≤ 1 := by
  have v := price_order r
  have z := Rat.le_of_lt r.rpos
  have n := rt v.1 z
  have q := r.rare
  have base := r.toTariff.base
  refine ⟨?_,?_,by grind only,?_⟩
  · have z₁ := rt v.2.1 z
    have z₂ := multiply (show s.ρ ≤ 1 by grind only) (show s.ρ ≤ 1 by grind only)
      z (by decide)
    have y := rt v.2.1 (Rat.le_of_lt r.cost)
    have z₃ := rt y (Rat.natCast_nonneg (a:=s.a))
    have h := r.count
    have h0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=s.a)) (Rat.le_of_lt r.cost)
    grind only
  · have h : ((s.R+3:Nat):Rat)*levelFee s.k s.t ≤ 1 := (penalties r.precision_t).2
    have b' := Rat.natCast_le_natCast.mpr (Nat.le_add_right s.R 3)
    by_cases m : 0 ≤ levelFee s.k s.t
    · exact Rat.le_trans (rt (Rat.le_trans v.1 b') m) h
    have c := lt_scale (show levelFee s.k s.t ≤ 0 by grind)
      (Rat.natCast_nonneg (a:=s.a))
    grind only
  · have s₁ := rt v.1 r.fine_tol
    have h := lt_scale r.first (Rat.natCast_nonneg (a:=s.a))
    have h₁ := r.tolerance
    unfold Cascade.Scale.first at h
    grind only

theorem first_mass (s : Cascade.Scale) {V : List (Fin b)} {Z : ArcStock b}
    (q : Vortex E s.a s.m s.T p (List.finRange b) I O V Z R) :
    mass I + mass O = (b:Rat) ∧ (s.a:Rat)*mass I ≤ 2*b := by
  have h := Rat.natCast_le_natCast.mpr q.first.step.upper
  rw [List.length_finRange,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at h
  exact ⟨by rw [←Clear.rat_append,mass,q.first.step.part.length_eq,List.length_finRange],h⟩


end BHPT.PathCase.Engine.Measure
