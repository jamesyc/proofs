module
public import BHPT.PathChestWedgePay

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

variable {a l u : Rat} {v : Data b} {IO OI : Sheets b} {U : Pages b} {W : Volume b}

/-! Combine four errors, without dividing by a vanishing scale:
the matching receipt, the outer price, the excisions, and the
mixed test. All counts are in the original b-label coordinates. -/

theorem release {w r s t d G H X : Rat} (positive : 0 < X)
    (unit : 0 ≤ p ∧ p ≤ 1) (scale : 1 ≤ u*(p*p)) (u0 : 0 ≤ u)
    (m : 0 ≤ a) (cost : a*G ≤ 1) (fee : a*H ≤ 1)
    (used : Small (G*X) (w-r)) (price : Small (13*X*X) (a*(p*p*X*r-s)))
    (cut : Small (8*X*X) (a*(s-t))) (mix : Small (2*H*X*X) (t-p*p*X*d)) :
    Small (24*u*X) (a*(w-d)) := by
  have x0 := Rat.le_of_lt positive
  have sq := Rat.mul_nonneg x0 x0
  have z := Rat.mul_nonneg unit.1 unit.1
  have p1 := multiply unit.2 unit.2 unit.1 (show (0:Rat) ≤ 1 by decide)
  have m₁ := (used.scale m).absorb (d:=X) (by
    have g := rt cost x0
    grind only)
  have m₂ := (m₁.scale (Rat.mul_nonneg z x0)).absorb (d:=X*X) (by
    have g := rt p1 sq
    grind only)
  have y := (mix.scale m).absorb (d:=2*X*X) (by
    have g := rt fee sq
    grind only)
  have sum := ((m₂.add price).add cut).add y
  have sum' : Small (24*X*X) ((p*p)*X*(a*(w-d))) := by
    have hi := sum.hi
    have lo := sum.lo
    constructor <;> grind only
  have res := sum'.scale u0
  have k : 0 < u*(p*p) := by grind only
  have h : Small ((u*(p*p)*X)*(24*u*X)) ((u*(p*p)*X)*(a*(w-d))) := by
    have e : 0 ≤ 24*u*(X*X) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by decide) u0) sq
    have bound := rt scale e
    have hi := res.hi
    have lo := res.lo
    constructor <;> grind only
  exact h.cancel (Rat.mul_pos k positive)


end BHPT.PathCase.Engine.Measure
