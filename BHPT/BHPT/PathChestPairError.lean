module
public import BHPT.PathChestPairPrices

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {δ : Role → Rat} {z : Rat}

theorem side_model_close (a : Bounds t P Q b j r H)
    (pr : ChestProfile b j r P Q p δ) (hb : 2 ≤ b) :
    Near (2*p*(2*p*b)) (sideModel b j r*sideModel b j r*b) 4 := by
  have y := side_model_price pr hb
  have d := side_model_one a pr hb
  have p0 := (pr.density a).1
  have f : 2*p ≤ sideModel b j r := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (show 0 < b by omega))
    grind only
  have m := lt_scale (show sideModel b j r ≤ 1 from d.2) d.1
  have q := lt_scale f d.1
  have l := Rat.mul_nonneg d.1 p0
  have r1 := lt_scale (show sideModel b j r*b ≤ 2*p*b+sideModel b j r by grind only) d.1
  have r2 := lt_scale (show sideModel b j r*b ≤ 2*p*b+sideModel b j r by grind only)
    (show 0 ≤ 2*p by grind only)
  have l1 := lt_scale (show 2*p*b ≤ sideModel b j r*b by grind only) d.1
  have l2 := lt_scale (show 2*p*b ≤ sideModel b j r*b by grind only)
    (show 0 ≤ 2*p by grind only)
  constructor <;> grind only

theorem side_model_support (a : Bounds t P Q b j r H)
    (pr : ChestProfile b j r P Q p δ) (hb : 2 ≤ b) :
    b ≤ fourth t*(sideModel b j r*sideModel b j r*b) := by
  have p0 := (pr.density a).1
  have y := side_model_price pr hb
  have d := side_model_one a pr hb
  have le : p ≤ sideModel b j r := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (show 0 < b by omega))
    have g := Rat.mul_nonneg p0 (Rat.natCast_nonneg (a:=b))
    grind only
  have wide := pr.thick a
  rw [Rat.natCast_mul] at wide
  exact square_floor (Rat.le_trans wide (lt_scale le (Rat.mul_nonneg
    Rat.natCast_nonneg Rat.natCast_nonneg)))

theorem arc_support (a : Bounds t P Q b j r H)
    (pr : ChestProfile b j r P Q p δ) :
    b ≤ fourth t*(p*b) := by
  have t0 := pr.thick a
  rw [Rat.natCast_mul] at t0
  have s := (pr.density a)
  have pp : p*p ≤ p := by
    have w := lt_scale s.2 s.1
    rwa [Rat.mul_one] at w
  exact Rat.le_trans (square_floor (b:=b) (p:=p) (t:=t) t0)
    (lt_scale (rt pp Rat.natCast_nonneg) (fourth_nonneg _))

end BHPT.PathCase.StageG
