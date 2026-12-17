module
public import BHPT.PathChestPairError

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

variable {δ : Role → Rat} {z : Rat}

theorem diagonal_value (hb : 2 ≤ b) :
    (((b*(b-1))*(b*(b-1)):Nat):Rat)*(sideModel b j r*sideModel b j r*b) =
      ((2*(j*r)*(2*(j*r))*b:Nat):Rat) := by
  conv => lhs;lhs;rw [Rat.natCast_mul]
  conv => rhs;rw [Rat.natCast_mul];lhs;rw [Rat.natCast_mul]
  have e := side_model_eq (j:=j) (r:=r) hb
  rw [←e]
  grind only

theorem Measured.pair_band (h : Measured F p δ z) (a : Bounds t P Q b j r H)
    (pr : ChestProfile b j r P Q p δ) (hb : 2 ≤ b)
    (payment : Adequacy t H b (z+4)) : SidePairs F.chest H r := by
  apply F.sidePairs_project
  intro s x y e
  exact payment.band a.tpos (side_model_support a pr hb) (diagonal_value hb)
    ((h.pair s x y e).combine (side_model_close a pr hb))

theorem Measured.incidence (h : Measured F p δ z) (a : Bounds t P Q b j r H)
    (pr : ChestProfile b j r P Q p δ) (payment : Adequacy t H b (z+4)) :
    ∀ s x, Band H (j*r) b (F.sideDegree s x) := by
  intro s x
  have u : (b:Rat)*(p*b) = ((j*r:Nat):Rat) := by
    rw [Rat.natCast_mul,←pr.arcs]
    grind only
  exact payment.band a.tpos (arc_support a pr) u ((h.cross s x).grow (by grind only))

end BHPT.PathCase.StageG
