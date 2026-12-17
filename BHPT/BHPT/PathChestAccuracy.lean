module
public import BHPT.PathChestWordProjection

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

/-! A single absolute tolerance is used before F. The larger
precision in this file is a parameter-only integer, suitable for
earlier stages that require a prechosen precision. -/

def square (t : Nat) := (t:Rat)*t

def fourth (t : Nat) := square t*square t

def width (t H u : Nat) := 1+H*((t*t)*(t*t))+2*u

def strength (t : Nat) := width t (chestPrecision t) (chestTests t)

def precisionE (t : Nat) := 10000*strength t

def cutoff (t : Nat) := max (chestCutoff t) (precisionE t)

def tolerance (b t : Nat) := ratio b (precisionE t)

def permitted (b g t : Nat) := precisionE t*(g+1) ≤ b

theorem strength_pos (t : Nat) : 0 < strength t := by unfold strength width;omega

theorem precision_pos (t : Nat) : 0 < precisionE t :=
  Nat.mul_pos (by decide) (strength_pos t)

theorem tolerance_buy (b t : Nat) :
    (precisionE t:Rat) * tolerance b t = b := by
  rw [Rat.mul_comm];exact ratio_value (precision_pos t)

theorem afford (m : permitted b g t) : (g:Rat)+1 ≤ tolerance b t := by
  apply Rat.le_of_mul_le_mul_left _ (Rat.natCast_pos.mpr (precision_pos t))
  rw [tolerance_buy]
  have k := Rat.natCast_le_natCast.mpr m
  rwa [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at k

theorem fourth_nonneg (t : Nat) : 0 ≤ fourth t :=
  Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
    (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)

theorem width_pay (t H u : Nat) :
    (H:Rat)*fourth t ≤ width t H u ∧ ((2*u:Nat):Rat) ≤ width t H u := by
  have h := Rat.natCast_le_natCast.mpr
    (show H*((t*t)*(t*t)) ≤ width t H u by unfold width;omega)
  simp only [Rat.natCast_mul] at h
  exact ⟨h,Rat.natCast_le_natCast.mpr (by unfold width;omega)⟩

end BHPT.PathCase.StageG
