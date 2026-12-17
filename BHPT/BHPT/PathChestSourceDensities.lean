module
public import BHPT.PathChestSourceRates

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

theorem surplus_side (hb : 2 ≤ b)
    (q : Surplus b j r g (sideStock L G) (crossStock L G)) (s : Bool) :
    Near (sideRate L G s*b) (2*pEdge b j r*b) (room g) := by
  have bp : 0 < b := by omega
  have z := Rat.natCast_pos.mpr bp
  have e := p_exact (j:=j) (r:=r) bp
  have lo := Rat.natCast_le_natCast.mpr (q.base s)
  have hi := Rat.natCast_le_natCast.mpr (q.upper s)
  have k := Rat.mul_nonneg (Rat.natCast_nonneg (a:=g)) (Rat.le_of_lt z)
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at lo hi
  have m : 0 ≤ sideRate L G s ∧ sideRate L G s ≤ 1 :=
    ratio_one (Nat.mul_pos bp (by omega)) (side_capacity L G s)
  have u := rt m.2 (Rat.le_of_lt z)
  have l := Rat.mul_nonneg m.1 (Rat.le_of_lt z)
  have h := side_rate_exact (L:=L) (G:=G) hb s
  constructor <;> apply Rat.le_of_mul_le_mul_right _ z <;> unfold room <;> grind only

theorem surplus_rates (hb : 2 ≤ b)
    (q : Surplus b j r g (sideStock L G) (crossStock L G)) :
    UnitRates L G (pEdge b j r) g := by
  have bp : 0 < b := by omega
  refine ⟨fun s => ratio_one (Nat.mul_pos bp (by omega)) (side_capacity L G s),
    ratio_one (Nat.mul_pos bp bp) (cross_capacity L G),?_,surplus_side hb q,surplus_cross bp q⟩
  have e := p_exact (j:=j) (r:=r) bp
  have small : 2*(j*r) ≤ b*b := Nat.le_trans
    (Nat.mul_le_mul_left _ (q.base true)) (Nat.le_trans (side_capacity L G true)
      (Nat.mul_le_mul_left _ (Nat.sub_le ..)))
  have z := Rat.natCast_pos.mpr bp
  have l := Rat.mul_nonneg (Rat.natCast_nonneg (a:=j)) (Rat.natCast_nonneg (a:=r))
  have h := Rat.natCast_le_natCast.mpr small
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at h
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos z z) <;> grind only

end BHPT.PathCase.StageG
