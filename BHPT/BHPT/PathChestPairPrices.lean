module
public import BHPT.PathChestFeeBand

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

def sideModel (b j r : Nat) := ratio (2*(j*r)) (b*(b-1))

theorem side_model_eq (hb : 2 ≤ b) :
    ((b*(b-1):Nat):Rat)*sideModel b j r = ((2*(j*r):Nat):Rat) := by
  rw [Rat.mul_comm]
  exact ratio_value (Nat.mul_pos (by omega) (by omega))

theorem side_model_one {δ : Role → Rat} (a : Bounds t P Q b j r H)
    (pr : ChestProfile b j r P Q p δ) (hb : 2 ≤ b) :
    0 ≤ sideModel b j r ∧ sideModel b j r ≤ 1 := by
  have n : 48*r ≤ b := by
    have h := rt (pr.bounds .x).2 (pr.bounds .y).1
    have c : (P:Rat) ≤ Q := by
      rw [←pr.free]
      have f := rt (show δ .x*δ .y ≤ 1 by have := (pr.bounds .y).2;grind only)
        (Rat.natCast_nonneg (a:=Q))
      rwa [Rat.one_mul] at f
    apply Nat.le_of_mul_le_mul_left _ a.Qpos
    rw [Nat.mul_left_comm Q 48 r,←Nat.mul_assoc]
    exact Nat.le_trans a.sparse (Nat.mul_le_mul_right _ (Rat.natCast_le_natCast.mp c))
  have k : 2*r ≤ b-1 := by omega
  apply ratio_one (Nat.mul_pos (by omega) (by omega))
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul a.guests k

theorem side_model_price {δ : Role → Rat}
    (pr : ChestProfile b j r P Q p δ) (hb : 2 ≤ b) :
    sideModel b j r*(b:Rat) = 2*p*b+sideModel b j r := by
  have h := side_model_eq (r:=r) (j:=j) hb
  have a : ((b-1:Nat):Rat)+1=b := by
    have y := congrArg (fun n : Nat => (n:Rat)) (show b-1+1=b by omega)
    simpa only [Rat.natCast_add,Rat.natCast_ofNat] using y
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_mul] at h
  apply times_cancel (z:=(b:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr (show 0 < b by omega)))
  have cnt := pr.arcs
  have exact' : (b:Rat)*(b:Rat)*sideModel b j r =
      2*((j:Rat)*r)+(b:Rat)*sideModel b j r := by
    conv => lhs;lhs;rhs;rw [←a]
    rw [Rat.mul_add,Rat.mul_one]
    grind only
  grind only

end BHPT.PathCase.StageG
