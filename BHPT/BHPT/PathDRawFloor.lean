module
public import BHPT.PathEFReserveFloor

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

def originalArmFree (b : Nat) := ratio (U.slack b+10*U.rows b) (hostOrder b)

theorem originalArmFree_near (large : U.threshold≤b) :
    Near (U.originalArmFree b) (U.armNominal large).prior (10/(hostOrder b:Rat)) := by
  let M := U.armNominal large
  let N := (hostOrder b:Rat)
  let S := (U.slack b:Rat)
  let q := (U.pending b:Rat)
  let B := (b:Rat)
  have bn : 0<b := M.bn
  have bp : 0<B := Rat.natCast_pos.mpr bn
  have np : 0<N := Rat.natCast_pos.mpr (by unfold hostOrder; omega)
  have N_eq : N=2*B+1 := by
    simp only [N,B,hostOrder,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  have qlo : 0≤q := Rat.natCast_nonneg
  have qb : q≤B := Rat.natCast_le_natCast.mpr (by
    have := U.slots large
    unfold pending
    omega)
  have qt := (U.row_sizes large).2.2.2.2.2
  have qty : (U.rows b:Rat)=q+1 := by
    rw [←qt,Rat.natCast_add,Rat.natCast_ofNat]
  have out : U.originalArmFree b=(S+10*(q+1))/N := by
    unfold originalArmFree ratio
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,qty]
    rfl
  have inc : M.prior=(S+2*q)/N+4*q/B := by
    change ratio (U.slack b+2*U.pending b) (hostOrder b)+3*(q/B)+q/B=_
    unfold ratio
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind only
  have cert : (U.originalArmFree b-M.prior)*N=10-4*(q/B) := by
    rw [out,inc]
    have a := Rat.div_mul_cancel (a:=S+10*(q+1)) (Rat.ne_of_gt np)
    have d := Rat.div_mul_cancel (a:=S+2*q) (Rat.ne_of_gt np)
    have p := Rat.div_mul_cancel (a:=q) (Rat.ne_of_gt bp)
    grind only
  have frac0 : 0≤q/B := Rat.mul_nonneg qlo (Rat.le_of_lt (Rat.inv_pos.mpr bp))
  have frac1 : q/B≤1 := by
    apply Rat.le_of_mul_le_mul_right _ bp
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt bp),Rat.one_mul]
  constructor <;> apply Rat.le_of_mul_le_mul_right _ np <;> rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt np)]
  · grind only
  · grind only

end BHPT.PathCase.StageG.Orders
