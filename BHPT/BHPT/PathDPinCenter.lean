module
public import BHPT.PathDRawFloor

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

def originalArmPins (b : Nat) := ratio (2*U.middle b*U.rows b) (hostOrder b)

theorem originalArmPins_near (large : U.threshold≤b) :
    Near (U.originalArmPins b) (U.armNominal large).endCenter 2 := by
  let M := U.armNominal large
  let N := (hostOrder b:Rat)
  let J := (U.middle b:Rat)
  let q := (U.pending b:Rat)
  let B := (b:Rat)
  have bn : 0<b := M.bn
  have bp : 0<B := Rat.natCast_pos.mpr bn
  have np : 0<N := Rat.natCast_pos.mpr (by unfold hostOrder; omega)
  have NE : N=2*B+1 := by
    simp only [N,B,hostOrder,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  have qlo : 0≤q := Rat.natCast_nonneg
  have J0 : 0≤J := Rat.natCast_nonneg
  have JN : J≤N := Rat.natCast_le_natCast.mpr (Nat.div_le_self ..)
  have qb : q≤B := Rat.natCast_le_natCast.mpr (by
    have := U.slots large
    unfold pending
    omega)
  have qt := (U.row_sizes large).2.2.2.2.2
  have qty : (U.rows b:Rat)=q+1 := by
    rw [←qt,Rat.natCast_add,Rat.natCast_ofNat]
  have out : U.originalArmPins b=(2*J*(q+1))/N := by
    unfold originalArmPins ratio
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,qty]
    rfl
  have inc : M.endCenter=(q/B)*J := rfl
  have cert : (U.originalArmPins b-M.endCenter)*N=J*(2-q/B) := by
    rw [out,inc]
    have a := Rat.div_mul_cancel (a:=2*J*(q+1)) (Rat.ne_of_gt np)
    have p := Rat.div_mul_cancel (a:=q) (Rat.ne_of_gt bp)
    grind only
  have frac0 : 0≤q/B := Rat.mul_nonneg qlo (Rat.le_of_lt (Rat.inv_pos.mpr bp))
  have frac1 : q/B≤1 := by
    apply Rat.le_of_mul_le_mul_right _ bp
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt bp),Rat.one_mul]
  have lo := Rat.mul_nonneg J0 (by grind only : 0≤2-q/B)
  have hi := Rat.mul_le_mul_of_nonneg_left (by grind only : 2-q/B≤2) J0
  have lim := Rat.mul_le_mul_of_nonneg_right JN (by decide +kernel : (0:Rat)≤2)
  constructor <;> apply Rat.le_of_mul_le_mul_right _ np <;> rw [Rat.add_mul] <;> grind only

theorem originalArmPins_unit (large : U.threshold≤b) :
    0≤U.originalArmPins b ∧ U.originalArmPins b≤(hostOrder b:Rat) := by
  have n0 : 0<hostOrder b := by unfold hostOrder; omega
  have np := Rat.natCast_pos.mpr n0
  have eq : U.originalArmPins b*(hostOrder b:Rat)=((2*U.middle b*U.rows b:Nat):Rat) := ratio_value n0
  constructor
  · exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr np))
  · apply Rat.le_of_mul_le_mul_right _ np
    rw [eq]
    simpa only [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr (show
      2*U.middle b*U.rows b≤hostOrder b*hostOrder b from by
      have a := (U.rounds b).2.1
      have j := (U.stocks large).duties
      rw [(U.row_sizes large).2.2.2.2.2] at j
      have row : U.rows b≤hostOrder b := Nat.div_le_self ..
      have two : 2*U.middle b≤U.rows b := by omega
      exact Nat.mul_le_mul (Nat.le_trans two row) row)

end BHPT.PathCase.StageG.Orders
