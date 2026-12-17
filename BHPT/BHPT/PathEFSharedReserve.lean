module
public import BHPT.PathERateMargins

@[expose] public section

/-! The same explicit E physical reserve must satisfy the fixed
F long-path opening schedule. It must not be chosen arbitrarily
small to make E vacancy easy. -/
namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

theorem arm_edge_charge_sharp (large : U.threshold≤b) :
    (U.armNominal large).edgeCharge≤1/1000 := by
  let M := U.armNominal large
  have bn : 0<b := M.bn
  have N3 : hostOrder b≤3*b := by unfold hostOrder; omega
  have q : U.pending b≤U.rows b := Nat.sub_le _ _
  have j := (U.rounds b).2.1
  have a := Nat.mul_le_mul j q
  rw [show (20000*U.middle b)*U.pending b=20000*(U.pending b*U.middle b) by ac_rfl] at a
  have n : 12000*(U.pending b*U.middle b)≤U.pathEdges b := by
    have e := (U.edge_prices large).1
    omega
  have n' : (4000*(U.pending b*U.middle b))*hostBudget b≤(b*b)*U.pathEdges b := by
    unfold hostBudget
    calc
      _ ≤ (4000*(U.pending b*U.middle b))*(b*(3*b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left b N3)
      _ = (4000*3)*((U.pending b*U.middle b)*(b*b)) := by ac_rfl
      _ = (12000*(U.pending b*U.middle b))*(b*b) := (Nat.mul_assoc ..).symm
      _ ≤ (b*b)*U.pathEdges b := by rw [Nat.mul_comm (b*b)]; exact Nat.mul_le_mul_right _ n
  have p : 0<hostBudget b := Nat.mul_pos M.bn (by unfold hostOrder; omega)
  have n'' := Rat.natCast_le_natCast.mpr n'
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at n''
  change M.edgeCharge≤1/1000
  unfold Arm.Nominal.edgeCharge
  have den : 0<(M.b:Rat)^2*M.density := Rat.mul_pos (Rat.pow_pos M.b0) M.dn
  apply Rat.le_of_mul_le_mul_right _ den
  rw [Rat.div_mul_cancel (Rat.ne_of_gt den)]
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr p)
  have e : M.density*(hostBudget b:Rat)=(U.pathEdges b:Rat) := ratio_value p
  change (4*(U.pending b:Rat)*(U.middle b:Rat))*(hostBudget b:Rat) ≤
    1/1000*((b:Rat)^2*M.density)*(hostBudget b:Rat)
  have e' : (1/1000*((b:Rat)^2*M.density))*(hostBudget b:Rat)=
      (1/1000)*((b:Rat)*(b:Rat)*(U.pathEdges b:Rat)) := by
    rw [Rat.pow_succ,Rat.pow_one]
    calc
      _ = (1/1000)*((b:Rat)*(b:Rat)*(M.density*(hostBudget b:Rat))) := by grind only
      _ = _ := by rw [e]
  rw [e']
  have xx := Rat.mul_le_mul_of_nonneg_left n'' (by decide +kernel : (0:Rat)≤1/1000)
  change (1/1000)*(4000*((U.pending b:Rat)*(U.middle b:Rat))*(hostBudget b:Rat)) ≤ _ at xx
  have eq : (1/1000)*(4000*((U.pending b:Rat)*(U.middle b:Rat))*(hostBudget b:Rat)) =
      (4*(U.pending b:Rat)*(U.middle b:Rat))*(hostBudget b:Rat) := by
    simp only [Rat.div_def,Rat.one_mul]
    grind only
  rwa [eq] at xx

end BHPT.PathCase.StageG.Orders
