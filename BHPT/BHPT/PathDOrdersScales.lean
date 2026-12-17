module
public import BHPT.PathENominalScales
public import BHPT.PathChestOpeningPrice

@[expose] public section

/-! Instantiate the unit Stage D centers on the real integer
opening schedule. The exact edge and slot survival ratios are
positive before any precision or error tolerance is chosen. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat}

namespace Orders
variable (U : Orders c d k)

def physicalDensity (b : Nat) := ratio (U.pathEdges b) (hostBudget b)

theorem path_density_unit (large : U.threshold≤b) :
    0<U.physicalDensity b ∧ U.physicalDensity b≤1 := by
  have bn : 0<b := by have := (U.slots large).2.2.2.2.2; omega
  have pos : 0<hostBudget b := Nat.mul_pos bn (by unfold hostOrder; omega)
  have pp := (U.positive_path large).1
  refine ⟨Rat.mul_pos (Rat.natCast_pos.mpr pp) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos)),?_⟩
  exact (ratio_one pos (by
    have h := U.edge_cap large
    unfold protectedEdges hostBudget at *
    have q := Nat.mul_le_mul_right b (show U.slack b≤hostOrder b from Nat.div_le_self ..)
    rw [Nat.mul_comm (hostOrder b) b] at q
    omega)).2

theorem nominal_final_pos (large : U.threshold≤b) : 0<U.finalRates b .x := by
  have h := (U.slots large).1
  exact Rat.mul_pos (Rat.natCast_pos.mpr (by omega))
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by unfold hostOrder; omega)))

def armNominal (large : U.threshold≤b) : Arm.Nominal :=
  ⟨b,U.middle b,U.pending b,U.finalRates b .x,U.physicalDensity b,
    by have := (U.slots large).2.2.2.2.2; omega,
    U.nominal_final_pos large,(U.path_density_unit large).1⟩

theorem arm_vacancy_wide (large : U.threshold≤b) :
    3*(U.armNominal large).terminal≤U.finalRates b .x := by
  have bn : 0<b := (U.armNominal large).bn
  have n0 : 0<hostOrder b := by unfold hostOrder; omega
  have qle : U.pending b≤U.rows b := Nat.sub_le _ _
  have rows := (U.rounds b).1
  have small : 9*U.pending b≤U.slack b+2*U.pending b := by omega
  have n3 : hostOrder b≤3*b := by unfold hostOrder; omega
  have total := Nat.le_trans (Nat.mul_le_mul_left (3*U.pending b) n3)
    (show (3*U.pending b)*(3*b)≤(U.slack b+2*U.pending b)*b from by
      rw [show (3*U.pending b)*(3*b)=(9*U.pending b)*b by
        calc
          _ = (3*3)*(U.pending b*b) := by ac_rfl
          _ = _ := (Nat.mul_assoc ..).symm]
      exact Nat.mul_le_mul_right _ small)
  change 3*((U.pending b:Rat)/(b:Rat))≤ratio (U.slack b+2*U.pending b) (hostOrder b)
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr n0)
  rw [ratio_value n0]
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr bn)
  have tq := Rat.div_mul_cancel (a:=(U.pending b:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr bn))
  have e : 3*((U.pending b:Rat)/(b:Rat))*(hostOrder b:Rat)*(b:Rat) =
      (3*(U.pending b:Rat))*(hostOrder b:Rat) := by
    rw [show 3*((U.pending b:Rat)/(b:Rat))*(hostOrder b:Rat)*(b:Rat) =
        3*(((U.pending b:Rat)/(b:Rat))*(b:Rat))*(hostOrder b:Rat) by grind only,tq]
  rw [e]
  simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr total

theorem arm_slot_charge_small (large : U.threshold≤b) :
    (U.armNominal large).slotCharge≤1/2 := by
  let M := U.armNominal large
  have s := M.vacancy_survives
  have w := U.arm_vacancy_wide large
  apply Rat.le_of_mul_le_mul_right _ M.vacancy_pos
  change _≤M.openFinal at w
  have id := show M.vacancy=M.openFinal+3*M.terminal from rfl
  grind only

theorem arm_edge_charge_small (large : U.threshold≤b) :
    (U.armNominal large).edgeCharge≤1/2 := by
  let M := U.armNominal large
  have bn : 0<b := M.bn
  have N3 : hostOrder b≤3*b := by unfold hostOrder; omega
  have q : U.pending b≤U.rows b := Nat.sub_le _ _
  have j := (U.rounds b).2.1
  have a := Nat.mul_le_mul j q
  rw [show (20000*U.middle b)*U.pending b=20000*(U.pending b*U.middle b) by ac_rfl] at a
  have n : 24*(U.pending b*U.middle b)≤U.pathEdges b := by
    have e := (U.edge_prices large).1
    omega
  have n' : (8*(U.pending b*U.middle b))*hostBudget b≤(b*b)*U.pathEdges b := by
    unfold hostBudget
    calc
      _ ≤ (8*(U.pending b*U.middle b))*(b*(3*b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left b N3)
      _ = (8*3)*((U.pending b*U.middle b)*(b*b)) := by ac_rfl
      _ = (24*(U.pending b*U.middle b))*(b*b) := (Nat.mul_assoc ..).symm
      _ ≤ (b*b)*U.pathEdges b := by rw [Nat.mul_comm (b*b)]; exact Nat.mul_le_mul_right _ n
  have p : 0<hostBudget b := Nat.mul_pos M.bn (by unfold hostOrder; omega)
  have n'' := Rat.natCast_le_natCast.mpr n'
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at n''
  change M.edgeCharge≤1/2
  unfold Arm.Nominal.edgeCharge
  have den : 0<(M.b:Rat)^2*M.density := Rat.mul_pos (Rat.pow_pos M.b0) M.dn
  apply Rat.le_of_mul_le_mul_right _ den
  rw [Rat.div_mul_cancel (Rat.ne_of_gt den)]
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr p)
  have e : M.density*(hostBudget b:Rat)=(U.pathEdges b:Rat) := ratio_value p
  change (4*(U.pending b:Rat)*(U.middle b:Rat))*(hostBudget b:Rat) ≤
    1/2*((b:Rat)^2*M.density)*(hostBudget b:Rat)
  have e' : (1/2*((b:Rat)^2*M.density))*(hostBudget b:Rat)=
      (1/2)*((b:Rat)*(b:Rat)*(U.pathEdges b:Rat)) := by
    rw [Rat.pow_succ,Rat.pow_one]
    calc
      _ = (1/2)*((b:Rat)*(b:Rat)*(M.density*(hostBudget b:Rat))) := by grind only
      _ = _ := by rw [e]
  rw [e']
  have xx := Rat.mul_le_mul_of_nonneg_left n'' (by decide +kernel : (0:Rat)≤1/2)
  change (1/2)*(8*((U.pending b:Rat)*(U.middle b:Rat))*(hostBudget b:Rat)) ≤ _ at xx
  have eq : (1/2)*(8*((U.pending b:Rat)*(U.middle b:Rat))*(hostBudget b:Rat)) =
      (4*(U.pending b:Rat)*(U.middle b:Rat))*(hostBudget b:Rat) := by
    simp only [Rat.div_def,Rat.one_mul]
    grind only
  rwa [eq] at xx

theorem arm_rates_survive (large : U.threshold≤b) :
    ∀ r,rowFactor (1-(U.armNominal large).slotCharge) r * (U.armNominal large).before r =
      U.finalRates b r := by
  intro r
  cases r
  · exact (U.armNominal large).vacancy_survives
  · exact (U.armNominal large).vacancy_survives
  · simp only [rowFactor,Arm.Nominal.before,Rat.one_mul,Arm.Nominal.terminal,armNominal,finalRates,
      slotRate,ratio]

end Orders

end BHPT.PathCase.StageG
