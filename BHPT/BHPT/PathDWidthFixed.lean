module
public import BHPT.PathEActualReserve

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b n m t : Nat} (U : Orders c d k)

theorem arm_survival_unit (large : U.threshold≤b) :
    (999/1000≤1-(U.armNominal large).edgeCharge ∧ 1-(U.armNominal large).edgeCharge≤1) ∧
    (1/2≤1-(U.armNominal large).slotCharge ∧ 1-(U.armNominal large).slotCharge≤1) := by
  let M := U.armNominal large
  have a := U.arm_edge_charge_sharp large
  have z := U.arm_slot_charge_small large
  change M.edgeCharge≤1/1000 at a
  change M.slotCharge≤1/2 at z
  have e0 : 0≤M.edgeCharge := by
    unfold Arm.Nominal.edgeCharge
    exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)
      Rat.natCast_nonneg) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (Rat.pow_pos M.b0) M.dn)))
  have s0 : 0≤M.slotCharge := by
    unfold Arm.Nominal.slotCharge
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr M.weight_pos))
  change (_≤1-M.edgeCharge ∧ _≤_) ∧ (_≤1-M.slotCharge ∧ _≤_)
  constructor <;> constructor <;> simp only [Rat.div_def] at * <;> grind only

def measuredWidth (large : U.threshold≤b)
    (s : EScale b (U.middle b) (U.pending b) n m t)
    {u err graph sl : Rat}
    (initial : s.initial=U.physicalDensity b) (paid : s.d=U.paidDensity large)
    (e0 : 0≤err) (g0 : 0≤graph) (s0 : 0≤sl) (α0 : 0≤s.α) (β0 : 0≤s.β)
    (lo : s.α+err≤1-(U.armNominal large).edgeCharge)
    (hi : (1-(U.armNominal large).edgeCharge)+err≤s.β)
    (edge : (b:Rat)*(8*err)+graph≤s.z-s.ΔD*(hostOrder b:Rat))
    (slot : (U.middle b:Rat)*(4*err)+sl≤u-s.ΔD*(hostOrder b:Rat)) : DWidth U s u := by
  let M := U.armNominal large
  have z := U.arm_survival_unit large
  refine ⟨1-M.edgeCharge,1-M.slotCharge,err,graph,sl,M.before,
    ⟨Rat.le_trans (by decide +kernel) z.1.1,z.1.2⟩,
    ⟨Rat.le_trans (by decide +kernel) z.2.1,z.2.2⟩,?_,?_,e0,g0,s0,α0,β0,lo,hi,edge,slot⟩
  · rw [initial,paid]; rfl
  · intro a
    cases a
    · exact M.vacancy_survives
    · exact M.vacancy_survives
    · exact Rat.one_mul _

theorem middle_sparse (large : U.threshold≤b) : U.middle b<U.pending b/4+1 := by
  have h := (U.rounds b).2.1
  have j := (U.row_sizes large).2.1
  have hp := (U.row_sizes large).2.2.2.2.2
  omega

end BHPT.PathCase.StageG.Orders
