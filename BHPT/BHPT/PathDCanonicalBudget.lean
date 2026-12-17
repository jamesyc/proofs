module
public import BHPT.PathFixedAmplification

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b m : Nat} (U : Orders c d k)

/-- Threshold for D's fixed order-one link multiplicity.
Other thresholds do not get to choose this after reading Stage B. -/
def dCanonicalCutoff (Δ : Rat) :=
  dRoomCutoff (U.poolAmpEdge 3 4) (1/4) Δ 2 0

theorem arm_fixed_budget (large : U.threshold≤b) {pool ε ΔD : Rat}
    (host : U.dCanonicalCutoff ΔD≤hostOrder b)
    (population : m≤2*hostOrder b)
    (p16 : pool≤1/2) (eps : ε≤1/4) (Δ0 : 0<ΔD) :
    ∃ L : Arm.Budget b m (U.middle b) (U.pending b) (U.physicalDensity b)
        (1-(U.armNominal large).edgeCharge) (1-(U.armNominal large).slotCharge) ε ΔD,
      L.w=(U.armNominal large).weight ∧ L.l=1-pool ∧ L.h=1+pool ∧ L.r=1 := by
  let N := hostOrder b
  have j : U.middle b≤N := Nat.div_le_self ..
  have q : 2*U.pending b≤N := by
    have h := (U.independent_pairs large).1
    have v := (U.row_sizes large).2.2.2.2.2
    omega
  have total : (DBook.keys (U.middle b) (U.pending b)).length≤N*N := by
    rw [DBook.keys_length,show 2*U.middle b*U.pending b=U.middle b*(2*U.pending b) by ac_rfl]
    exact Nat.mul_le_mul j q
  obtain ⟨sample⟩ := d_room_finite (C:=2) (j:=0) (r:=2) host
    (by decide +kernel : (0:Rat)<1/4) (by decide +kernel) Δ0
    (U.poolAmpEdge_unit 3 4) population total (by simp)
  have lower : 1/2≤1-pool := by simp only [Rat.div_def] at *; grind only
  have r := U.arm_survival_unit large
  refine ⟨⟨(U.armNominal large).weight,1-pool,1+pool,1,U.poolAmpEdge 3 4,1/4,
    sample,?_,?_,U.arm_amplifier large lower,by decide⟩,rfl,rfl,rfl,rfl⟩ <;>
    simp only [Rat.div_def] at * <;> grind only

end BHPT.PathCase.StageG.Orders
