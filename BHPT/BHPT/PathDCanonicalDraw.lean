module
public import BHPT.PathCStagePrice

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine CPanel
variable {c d k b : Nat} (U : Orders c d k)

theorem bump_rate_max (large : U.threshold≤b) {μ : Rat}
    (small : 8*μ*((U.u:Rat)*(U.u:Rat))≤1) :
    (U.armNominal large).terminal+μ≤(U.armNominal large).prior^2 := by
  let M := U.armNominal large
  let F := M.prior
  let u := (U.u:Rat)
  have p := U.prior_floor large
  change 1≤F*(2*u) at p
  have u0 : 0<u := Rat.natCast_pos.mpr U.positive.1
  have p0 : 0≤F*(2*u) := Rat.mul_nonneg (Rat.le_of_lt M.prior_pos)
    (Rat.mul_nonneg (by decide +kernel : (0:Rat)≤2) (Rat.le_of_lt u0))
  have sq := Rat.mul_le_mul_of_nonneg_right p p0
  rw [Rat.one_mul] at sq
  have ss := Rat.le_trans p sq
  have s : μ≤F^2/2 := by
    apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (by decide +kernel : (0:Rat)<8) (Rat.mul_pos u0 u0))
    change 8*μ*(u*u)≤1 at small
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.div_def]
    grind only
  have up := U.terminal_small large
  change M.terminal≤F^2/2 at up
  change _≤F^2
  simp only [Rat.div_def] at *
  grind only

noncomputable def dCanonicalDraw (large : U.threshold≤b) {μ ξ : Rat}
    (μ0 : 0<μ) (ξ0 : 0≤ξ) (small : 8*μ*((U.u:Rat)*(U.u:Rat))≤1)
    (err : ξ≤(μ/8)*(b:Rat)) (cut : Arm.Nominal.drawCutoff μ≤b) :
    Arm.Draw b (U.middle b) (U.pending b) (U.armNominal large).prior
      ((U.armNominal large).bumped μ) ξ := by
  have j := (U.independent_pairs large).1
  unfold hostOrder at j
  have m : U.middle b≤b := by
    have r := U.rounds b
    omega
  have q : U.middle b≤U.pending b := by
    have z := (U.row_sizes large).2.2.2.2.2
    have r := U.rounds b
    omega
  exact (U.armNominal large).bump_draw μ0 ξ0 err (U.bump_rate_max large small) m q cut

end BHPT.PathCase.StageG.Orders
