module
public import BHPT.PathDWidthFixed
public import BHPT.PathERosterScalars

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

theorem edgeCharge_floor (large : U.threshold≤b) (wide : 16*U.w≤hostOrder b) :
    12/((U.v:Rat)*(U.w:Rat))≤(U.armNominal large).edgeCharge := by
  let R := (U.v:Rat)*(U.w:Rat)
  let p := U.physicalDensity b
  let B := (b:Rat)^2
  have Rp : 0<R := Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.2.1)
  have Bp : 0<B := Rat.pow_pos (U.armNominal large).b0
  have Dp : 0<B*p := Rat.mul_pos Bp (U.path_density_unit large).1
  change 12/R≤4*(U.pending b:Rat)*(U.middle b:Rat)/(B*p)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos Rp Dp)
  have l : 12/R*(R*(B*p))=12*(B*p) := by
    rw [←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt Rp)]
  have r : 4*(U.pending b:Rat)*(U.middle b:Rat)/(B*p)*(R*(B*p)) =
      (4*(U.pending b:Rat)*(U.middle b:Rat))*R := by
    rw [Rat.mul_comm R (B*p),←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt Dp)]
  rw [l,r]
  have u := Rat.mul_le_mul_of_nonneg_left (U.path_density_unit large).2 (Rat.le_of_lt Bp)
  rw [Rat.mul_one] at u
  have u' := Rat.mul_le_mul_of_nonneg_left u (by decide +kernel : (0:Rat)≤12)
  have h := Rat.mul_le_mul_of_nonneg_left (U.pending_middle_floor wide) (by decide +kernel : (0:Rat)≤4)
  change 4*(3*B)≤4*((U.pending b:Rat)*(U.middle b:Rat)*(U.v:Rat)*(U.w:Rat)) at h
  unfold R
  grind only

theorem priced_edge_band (large : U.threshold≤b) (wide : 16*U.w≤hostOrder b)
    {e : Rat} (e0 : 0≤e) (e16 : e≤1/16) (step : e≤12/((U.v:Rat)*(U.w:Rat))) :
    let ρ := 1-(U.armNominal large).edgeCharge
    let α := ρ-e
    let β := ρ+e
    (4/5≤α ∧ α≤1) ∧ (0≤β ∧ β≤1) ∧ Near α ρ e ∧ Near β ρ e := by
  let M := U.armNominal large
  have h := (U.arm_survival_unit large).1
  have he := Rat.le_trans step (U.edgeCharge_floor large wide)
  dsimp only
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    simp only [Rat.div_def] at * <;> grind only

end BHPT.PathCase.StageG.Orders
