module
public import BHPT.PathCFourthSpread
public import BHPT.PathCENumericDraws

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine PinMerge TerminalMoments

def cFourthDrawCut (K : Nat) (γ : Rat) : Nat :=
  fourthSpreadCut (natCeil (2*cPairPrice K 15 γ)) 1

theorem c_pair_draw_fourth {v N K r : Nat} {γ : Rat} (γ0 : 0<γ)
    (v0 : 0<v) (big : cFourthDrawCut K γ≤v)
    (NV : N≤2*v) (cap : r≤fourthUp N+11) :
    let z := γ*(v:Rat)
    let z0 : 0<z := Rat.mul_pos γ0 (Rat.natCast_pos.mpr v0)
    let D := (dyadicScale v K z z0).scale*((2*max 1 r:Nat):Rat)
    D≤1/2 ∧ 2*D*D*(v:Rat)≤1/2 := by
  intro z z0 D
  let S := (sampleScale v:Rat)
  let V := (v:Rat)
  let ℓ := ((v.log2+1:Nat):Rat)
  let A := cPairPrice K 15 γ
  have Vp : 0<V := Rat.natCast_pos.mpr v0
  have V1 : 1≤V := Rat.natCast_le_natCast.mpr v0
  have S1 : 1≤S := Rat.natCast_le_natCast.mpr (sample_scale_pos v)
  have S0 : 0≤S := Rat.natCast_nonneg
  have l0 : 0≤ℓ := Rat.natCast_nonneg
  have A0 : 0≤A := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr γ0))
  have d0 : 0≤D := Rat.mul_nonneg (dyadicScale v K z z0).scale0 Rat.natCast_nonneg
  have Q : max 1 r≤16*sampleScale v := by
    have a := fourth_spread_bound v0 NV cap
    have s := sample_scale_pos v
    omega
  have Q' := Rat.natCast_le_natCast.mpr Q
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at Q'
  change ((max 1 r:Nat):Rat)≤16*S at Q'
  have half : A*ℓ≤S/2 := by
    have e := Rat.natCast_le_natCast.mpr (fourth_spread_clock big)
    simp only [Nat.pow_one,Rat.natCast_mul] at e
    change (natCeil (2*A):Rat)*ℓ≤S at e
    have ceil := (natCeil_between (2*A) (Rat.mul_nonneg (by decide +kernel) A0)).1
    have H := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ceil l0) e
    simp only [Rat.div_def]
    grind only
  have w : D*V≤(A*ℓ)*S := by
    let I := ((K+3:Nat):Rat)
    have J : 0≤2*I*ℓ*γ⁻¹ := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (by decide +kernel) Rat.natCast_nonneg) l0) (Rat.le_of_lt (Rat.inv_pos.mpr γ0))
    have R := Rat.mul_le_mul_of_nonneg_left Q' J
    change ((dyadicOrder v K:Rat)/z)*((2*max 1 r:Nat):Rat)*V≤_
    have h := Rat.inv_mul_cancel V (Rat.ne_of_gt Vp)
    unfold z A cPairPrice dyadicOrder I at *
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def,Rat.inv_mul_rev,Rat.natCast_add] at *
    unfold ℓ at R
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at R
    grind only
  have w' : D*V≤S*S/2 := by
    have a := Rat.mul_le_mul_of_nonneg_right half S0
    simp only [Rat.div_def] at *
    grind only
  have s4 := Rat.natCast_le_natCast.mpr (sample_scale_fourth v v0)
  simp only [Rat.natCast_pow,Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at s4
  change S*S*S*S≤V at s4
  have ss : S*S≤V := by
    have y := Rat.mul_le_mul_of_nonneg_left S1 S0
    rw [Rat.mul_one] at y
    have z := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans S1 y) (Rat.mul_nonneg S0 S0)
    rw [Rat.one_mul] at z
    grind only
  constructor
  · apply Rat.le_of_mul_le_mul_right _ Vp
    simp only [Rat.div_def] at *
    grind only
  · have t := Rat.mul_le_mul_of_nonneg_right w' (Rat.mul_nonneg d0 (Rat.le_of_lt Vp))
    have h := Rat.mul_le_mul_of_nonneg_left w' (Rat.mul_nonneg
      (Rat.mul_nonneg S0 S0) (by decide +kernel : (0:Rat)≤2⁻¹))
    apply Rat.le_of_mul_le_mul_right _ Vp
    simp only [Rat.div_def] at *
    grind only

end BHPT.PathCase.StageG
