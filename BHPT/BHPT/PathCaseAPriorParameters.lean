module
public import BHPT.PathCaseAPriorFee
public import BHPT.BinaryParameters

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble TerminalMoments

def priorOldScale (C : Rat) : Rat := 7+288*C^4+48*C*C

def priorLinkRate (a C : Rat) : Rat := a/(800*(1+priorOldScale C))

def priorPrecision (a C f h b : Rat) : Rat :=
  priorLinkRate a C/(4*(1+(3+f⁻¹*(2*b+h))+(3+48*b+48*h)))

theorem prior_precision_pos (a C f h b : Rat)
    (a0 : 0<a) (C0 : 0≤C) (f0 : 0<f) (h0 : 0≤h) (b0 : 0≤b) :
    0<priorLinkRate a C ∧ 0<priorPrecision a C f h b := by
  have k := Rat.pow_nonneg (n:=4) C0
  have l := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤48) C0) C0
  have n := Rat.mul_nonneg (by decide : (0:Rat)≤288) k
  have e : 0<800*(1+priorOldScale C) := by unfold priorOldScale;grind only
  have u := Rat.mul_pos a0 (Rat.inv_pos.mpr e)
  have q := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr f0))
    (Rat.add_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) b0) h0)
  have r := Rat.mul_nonneg (by decide : (0:Rat)≤48) b0
  have r' := Rat.mul_nonneg (by decide : (0:Rat)≤48) h0
  have p : 0<4*(1+(3+f⁻¹*(2*b+h))+(3+48*b+48*h)) := by grind only
  exact ⟨u,Rat.mul_pos u (Rat.inv_pos.mpr p)⟩

/-- A single K-independent precision for actual prior paint, pin
inflation and old direct-link error. Only the dyadic and sparse parts
still require large host order. -/
theorem prior_precision_spec (a C f h b δ e ζ τ rounding : Rat)
    (a0 : 0<a) (a1 : a≤1) (C0 : 0≤C) (f0 : 0<f) (h0 : 0≤h) (b0 : 0≤b)
    (δs : δ≤priorPrecision a C f h b) (es : e≤priorPrecision a C f h b)
    (zs : ζ≤priorPrecision a C f h b) (ts : τ≤priorLinkRate a C)
    (round : rounding≤priorLinkRate a C/4) :
    3*δ+48*b*e≤a/2000 ∧ ζ*(48*h)≤a/2000 ∧ ζ≤1 ∧
    3*δ+f⁻¹*2*b*e+rounding+ζ*(f⁻¹*h)≤priorLinkRate a C/2 ∧
    6*δ+288*C^4*e+48*(C*C*priorLinkRate a C)+τ≤a/800 := by
  let E := priorLinkRate a C
  let T := priorPrecision a C f h b
  let L := 3+f⁻¹*(2*b+h)
  let P := 3+48*b+48*h
  have E0 := (prior_precision_pos a C f h b a0 C0 f0 h0 b0).1
  have T0 := (prior_precision_pos a C f h b a0 C0 f0 h0 b0).2
  have fb := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr f0)) b0
  have fh := Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr f0)) h0
  have pb := Rat.mul_nonneg (by decide : (0:Rat)≤48) b0
  have ph := Rat.mul_nonneg (by decide : (0:Rat)≤48) h0
  have L0 : 0≤L := by unfold L;grind only
  have P0 : 0≤P := by unfold P;grind only
  have cap : T*(1+L+P)=E/4 := by
    have s : 0<4*(1+L+P) := Rat.mul_pos (by decide) (by grind only)
    have r := Rat.div_mul_cancel (a:=E) (Rat.ne_of_gt s)
    change T*(4*(1+L+P))=E at r
    simp only [Rat.div_def]
    grind only
  have te : T≤E/4 := by
    have p := Rat.mul_nonneg (Rat.le_of_lt T0) (Rat.add_nonneg L0 P0)
    grind only
  have tL : T*L≤E/4 := by
    have p := Rat.mul_nonneg (Rat.le_of_lt T0) (Rat.add_nonneg (by decide : (0:Rat)≤1) P0)
    grind only
  have tP : T*P≤E/4 := by
    have p := Rat.mul_nonneg (Rat.le_of_lt T0) (Rat.add_nonneg (by decide : (0:Rat)≤1) L0)
    grind only
  have U := Rat.pow_nonneg (n:=4) C0
  have U' := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤48) C0) C0
  have U'' := Rat.mul_nonneg (by decide : (0:Rat)≤288) U
  have w : 0<800*(1+priorOldScale C) := by unfold priorOldScale;grind only
  have ec := Rat.div_mul_cancel (a:=a) (Rat.ne_of_gt w)
  change E*(800*(1+priorOldScale C))=a at ec
  have E8 : E≤a/6400 := by
    have h : 6400≤800*(1+priorOldScale C) := by unfold priorOldScale;grind only
    have q := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt E0)
    rw [ec] at q
    apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<6400)
    rw [Rat.div_mul_cancel (by decide)]
    exact q
  change δ≤T at δs
  change e≤T at es
  change ζ≤T at zs
  change τ≤E at ts
  change rounding≤E/4 at round
  have d := Rat.mul_le_mul_of_nonneg_left δs (by decide : (0:Rat)≤3)
  have s := Rat.mul_le_mul_of_nonneg_left es pb
  have z := Rat.mul_le_mul_of_nonneg_left zs ph
  have sb := Rat.mul_le_mul_of_nonneg_left es (Rat.mul_nonneg (by decide : (0:Rat)≤2) fb)
  have zh := Rat.mul_le_mul_of_nonneg_left zs fh
  have qe : (6:Rat)*δ≤6*E := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans δs (by grind only)) (by decide)
  have pe : 288*C^4*e≤288*C^4*E :=
    Rat.mul_le_mul_of_nonneg_left (Rat.le_trans es (by grind only)) U''
  have oldExact : E*(1+priorOldScale C) = a/800 := by
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<800)
      rw [Rat.div_mul_cancel (by decide)]
      rw [show E*(1+priorOldScale C)*800=E*(800*(1+priorOldScale C)) by grind only,ec]
      exact Rat.le_refl
    · apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<800)
      rw [Rat.div_mul_cancel (by decide)]
      rw [show E*(1+priorOldScale C)*800=E*(800*(1+priorOldScale C)) by grind only,ec]
      exact Rat.le_refl
  change 3*δ+48*b*e≤a/2000 ∧ ζ*(48*h)≤a/2000 ∧ ζ≤1 ∧
    3*δ+f⁻¹*2*b*e+rounding+ζ*(f⁻¹*h)≤E/2 ∧
    6*δ+288*C^4*e+48*(C*C*E)+τ≤a/800
  have errP : 3*δ+48*b*e≤T*P := by
    unfold P
    have p := Rat.mul_nonneg (Rat.le_of_lt T0) ph
    grind only
  have inflate : ζ*(48*h)≤T*P := by
    unfold P
    have p := Rat.mul_nonneg (Rat.le_of_lt T0) (Rat.add_nonneg (by decide : (0:Rat)≤3) pb)
    grind only
  have errL : 3*δ+f⁻¹*2*b*e+ζ*(f⁻¹*h)≤T*L := by
    unfold L
    grind only
  have wide : T*P≤a/2000 := by
    apply Rat.le_trans tP
    simp only [Rat.div_def] at E8 ⊢
    grind only
  refine ⟨Rat.le_trans errP wide,Rat.le_trans inflate wide,?_,?_,?_⟩
  · simp only [Rat.div_def] at E8 te ⊢
    grind only
  · simp only [Rat.div_def] at tL round ⊢
    grind only
  unfold priorOldScale at oldExact
  have E0' : 0≤E := Rat.le_of_lt E0
  simp only [Rat.div_def] at oldExact ⊢
  grind only

end BHPT.AtomPrep.PinMerge
