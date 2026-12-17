module
public import BHPT.AtomAnchorKernel

@[expose] public section

namespace BHPT.AtomPrep

open Coins Nibble
variable {v g : Nat}

theorem anchor_denom_certified (f : Fin v→Rat) (allowed : Fin v→Bool) (L η : Rat)
    (good : ∀ z,0≤f z ∧ f z≤L)
    (full : Box (anchorSum f-(v:Rat)) (η*(v:Rat)))
    (loss : η*(v:Rat)+(anchorReject allowed:Rat)*L≤(v:Rat)/2) :
    (v:Rat)/2≤anchorSum (anchorNum f allowed) := by
  have h := (anchor_denom_bounds f allowed L η good full).1
  grind

/-- Exact (A) kernel after passing the full-array and loss tests
uniformly for valid histories. No assumption of independent past
positions enters the probability bound. -/
def certifiedAnchorReveal (T : AnchorTags v g) (C η : Rat) (H : T.Bounded C) (v0 : 0<v)
    (i : Fin g) (pred : Trace v→List (Fin v)) (allowed : Trace v→Fin v→Bool)
    (noThree : ∀ h,(pred h).length≤2)
    (full : ∀ h,Box (anchorSum (T.raw i (pred h))-(v:Rat)) (η*(v:Rat)))
    (loss : ∀ h,η*(v:Rat)+(anchorReject (allowed h):Rat)*C^4≤(v:Rat)/2) :
    RevealStep v (2*C^4/(v:Rat)) :=
  actualAnchorReveal T C H v0 i pred allowed noThree (fun h =>
    anchor_denom_certified _ _ _ _ (T.raw_interval H i (pred h) (noThree h)) (full h) (loss h))

def anchorObserve (f : Fin v→Rat) (allowed : Fin v→Bool) (b : Fin v→Rat) : Rat :=
  anchorSum (fun z => anchorMeasure f allowed z*b z)

theorem anchor_obs_range (f : Fin v→Rat) (allowed : Fin v→Bool) (b : Fin v→Rat)
    (B : Rat) (good : ∀ z,0≤f z) (bnd : ∀ z,Box (b z) B)
    (den : 0<anchorSum (anchorNum f allowed)) :
    Box (anchorObserve f allowed b) B := by
  unfold anchorObserve anchorSum
  have H (z : Fin v) (_ : z∈List.finRange v) :
      Box (anchorMeasure f allowed z*b z) (anchorMeasure f allowed z*B) := by
    have pos : 0≤anchorNum f allowed z := by
      unfold anchorNum
      split
      · exact good z
      · exact Rat.le_refl
    have p : 0≤anchorMeasure f allowed z :=
      Rat.mul_nonneg pos (Rat.le_of_lt (Rat.inv_pos.mpr den))
    have a := Rat.mul_le_mul_of_nonneg_left (bnd z).1 p
    have b' := Rat.mul_le_mul_of_nonneg_left (bnd z).2 p
    exact ⟨by grind,b'⟩
  have h := sum_box (List.finRange v) _ _ H
  have e : (fun z => anchorMeasure f allowed z*B)=(fun z => B*anchorMeasure f allowed z) :=
    funext (fun _ => Rat.mul_comm _ _)
  rw [e,rat_sum_map_scale] at h
  change Box _ (B*anchorSum (anchorMeasure f allowed)) at h
  rw [anchor_measure_norm f allowed den,Rat.mul_one] at h
  exact h

theorem weighted_anchor_reject (f : Fin v→Rat) (allowed : Fin v→Bool) (b : Fin v→Rat)
    (L B : Rat) (good : ∀ z,0≤f z ∧ f z≤L) (bnd : ∀ z,Box (b z) B) :
    Box (anchorSum (anchorNum (fun z => f z*b z) (fun z => !allowed z)))
      ((anchorReject allowed:Rat)*(L*B)) := by
  unfold anchorSum anchorNum anchorReject
  rw [←sum_filter_as_ite]
  have h (z : Fin v) (_ : z∈(List.finRange v).filter (fun z => !allowed z)) :
      Box (f z*b z) (L*B) :=
    (show Box (f z) L from ⟨by have h := good z; grind,(good z).2⟩).mul (bnd z)
  have s := sum_box _ _ _ h
  rwa [rat_sum_const] at s

theorem anchor_obs_numerator (f : Fin v→Rat) (allowed : Fin v→Bool) (b : Fin v→Rat)
    (den : 0<anchorSum (anchorNum f allowed)) :
    anchorObserve f allowed b*anchorSum (anchorNum f allowed)=
      anchorSum (anchorNum (fun z => f z*b z) allowed) := by
  let D := anchorSum (anchorNum f allowed)
  have inv := Rat.inv_mul_cancel D (Rat.ne_of_gt den)
  have s : (fun z => anchorMeasure f allowed z*b z) =
      fun z => D⁻¹*anchorNum (fun z => f z*b z) allowed z := by
    funext z
    change (anchorNum f allowed z*D⁻¹)*b z=D⁻¹*anchorNum (fun z => f z*b z) allowed z
    unfold anchorNum
    cases h : allowed z <;> simp only [Bool.false_eq_true,ite_false,ite_true,Rat.zero_mul,Rat.mul_zero]
    rw [Rat.mul_comm (f z),Rat.mul_assoc]
  unfold anchorObserve
  change anchorSum _ * D=_
  rw [s]
  unfold anchorSum
  rw [rat_sum_map_scale]
  let W := (List.map (anchorNum (fun z => f z*b z) allowed) (List.finRange v)).sum
  change D⁻¹*W*D=W
  rw [Rat.mul_assoc,Rat.mul_comm W D,←Rat.mul_assoc,inv,Rat.one_mul]

/-- Quantitative loss from exposing an actual predecessor and
averaging a bounded test through its adaptively truncated row.
All exclusions are replaced by one measured mass budget. -/
theorem anchor_observe_full_error (f : Fin v→Rat) (allowed : Fin v→Bool) (b : Fin v→Rat)
    (v0 : 0<v) (L η B : Rat) (good : ∀ z,0≤f z ∧ f z≤L)
    (bnd : ∀ z,Box (b z) B)
    (full : Box (anchorSum f-(v:Rat)) (η*(v:Rat)))
    (loss : η*(v:Rat)+(anchorReject allowed:Rat)*L≤(v:Rat)/2) :
    Box (anchorObserve f allowed b-anchorSum (fun z => f z*b z)/(v:Rat))
      (η*B+2*((anchorReject allowed:Rat)*L)*B/(v:Rat)) := by
  let N : Rat := v
  let D := anchorSum (anchorNum f allowed)
  let E := anchorObserve f allowed b
  let F := anchorSum (fun z => f z*b z)
  let X := anchorSum (anchorNum (fun z => f z*b z) (fun z => !allowed z))
  let L₀ := (anchorReject allowed:Rat)*L
  have N0 : 0<N := Rat.natCast_pos.mpr v0
  have inv := Rat.mul_inv_cancel N (Rat.ne_of_gt N0)
  have inv0 : 0≤N⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr N0)
  have half := anchor_denom_certified f allowed L η good full loss
  have D0 : 0<D := by
    have h : 0<N/2 := Rat.mul_pos N0 (Rat.inv_pos.mpr (by decide))
    change N/2≤D at half
    grind
  have de := anchor_denom_bounds f allowed L η good full
  have l0 : 0≤L₀ := by
    have ll : 0≤L := match v with
      | 0 => False.elim (by omega)
      | _+1 => by have h := good ⟨0,by omega⟩; grind
    exact Rat.mul_nonneg Rat.natCast_nonneg ll
  have ED : E*D=F-X := by
    have w := anchor_obs_numerator f allowed b D0
    have z := anchor_numerator_split (fun z => f z*b z) allowed
    change E*D=anchorSum (anchorNum (fun z => f z*b z) allowed) at w
    change F=anchorSum (anchorNum (fun z => f z*b z) allowed)+X at z
    grind
  have eq : E-F/N=((N-D)*E-X)*N⁻¹ := by
    simp only [Rat.div_def]
    calc
      E-F*N⁻¹ = (N*E-F)*N⁻¹ := by grind
      _ = ((N-D)*E-X)*N⁻¹ := by
        congr 1
        grind
  have first : Box (N-D) (η*N+L₀) := by
    obtain ⟨a,b⟩ := de
    change N-η*N-L₀≤D at a
    change D≤N+η*N at b
    exact ⟨by grind,by grind⟩
  have Es : Box E B := anchor_obs_range f allowed b B (fun z => (good z).1) bnd D0
  have xs : Box X (L₀*B) := by
    have s := weighted_anchor_reject f allowed b L B good bnd
    have e : L₀*B=(anchorReject allowed:Rat)*(L*B) := Rat.mul_assoc _ _ _
    rwa [e]
  have y := ((first.mul Es).sub xs).mul (show Box N⁻¹ N⁻¹ from ⟨by grind,Rat.le_refl⟩)
  have final : ((η*N+L₀)*B+L₀*B)*N⁻¹=η*B+2*L₀*B/N := by
    simp only [Rat.div_def]
    grind
  rw [final] at y
  change Box (E-F/N) (η*B+2*L₀*B/N)
  rw [eq]
  exact y

end BHPT.AtomPrep
