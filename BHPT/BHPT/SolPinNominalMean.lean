module
public import BHPT.SolPinDirectionPaint
public import BHPT.PinConditionalNormalize

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinColor Binary PinSample
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M)

noncomputable def numerator (q : SignedSource H) (h : {h // h∈H}) : Rat :=
  ((B.fibre h).bank.map (fun k=>((List.finRange h.val.pins).map
    (fun j=>q h j (B.copyName k).tip)).sum)).sum

noncomputable def nominalMean (q : SignedSource H) : Rat :=
  (H.attach.map fun h=>B.numerator q h/(h.val.pins:Rat)).sum

theorem signed_mean_fraction (q : SignedSource H) :
    B.signedSourceMean q=
      (H.attach.map fun h=>B.numerator q h/((B.fibre h).bank.length:Rat)).sum := by
  rw [B.signed_mean_grouped]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  unfold numerator
  simp only [Rat.div_def,Rat.mul_comm _ (((B.fibre h).bank.length:Rat)⁻¹),rat_sum_map_scale]

/-- The empirical denominator penalty is charged against an
absolute numerator envelope, never by multiplying a per-hub error
by the total number of pin ranks. -/
theorem signed_mean_from_nominal (q : SignedSource H) (ζ η : Rat)
    (z0 : 0≤ζ) (e0 : 0≤η) (e1 : η≤1/2)
    (pins : ∀ h : {h // h∈H},0<h.val.pins)
    (count : ∀ h : {h // h∈H},Box (((B.fibre h).bank.length:Rat)-(1+ζ)*(h.val.pins:Rat))
      (η*((1+ζ)*(h.val.pins:Rat))))
    (amp : {h // h∈H}→Rat)
    (bound : ∀ h,Box (B.numerator q h) (amp h)) :
    Box (B.signedSourceMean q-(1+ζ)⁻¹*B.nominalMean q)
      (2*η*((H.attach.map fun h=>amp h/((1+ζ)*(h.val.pins:Rat))).sum)) := by
  rw [B.signed_mean_fraction]
  have gap : 0<1+ζ := by grind
  have r := all_denominators_replacement H.attach (fun h=>(1+ζ)*(h.val.pins:Rat))
    (fun h=>((B.fibre h).bank.length:Rat)) (B.numerator q) amp η e0 e1
    (fun h _=>Rat.mul_pos gap (Rat.natCast_pos.mpr (pins h))) (fun h _=>count h) (fun h _=>bound h)
  have nom : (H.attach.map fun h=>B.numerator q h/((1+ζ)*(h.val.pins:Rat))).sum=
      (1+ζ)⁻¹*B.nominalMean q := by
    unfold nominalMean
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    simp only [Rat.div_def,Rat.inv_mul_rev]
    grind
  rwa [nom] at r

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
