module
public import BHPT.SolSignedPinSource
public import BHPT.AtomPinSourceJoin

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinColor Binary PinSample
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M)

theorem signed_fixed_mean (w : SourceWeights H) (y : Fin v) :
    B.signedSourceMean (fun h j z=>if z=y then (w h j:Rat) else 0)=B.fixedDrift w y := by
  rw [B.signed_mean_grouped]
  unfold fixedDrift
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  let A := (B.fibre h).bank
  let K := ((A.length:Rat)⁻¹)
  let load := (Series (w h):Rat)
  have rows (q : B.Copy) :
      (((List.finRange h.val.pins).map fun j=>if (B.copyName q).tip=y then (w h j:Rat) else 0).sum)*K =
        if (B.copyName q).tip=y then load*K else 0 := by
    by_cases b : (B.copyName q).tip=y
    · simp only [ite_eq_left b,load,Orientation.series_map,cast_sum_nat,List.map_map,Function.comp_def]
    · simp only [ite_eq_right b,rat_sum_const,Rat.mul_zero,Rat.zero_mul]
  change ((A.map fun q=>_).sum)=load*(A.countP (fun k=>decide ((B.copyName k).tip=y)):Rat)*K
  rw [List.map_congr_left (fun q _=>rows q)]
  have alg : (fun k : B.Copy=>if (B.copyName k).tip=y then load*K else 0)=
      (fun k=>if decide ((B.copyName k).tip=y) then load*K else 0) := by
    funext k
    by_cases b : (B.copyName k).tip=y <;> simp [b]
  rw [alg]
  rw [←sum_filter_as_ite,rat_sum_const,List.countP_eq_length_filter]
  grind

theorem signed_fixed_actual (w : SourceWeights H) (y : Fin v)
    {L : List (List B.Copy)} (paid : Joint B.stock L) :
    B.signedSourceRead (fun h j z=>if z=y then (w h j:Rat) else 0) L=
      (fibreSum ((B.fixedScores w y).map Prod.snd) L:Rat) := by
  rw [B.signed_read_actual _ paid,B.real_fixed_score paid,cast_sum_nat,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  change _=(Series (fun j=>if ((B.allocation paid).assigned h j).tip=y then w h j else 0):Rat)
  rw [Orientation.series_map,cast_sum_nat,List.map_map]
  simp only [Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  by_cases b : ((B.allocation paid).assigned h j).tip=y <;> simp [b]

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
