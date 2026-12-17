module
public import BHPT.AtomBulkFinishTipCopy
public import BHPT.AtomDecompAFguard

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkSelection
open Coins Nibble PinColor PinSample Binary TerminalMoments
variable {v g c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
    {O : BulkHubOffer P H} (W : BulkSelection O)

theorem native_selected_quota_bound (h : {h // h∈H}) :
    ((nativeHubSelectedCopies P.bank P.rounds W.d W.k W.ω h.val).length:Rat)≤
      (1+2*W.ζ)*(h.val.pins:Rat) := by
  rw [native_hub_selected_copies_length]
  have p := Rat.natCast_pos.mpr (O.active h.val h.property)
  have h' := W.upper h.val h.property
  have b := Rat.mul_le_mul_of_nonneg_right h' (Rat.le_of_lt p)
  have eq := Rat.inv_mul_cancel (h.val.pins:Rat) (Rat.ne_of_gt p)
  grind

include W in
theorem slot_self_blocked (h : HubPlacement v g) : O.mask h h.site=false := by
  rw [W.mask]
  exact decide_eq_false (fun x=>x List.mem_cons_self)

theorem slot_guard_budget (D₀ D₁ s : Nat) (deg : ∀ x,(rosterIncidence H x).length≤D₀)
    (edges : ∀ h∈H,(oldNeighbors W.old h.site).length≤D₁)
    (skel : ∀ i,(W.sk i).length≤s) (h : {h // h∈H}) :
    anchorReject (O.mask h.val)≤W.guardCap D₀ D₁ s := by
  rw [W.mask]
  exact Nat.le_trans (pin_reject_credit H W.old W.sk W.Z W.radius h.val)
    (W.guard_limit deg edges skel h)

end BHPT.AtomPrep.PinMerge.BulkSelection
