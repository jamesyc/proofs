module
public import BHPT.SolPinNominalMean

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinColor Binary PinSample TerminalMoments
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M)

theorem pin_count_nominal_box (ζ : Rat) (z0 : 0≤ζ)
    (ceiling : ∀ h : {h // h∈H},((B.fibre h).bank.length:Rat)≤(1+2*ζ)*(h.val.pins:Rat))
    (h : {h // h∈H}) :
    Box (((B.fibre h).bank.length:Rat)-(1+ζ)*(h.val.pins:Rat))
      (ζ*((1+ζ)*(h.val.pins:Rat))) := by
  have low := Rat.natCast_le_natCast.mpr (B.fibre h).enough
  change (h.val.pins:Rat)≤((B.fibre h).bank.length:Rat) at low
  have hi := ceiling h
  have s := Rat.mul_nonneg (Rat.mul_nonneg z0 z0) (Rat.natCast_nonneg (a:=h.val.pins))
  exact ⟨by grind,by grind⟩

theorem signed_pin_paint_transfer (q : SignedSource H) (ζ drift rounding debit nominal estimate target guard : Rat)
    (v0 : 0<v) (z0 : 0≤ζ)
    (det : Box (B.signedSourceMean q-(1+ζ)⁻¹*B.nominalMean q) drift)
    (paint : Box ((v:Rat)⁻¹*B.nominalMean q-estimate) nominal)
    (center : Box (estimate-(v:Rat)⁻¹*((1+ζ)*target)) rounding)
    (guarded : Box (guard-target) debit) :
    Box (B.signedSourceMean q-guard) (drift+(v:Rat)*(nominal+rounding)+debit) := by
  have k0 : 0<1+ζ := by grind
  have ki : 0≤(1+ζ)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr k0)
  have vR := Rat.natCast_pos.mpr v0
  have e := paint.add center
  have f := (show Box ((1+ζ)⁻¹*(v:Rat)) ((v:Rat)) from by
    have k := Rat.mul_le_mul_of_nonneg_left (show (1:Rat)≤1+ζ by grind) ki
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt k0),Rat.mul_one] at k
    have b := Rat.mul_le_mul_of_nonneg_right k (Rat.natCast_nonneg (a:=v))
    rw [Rat.one_mul] at b
    exact ⟨by have p := Rat.mul_nonneg ki (Rat.natCast_nonneg (a:=v)); grind,b⟩).mul e
  have vi := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt vR)
  have zv := Rat.inv_mul_cancel (1+ζ) (Rat.ne_of_gt k0)
  have fa : Box ((1+ζ)⁻¹*B.nominalMean q-target) ((v:Rat)*(nominal+rounding)) :=
    ⟨by have h := f.1; grind,by have h := f.2; grind⟩
  have last := (det.add fa).sub guarded
  exact ⟨by have h := last.1; grind,by have h := last.2; grind⟩

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
