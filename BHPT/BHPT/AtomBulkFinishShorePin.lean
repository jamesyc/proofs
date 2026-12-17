module
public import BHPT.AtomBulkFinishTipRole
public import BHPT.AtomBulkExposureShore

@[expose] public section

/-! # Two protection rates on the mixed pin catalogue

The slot exclusion in P is intentionally much larger than the
physical protection.  The entrance probability of an actual pin
copy is the product of the two different endpoint keep rates.
No averaging of the rates would give this identity.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat} {P : BulkPaint v g c} {H : List (HubPlacement v g)}

theorem shore_uniform {p : Rat} (keep : P.keepRate=fun _ => p) :
    P.keepRate=shoreKeep p p := by
  funext i
  rw [keep]
  cases i <;> rfl

theorem BulkWire.pin_mean_shore (P : BulkPaint v g c) (p q : Rat) (keep : P.keepRate=shoreKeep p q)
    (u : NativePort v g) (b : Fin c) (t : BulkLine v g→Bool) (role : ∀ x,t x=true→touch u x) :
    prediction P (.pin u b t role)=p*q*allow P (.pin u b t role) := by
  unfold prediction allow
  rw [keep]
  change expectation (shoreKeep p q) (allNativePorts v g) (P.bank.forecast P.rounds t) =
      p*q*P.bank.forecast P.rounds t (fun _ => true)
  unfold PinBank.forecast PinColor.forecast
  rw [expectation_sum,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  exact protected_entry_law_shore _ (addresses_nodup ..) e (address_mem _) (address_mem _) p q _ _

theorem BulkWinner.mean_le_shore (P : BulkPaint v g c) (h : HubPlacement v g) (y : Fin v) (tag : Fin c)
    (p q : Rat) (keep : P.keepRate=shoreKeep p q) (p1 : p≤1) (q0 : 0≤q) (q1 : q≤1) :
    BulkWire.prediction P (wire h y tag)≤BulkWire.allow P (wire h y tag) := by
  have eq := BulkWire.pin_mean_shore P p q keep (guestSlotPort h.guest y) tag
    (test h y) (local_test h y)
  unfold wire
  rw [eq]
  have x := Rat.mul_le_mul_of_nonneg_right p1 q0
  rw [Rat.one_mul] at x
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans x q1)
    (BulkWire.allow_nonneg P (wire h y tag))
  rw [Rat.one_mul] at b
  exact b

namespace BulkHubOffer
variable (A : BulkHubOffer P H)

theorem expected_shore (h : HubPlacement v g) (m : h∈H) (y : Fin v) (tag : Fin c)
    (pA pB ζ : Rat) (keep : P.keepRate=shoreKeep pA pB) (a0 : 0<pA) (a1 : pA≤1) (b0 : 0<pB) (b1 : pB≤1)
    (z : 0≤1+ζ) (scale : P.bank.scale=inflationPair pA pB ζ) :
    Box (BulkWire.prediction P (BulkWinner.wire h y tag)-
      (1+ζ)*targetCredit A.mask (rosterBase A.profile) h y)
      (1/((2^P.rounds:Nat):Rat)) := by
  have b := pin_bank_protected_mean_error_shore P.bank P.rounds pA pB ζ a0 a1 b0 b1 z scale
    (BulkWinner.test h y) (allNativePorts v g) (addresses_nodup ..)
    (fun _ _ => address_mem _)
  rw [A.fee_identity h m y] at b
  have q := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (A.singleton h y))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr
      (Nat.pow_pos (n := P.rounds) (by decide : 0<2)))))
  unfold BulkWire.prediction
  rw [keep]
  exact b.weaken q

end BulkHubOffer
end BHPT.AtomPrep.PinMerge
