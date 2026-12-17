module
public import BHPT.TerminalNativeMark
public import BHPT.AtomBulkFinishShorePin

@[expose] public section

/-! An original protected slot at another physical host is a fresh
coordinate for a native pin-winner forecast. The mean is computed
before the merge and not conditioned on eventual selection. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat}

theorem BulkWinner.protected_other_mean (P : BulkPaint v g c) (p q : Rat)
    (law : P.keepRate=shoreKeep p q) (h : HubPlacement v g) (y z : Fin v)
    (away : z≠y) (tag : Fin c) :
    expectation P.keepRate (allNativePorts v g) (fun k =>
      (BulkWire.early P (BulkWinner.wire h y tag)).eval k*
        indicator (!(k (guestSlotPort h.guest z)))) =
    BulkWire.prediction P (BulkWinner.wire h y tag)*(1-q) := by
  let w := BulkWinner.wire h y tag
  let X := BulkWire.early P w
  let t := guestSlotPort h.guest z
  let U := allNativePorts v g
  have out : t∉X.addresses := by
    change t∉(BulkWire.early P w).addresses
    rw [BulkWire.early_support]
    exact other_slot_not_in_forecast P.bank h.guest h.guest y z away
  have mark : Reads [t] (fun k => indicator (!(k t))) := by
    intro k l agree
    change indicator (!(k t))=indicator (!(l t))
    rw [agree t (by simp)]
  change expectation P.keepRate U (fun k=>X.eval k*indicator (!(k t)))=_
  rw [disjoint_reads_product P.keepRate U X.addresses [t] (addresses_nodup ..)
    (fun a _ => address_mem a) (fun a m => by
      simp only [List.mem_singleton] at m
      subst a
      exact out) _ _ X.reads mark]
  have bit : expectation P.keepRate U (fun k => indicator (!(k t)))=1-q := by
    simp only [indicator_complement,expectation_sub,exp_const]
    rw [coin_address_mean U P.keepRate (addresses_nodup ..) t (address_mem t),law]
    rfl
  rw [bit]
  rfl

end BHPT.AtomPrep.PinMerge
