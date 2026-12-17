module
public import BHPT.AtomBulkFinishTipCopy
public import BHPT.AtomBulkFinishPost
public import BHPT.AtomDecompYdraw

@[expose] public section

/-! Finite-bank linearity. The bank need not be a singleton and
there is deliberately no restriction to the first `pins` elements. -/
namespace BHPT.AtomPrep.PinMerge.BulkSelection
open Coins Nibble PinColor Binary
variable {g v c : Nat} {H : List (HubPlacement v g)} {P : BulkPaint v g c}
    {A : BulkHubOffer P H} (D : BulkSelection A) (h : {h // h∈H})

theorem bank_pos : 0 < (D.stock.fibre h).bank.length :=
  Nat.lt_of_lt_of_le (A.active _ h.property) (D.stock.fibre h).enough

theorem mean_const (r : Rat) : D.mean h (fun _ => r) = r := by
  unfold mean
  dsimp only
  rw [rat_sum_const,←Rat.mul_assoc,Rat.inv_mul_cancel _
    (Rat.ne_of_gt (Rat.natCast_pos.mpr (D.bank_pos h))),Rat.one_mul]

theorem mean_sub (f t : Fin v→Rat) :
    D.mean h (fun u => f u-t u) = D.mean h f-D.mean h t := by
  unfold mean
  dsimp only
  rw [rat_sum_map_sub]
  grind

theorem mean_scale (b : Rat) (f : Fin v→Rat) :
    D.mean h (fun u => b*f u) = b*D.mean h f := by
  unfold mean
  dsimp only
  rw [rat_sum_map_scale]
  grind

theorem mean_sum {α : Type} (W : List α) (f : α→Fin v→Rat) :
    D.mean h (fun u => (W.map fun i => f i u).sum) =
      (W.map fun i => D.mean h (f i)).sum := by
  unfold mean
  dsimp only
  rw [rat_sum_map_swap,rat_sum_map_scale]

theorem mean_gate (b : Bool) (f : Fin v→Rat) :
    D.mean h (fun u => if b then f u else 0) = if b then D.mean h f else 0 := by
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,D.mean_const h]

end BHPT.AtomPrep.PinMerge.BulkSelection
