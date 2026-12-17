module
public import BHPT.AtomDecompWgrid

@[expose] public section

/-! The correct moment debit is the peak times the actual sum,
not the peak squared times the number of available vertices. -/
namespace BHPT.AtomPrep.PinMerge.PinArray
open Nibble Coins PinSample.Meter
variable {v g : Nat} {H : List (HubPlacement v g)} (P : PinArray H)

def totalWidth := (H.attach.map fun h =>
    ((List.finRange h.val.pins).map (P.width h)).sum).sum

theorem total_nonneg : 0≤P.totalWidth := by
  have h := rat_sum_map_le H.attach (fun _ => 0)
    (fun x => ((List.finRange x.val.pins).map (P.width x)).sum) (by
      intro x _
      have e := rat_sum_map_le (List.finRange x.val.pins) (fun _ => 0)
        (P.width x) (fun j _ => P.positive x j)
      simpa only [rat_sum_const,Rat.mul_zero] using e)
  simpa only [rat_sum_const,Rat.mul_zero,totalWidth] using h

theorem energy {a : Rat} (big : ∀ h j,P.width h j≤a) :
    P.squareCost≤a*P.totalWidth := by
  rw [squareCost,totalWidth,←rat_sum_map_scale]
  apply rat_sum_map_le
  intro h _
  rw [←rat_sum_map_scale]
  exact rat_sum_map_le _ _ _ (fun j _ =>
    Rat.mul_le_mul_of_nonneg_right (big h j) (P.positive h j))

theorem safe_dyadic {a j t z : Rat} {N e : Nat} (z0 : 0<z) (a0 : 0≤a) (j0 : 0≤j)
    (large : signedCutoff e z (bill j t)≤N)
    (peak : ∀ h k,P.width h k≤a)
    (price : a*(N.log2:Rat)^3≤j) (total : P.totalWidth≤t) :
    P.Safe (dyadicScale N e z z0) := by
  have t0 := Rat.le_trans P.total_nonneg total
  have h16 := (start_price e z (bill j t) large).1
  have h0 : 0<(N.log2:Rat) := Rat.natCast_pos.mpr (by omega)
  obtain ⟨low,high⟩ := price_dominates j0 t0 h0 price
  obtain ⟨jump,burn⟩ := at_scale z0 (bill_nonneg j0 t0) large
  let q := dyadicScale N e z z0
  constructor
  · intro h k
    apply Rat.le_trans _ jump
    apply Rat.mul_le_mul_of_nonneg_left _ q.scale0
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (peak h k) (by decide)) low
  · have ene := Rat.le_trans (P.energy peak) (Rat.mul_le_mul_of_nonneg_left total a0)
    have p : 16*P.squareCost≤bill j t/(N.log2:Rat)^3 := by
      apply Rat.le_trans _ high
      rw [Rat.mul_assoc]
      exact Rat.mul_le_mul_of_nonneg_left ene (by decide)
    have m := Rat.mul_le_mul_of_nonneg_left p
      (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat)≤2 by decide) q.scale0) q.scale0)
    apply Rat.le_trans _ burn
    change 32*q.scale*q.scale*P.squareCost≤_
    rw [show 32*q.scale*q.scale*P.squareCost=
      2*q.scale*q.scale*(16*P.squareCost) by grind]
    exact m

end BHPT.AtomPrep.PinMerge.PinArray
