module
public import BHPT.PhysicalPinThreshold

@[expose] public section

/-! Lower alarms for weighted ordered pin credits, registered on the
existing joint injection. The moment uses exact labels and the actual
one-host incidence of each fibre. -/
namespace BHPT.AtomPrep.PinMerge.FrozenHubCopies
open Coins Nibble PinColor Binary PinSample
variable {v g : Nat} {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
    (B : FrozenHubCopies H M) (w : SourceWeights H)
    {b m : Nat} (b0 : 0<b) (m0 : 0<m) (lim : ∀ h j,w h j≤b)

noncomputable def weightedFloorAlarm (y : Fin v) : Alarm B.stock where
  signal q := decide (fibreSum ((B.fixedScores w y).map Prod.snd) q <
    b*chordThreshold (B.fixedDrift w y) b m (dyadicOrder v 4))
  cost := ((2:Rat)^dyadicOrder v 4)⁻¹
  rare := by
    have p := weighted_chord_tail (B.fixedScores w y) b m (dyadicOrder v 4) b0 m0 (by
      intro f hf L law
      obtain ⟨h,_,rfl⟩ := List.mem_map.mp hf
      exact B.fixed_credit_width h (w h) y L law b (lim h))
    rw [B.fixed_stock,B.fixed_drift] at p
    exact p

noncomputable def weightedFloorAlarms : List (Alarm B.stock) :=
  (List.finRange v).map (B.weightedFloorAlarm w b0 m0 lim)

theorem weighted_floor_price (large : 6≤v) :
    ((B.weightedFloorAlarms w b0 m0 lim).map Alarm.cost).sum<1/128 := by
  have pow : 128*v≤v^4 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by decide : 128≤6^3) (Nat.pow_le_pow_left large _))
  have h := Rat.natCast_lt_natCast.mpr (pin_retention_few v 4 (128*v) pow)
  rw [Rat.natCast_pow,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_ofNat] at h
  have p : 0<(2:Rat)^dyadicOrder v 4 := Rat.pow_pos (by decide)
  have w' := Rat.mul_lt_mul_of_pos_right h (Rat.inv_pos.mpr p)
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt p)] at w'
  simp only [weightedFloorAlarms,weightedFloorAlarm,List.map_map,Function.comp_def,
    rat_sum_const,List.length_finRange]
  grind

def chordFee (v b m : Nat) (D : Rat) : Rat :=
  ((b*(m*dyadicOrder v 4+2):Nat):Rat)+D/((m:Rat)+1)

theorem weighted_floor_paid {q : List (List B.Copy)}
    (pass : ∀ a∈B.weightedFloorAlarms w b0 m0 lim,a.signal q=false)
    (y : Fin v) {D : Rat} (up : B.fixedDrift w y≤D) :
    B.fixedDrift w y≤(fibreSum ((B.fixedScores w y).map Prod.snd) q:Rat)+chordFee v b m D := by
  have c := pass _ (List.mem_map_of_mem (f:=B.weightedFloorAlarm w b0 m0 lim)
    (List.mem_finRange y))
  have lb := Rat.natCast_le_natCast.mpr (Nat.le_of_not_lt (of_decide_eq_false c))
  have g := (chord_threshold (B.fixedDrift w y) b m (dyadicOrder v 4) b0).2
  have mp : 0<(m:Rat)+1 := by have u := Rat.natCast_nonneg (a:=m);grind only
  have carry := Rat.mul_le_mul_of_nonneg_right up (Rat.le_of_lt (Rat.inv_pos.mpr mp))
  rw [Rat.div_def] at g
  unfold chordFee
  rw [Rat.div_def]
  grind only

end BHPT.AtomPrep.PinMerge.FrozenHubCopies
