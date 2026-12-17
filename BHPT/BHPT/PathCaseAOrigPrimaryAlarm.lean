module
public import BHPT.PhysicalNegativeMenu
public import BHPT.PathCaseAOrigDrift

@[expose] public section

/-! Two negative alarms for each host: the actual primary weight
and its adaptive predecessor exposure. The paint and roster are
fixed beforehand, the predecessor labels are read at the true prefix. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v w t c₀ : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (R : D.Expansion) {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C τ : Rat} {good : U.Sound} {A Z : NativeAnchorState U v O E}
    {W : List (Fin g)} {tr : Trace v} {L M : Fin g→Nat}
    (cost : D.Costed w v M) (base : U.Costed t v L) (dom : D.Recrop U)
    (price : U.RowPrice (U.tariff []) v v (5*K) (12*v))
    (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    (r : Nat) (home : List (HubPlacement v g)) (T : AnchorTags v g) (bound : T.Bounded C)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (p0 : 0≤p) (rate : (v:Rat)*p≤(c₀:Rat)) (τ0 : 0<τ)
    (lh : nativeSignedCutoff 4 τ (pairCharge (5*K) c₀ 1)≤v)
    (ld : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (1*C^3))≤v)

noncomputable def originalLowerHost (z : Fin v) : N.Alarm where
  fail _ tr := decide ((v:Rat)*τ≤rawResidual (flipRaw (primaryHostValue R.primaryWeight z)) N tr)
  cost := BulkPulse.fee v 4
  upper := by
    have h := N.lower_host_tail bal (path_recrop_refl U) R.primaryWeight (primary_fit cost dom R z price) τ0 p0 rate lh z
    have d : 0<(2:Rat)^dyadicOrder v 4 := Rat.pow_pos (by decide)
    apply Rat.le_of_mul_le_mul_right _ d
    rw [BulkPulse.fee,Rat.div_mul_cancel (Rat.ne_of_gt d),Rat.mul_comm]
    exact h

noncomputable def originalLowerDirect (z : Fin v) : N.Alarm where
  fail _ tr := decide (τ≤rawResidual (flipRaw
    (pricedPulse U home T r z (asFare R.primaryWeight))) N tr)
  cost := BulkPulse.fee v 4
  upper := by
    have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
    have q0 : 0≤1*C^3 := Rat.mul_nonneg (by decide) (Rat.pow_nonneg c0)
    have lv := (native_log_room _ _ _ _ ld).1
    have lv' : 0<v.log2 := Nat.lt_of_lt_of_le (by decide) lv
    have h : Scaffold.Under (asFare R.primaryWeight) (U.tariff []) 1 := by
      intro i x
      rw [Rat.one_mul]
      exact ⟨Rat.natCast_nonneg,Rat.natCast_le_natCast.mpr (primary_priced cost dom R z i x)⟩
    have tail := N.native_signed_source_dyadic bal 4 τ (BulkPulse.levy 24 48 (1*C^3))
      (1*C^3/((v*v:Nat):Rat)) τ0 (BulkPulse.levy0 _ _ q0) (ratio_nonneg q0 fit.unit_pos)
      ld (flipRaw (pricedPulse U home T r z (asFare R.primaryWeight))) (U.tariff [.direct])
      (fun Q j y=> (priced_pulse_bound base (path_recrop_refl U) home T bound (by decide) h r z Q j y).neg)
      (BulkPulse.peak_price (path_recrop_refl U) fit q0 lv') (BulkPulse.square_price N bal (path_recrop_refl U) fit q0 lv')
    have d : 0<(2:Rat)^dyadicOrder v 4 := Rat.pow_pos (by decide)
    apply Rat.le_of_mul_le_mul_right _ d
    rw [BulkPulse.fee,Rat.div_mul_cancel (Rat.ne_of_gt d),Rat.mul_comm]
    exact tail

noncomputable def originalLowerMenu : List N.Alarm :=
  ((List.finRange v).map (N.originalLowerHost R cost dom price bal p0 rate τ0 lh))++
    ((List.finRange v).map (N.originalLowerDirect R cost base dom fit r home T bound bal τ0 ld))

theorem originalLower_cost (v2 : 2≤v) :
    ((N.originalLowerMenu R cost base dom price fit r home T bound bal p0 rate τ0 lh ld).map
      Alarm.cost).sum<1/8 := by
  have h : 4≤v*v := Nat.le_trans (by decide : 4≤2*2) (Nat.mul_le_mul v2 v2)
  have n : 4*v≤v^4 := by
    rw [show 4=2+2 from rfl,Nat.pow_add,Nat.pow_two]
    exact Nat.mul_le_mul h (Nat.le_mul_of_pos_right v (Nat.lt_of_lt_of_le (by decide) v2))
  have b := dyadic_union_budget v 4 (4*v) v2 n
  rw [Rat.natCast_mul,Rat.natCast_ofNat,dyadicLoss] at b
  simp only [originalLowerMenu,originalLowerHost,originalLowerDirect,List.map_append,List.sum_append,
    List.map_map,Function.comp_def,rat_sum_const,List.length_finRange,BulkPulse.fee,Rat.div_def]
  simp only [Rat.div_def] at b
  grind

theorem originalLower_paid
    (pass : ∀ a∈N.originalLowerMenu R cost base dom price fit r home T bound bal p0 rate τ0 lh ld,
      a.fail Z tr=false) (z : Fin v) :
    -(2*τ*(v:Rat)^2) ≤
      (v:Rat)*rawResidual (primaryHostValue R.primaryWeight z) N tr+
      (v:Rat)^2*rawResidual (pricedPulse U home T r z (asFare R.primaryWeight)) N tr := by
  have a := pass _ (List.mem_append_left _ (List.mem_map_of_mem
    (f:=N.originalLowerHost R cost dom price bal p0 rate τ0 lh) (List.mem_finRange z)))
  have b := pass _ (List.mem_append_right _ (List.mem_map_of_mem
    (f:=N.originalLowerDirect R cost base dom fit r home T bound bal τ0 ld) (List.mem_finRange z)))
  have c : ¬ (v:Rat)*τ≤rawResidual (flipRaw (primaryHostValue R.primaryWeight z)) N tr :=
    of_decide_eq_false a
  have d : ¬ τ≤rawResidual (flipRaw (pricedPulse U home T r z (asFare R.primaryWeight))) N tr :=
    of_decide_eq_false b
  rw [flip_raw] at c d
  have p₁ := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.not_le.mp c))
    (Rat.natCast_nonneg (a:=v))
  have p₂ := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (Rat.not_le.mp d))
    (Rat.pow_nonneg (n:=2) (Rat.natCast_nonneg (a:=v)))
  grind only

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
