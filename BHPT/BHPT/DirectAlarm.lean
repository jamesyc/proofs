module
public import BHPT.DirectReceipt

@[expose] public section

/-! The actual simultaneous direct-tag alarm is issued from the fixed
roster, priced tags, and source vectors alone. In particular there is no
argument for the eventual labels, successful trace or completed board.
Both physical directions are summed *before* the concentration test. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open Coins Nibble PinMerge AtomDecomposition BulkSnapshot
variable {g K v c r : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)}
    {p C τ a : Rat} {good : D.Sound} {A Z : NativeAnchorState D v O E}
    {W : List (Fin g)} {tr : Trace v}

open scoped Classical in
noncomputable def pricedPulse (D : AtomDecomposition F K) (home : List (HubPlacement v g))
    (T : AnchorTags v g) (r : Nat) (z : Fin v) (f : SourceFare F) : RawValue D v O E :=
  fun Q j y =>
    (((v*v:Nat):Rat))⁻¹*
      if hk : (Q.cur.A j).1<(D j).newOrder.length then
        if watchAt home r z j ((Q.cur.A j).2.directLabels hk) then
          directFareRead D T z f j ((D j).current (Q.cur.A j).1 hk) y
        else 0
      else 0

theorem pulse_eq (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    (z : Fin v) (f : SourceFare F) :
    pulse (E:=E) (O:=O) H P r z f =
      pricedPulse D H.bank.roster ((aux P).tags H.status H.tape) r z f := rfl

def rawTogether (f h : RawValue D v O E) : RawValue D v O E :=
  fun Q i y=> f Q i y+h Q i y

theorem direct_residual_add (N : NativeAnchorRun good p A W) (f h : RawValue D v O E)
    (tr : Trace v) :
    rawResidual (rawTogether f h) N tr=rawResidual f N tr+rawResidual h N tr := by
  induction N generalizing tr with
  | finish => simp only [rawResidual,Rat.zero_add]
  | draw Q i tail hk row next ih =>
    cases tr with
    | nil => simp only [rawResidual,Rat.zero_add]
    | cons u U =>
      unfold rawResidual
      split
      · rename_i live
        rw [ih u live U]
        have m : rowMean row (rawTogether f h Q i)=
            rowMean row (f Q i)+rowMean row (h Q i) :=
          reveal_average_add (fixedRow row) [] _ _
        rw [m]
        simp only [rawTogether]
        grind
      exact (Rat.zero_add 0).symm

variable {t : Nat} {L : Fin g→Nat}
    (base : U.Costed t v L) (dom : D.Recrop U) (home : List (HubPlacement v g))
    (T : AnchorTags v g) (bound : T.Bounded C) (a0 : 0≤a)
    {f h : SourceFare F} (under : Scaffold.Under f (U.tariff []) a)
    (other : Scaffold.Under h (U.tariff []) a)

include base dom bound under a0 in
theorem priced_pulse_bound (r : Nat) (z : Fin v)
    (Q : NativeAnchorState D v O E) (j : Fin g) (y : Fin v) :
    Box (pricedPulse D home T r z f Q j y)
      (a*C^3/((v*v:Nat):Rat)*(nextSourcePrice (U.tariff [.direct]) Q j:Rat)) := by
  have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have n := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0)))
  have n0 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg a0 (Rat.pow_nonneg
    (n:=3) c0)) n) (Rat.natCast_nonneg (a:=nextSourcePrice (U.tariff [.direct]) Q j))
  have null : Box 0 (a*C^3/((v*v:Nat):Rat)*(nextSourcePrice (U.tariff [.direct]) Q j:Rat)) :=
    ⟨by change 0≤a*C^3/((v*v:Nat):Rat)*(nextSourcePrice (U.tariff [.direct]) Q j:Rat) at n0
        grind,n0⟩
  unfold pricedPulse
  split
  · rename_i hk
    split
    · have pay := (show Box (((v*v:Nat):Rat))⁻¹ (((v*v:Nat):Rat))⁻¹ from ⟨by grind,Rat.le_refl⟩).mul
        ((direct_fare_price z base dom bound under a0).column j ((D j).current _ hk) y)
      rw [next_source_at _ j hk,Rat.div_def,show a*C^3*(((v*v:Nat):Rat))⁻¹*
        (U.tariff [.direct] j ((D j).current (Q.cur.A j).1 hk):Rat) =
        (((v*v:Nat):Rat))⁻¹*((U.tariff [.direct] j ((D j).current (Q.cur.A j).1 hk):Rat)*(a*C^3))
        by grind]
      exact pay
    rw [Rat.mul_zero]
    exact null
  rw [Rat.mul_zero]
  exact null

noncomputable def jointPulse (D : AtomDecomposition F K) (home : List (HubPlacement v g))
    (T : AnchorTags v g) (r : Nat) (e : Edge v) (f h : SourceFare F) : RawValue D v O E :=
  rawTogether (pricedPulse D home T r e.high f) (pricedPulse D home T r e.low h)

include base dom bound under other a0 in
theorem joint_pulse_bound (r : Nat) (e : Edge v)
    (Q : NativeAnchorState D v O E) (j : Fin g) (y : Fin v) :
    Box (jointPulse D home T r e f h Q j y)
      (2*(a*C^3)/((v*v:Nat):Rat)*(nextSourcePrice (U.tariff [.direct]) Q j:Rat)) := by
  have h₁ := priced_pulse_bound base dom home T bound a0 under r e.high Q j y
  have h₂ := priced_pulse_bound base dom home T bound a0 other r e.low Q j y
  rw [show 2*(a*C^3)/((v*v:Nat):Rat)*(nextSourcePrice (U.tariff [.direct]) Q j:Rat)=
    a*C^3/((v*v:Nat):Rat)*(nextSourcePrice (U.tariff [.direct]) Q j:Rat)+
    a*C^3/((v*v:Nat):Rat)*(nextSourcePrice (U.tariff [.direct]) Q j:Rat)
    by simp only [Rat.div_def];grind]
  exact h₁.add h₂

variable (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (fit : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48) (τ0 : 0<τ)
    (large : nativeSignedCutoff 4 τ (BulkPulse.levy 24 48 (2*(a*C^3)))≤v)

noncomputable def directNotice (r : Nat) (e : Edge v) : N.Alarm where
  fail _ t := decide (τ≤rawResidual (jointPulse D home T r e f h) N t)
  cost := BulkPulse.fee v 4
  upper := by
    have c0 := Rat.le_trans (by decide : (0:Rat)≤1) bound.one
    have q0 : 0≤2*(a*C^3) := Rat.mul_nonneg (by decide) (Rat.mul_nonneg a0 (Rat.pow_nonneg c0))
    have lv := (native_log_room _ _ _ _ large).1
    have lv' : 0<v.log2 := Nat.lt_of_lt_of_le (by decide) lv
    have tail := N.native_signed_source_dyadic bal 4 τ (BulkPulse.levy 24 48 (2*(a*C^3)))
      (2*(a*C^3)/((v*v:Nat):Rat)) τ0 (BulkPulse.levy0 _ _ q0) (ratio_nonneg q0 fit.unit_pos)
      large _ _ (joint_pulse_bound base dom home T bound a0 under other r e)
      (BulkPulse.peak_price dom fit q0 lv') (BulkPulse.square_price N bal dom fit q0 lv')
    have d : 0<(2:Rat)^dyadicOrder v 4 := Rat.pow_pos (by decide)
    apply Rat.le_of_mul_le_mul_right _ d
    rw [BulkPulse.fee,Rat.div_mul_cancel (Rat.ne_of_gt d),Rat.mul_comm]
    exact tail

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
