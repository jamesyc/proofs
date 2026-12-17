module
public import BHPT.AtomBulkFinishItinerary

@[expose] public section

/-! # Two sides of one predeclared primary test

Guarding by the fixed original envelope makes the watch legal on every
branch, not merely on the admitted one. In particular a watch can be
defined from a seed even if no completed placement will satisfy that seed.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}


namespace BulkPulse
variable {unit base budget : Nat} {Wgt : SourceWeight F}
    {C err : Rat} {exponent : Nat}
variable (P : BulkPulse D i v)

def factor (unit : Nat) (down : Bool) : Rat :=
  if down then -((unit:Rat)⁻¹) else (unit:Rat)⁻¹

open scoped Classical in
noncomputable def safe (Wgt : SourceWeight F) (C : Rat) (unit : Nat) (down : Bool) :
    RawValue D v O E :=
  if P.Priced (Wgt i) C then
    fun Q j u => factor unit down * P.entry Q j u
  else fun _ _ _ => 0

theorem bounded (Wgt : SourceWeight F) (c0 : 0≤C) (pos : 0<unit) (down : Bool)
    (Q : NativeAnchorState D v O E) (j u) :
    Box (P.safe Wgt C unit down Q j u) (C/(unit:Rat)*(nextSourcePrice Wgt Q j:Rat)) := by
  have nb := Rat.mul_nonneg (AtomDecomposition.ratio_nonneg c0 pos)
    (Rat.natCast_nonneg (a:=nextSourcePrice Wgt Q j))
  have nil : Box 0 (C/(unit:Rat)*(nextSourcePrice Wgt Q j:Rat)) := ⟨by grind,nb⟩
  by_cases purchase : P.Priced (Wgt i) C
  · rw [safe,ite_eq_left purchase]
    by_cases e : j=i
    · subst j
      by_cases ok : (Q.cur.A i).1<(D i).newOrder.length
      · rw [entry,ite_eq_left rfl,dite_eq_left ok,next_source_at Wgt i ok]
        have a : Box (factor unit down) (unit:Rat)⁻¹ := by
          have b := Rat.inv_pos.mpr (Rat.natCast_pos.mpr pos)
          unfold factor
          split <;> constructor <;> grind
        have imp := a.mul (P.charged purchase (Q.cur.label i) ((D i).current _ ok) u)
        rw [Rat.div_def,show C*(unit:Rat)⁻¹*(Wgt i ((D i).current _ ok):Rat) =
            (unit:Rat)⁻¹*((Wgt i ((D i).current _ ok):Rat)*C) by grind]
        exact imp
      rw [entry,ite_eq_left rfl,dite_eq_right ok,Rat.mul_zero]
      exact nil
    rw [entry,ite_eq_right e,Rat.mul_zero]
    exact nil
  rw [safe,ite_eq_right purchase]
  exact nil

def fee (v exponent : Nat) : Rat := 2 / ((2:Rat)^dyadicOrder v exponent)

variable (L : NativeAnchorRun good p A W)
    (bal : A.cur.todoBalance W) (dom : D.Recrop U)
    (fit : U.RowPrice Wgt v unit base budget)
    (c0 : 0≤C) (e0 : 0<err)
    (large : nativeSignedCutoff exponent err (levy base budget C)≤v)

/-- One sign, exposed as a native alarm to be merged with the other
positive-trajectory alarms, not an independent good-event assumption. -/
noncomputable def notice (down : Bool) : L.Alarm where
  fail _ t := decide (err≤rawResidual (P.safe Wgt C unit down) L t)
  cost := fee v exponent
  upper := by
    have lv := (native_log_room exponent err (levy base budget C) v large).1
    have lv' : 0<v.log2 := Nat.lt_of_lt_of_le (by decide) lv
    have tail := L.native_signed_source_dyadic bal exponent err (levy base budget C)
      (C/(unit:Rat)) e0 (levy0 _ _ c0) (AtomDecomposition.ratio_nonneg c0 fit.unit_pos)
      large _ Wgt (P.bounded Wgt c0 fit.unit_pos down)
      (peak_price dom fit c0 lv') (square_price L bal dom fit c0 lv')
    have d : 0<(2:Rat)^dyadicOrder v exponent := Rat.pow_pos (by decide)
    apply Rat.le_of_mul_le_mul_right _ d
    rw [fee,Rat.div_mul_cancel (Rat.ne_of_gt d),Rat.mul_comm]
    exact tail

/-- Reassemble both one-sided tests without an independent
assumption about validity of prefixes of the final run. -/
theorem permitted (hit : L.Reaches Z tr) (witness : P.Priced (Wgt i) C)
    (clear : ∀ down,(P.notice L bal dom fit c0 e0 large down).fail Z tr=false) :
    Box ((P.invoice A Z-P.compensator L tr)/(unit:Rat)) err := by
  have h (down : Bool) := clear down
  simp only [notice,safe,ite_eq_left witness,decide_eq_false_iff_not,
    Rat.not_le,P.invoice_eq L hit,factor] at h
  have up := h false
  have lo := h true
  simp only [Bool.false_eq_true,ite_false,ite_true,Rat.neg_mul] at up lo
  rw [Rat.div_def,Rat.mul_comm]
  constructor <;> grind

end BulkPulse
end BHPT.AtomPrep.PinMerge
