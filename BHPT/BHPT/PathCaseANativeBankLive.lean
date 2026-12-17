module
public import BHPT.PathCaseAOrigBank
public import BHPT.TerminalNativeSkeletonZero
public import BHPT.AtomDecompTrim

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary Decomp AtomDecomposition
open FamilyAnchorState FamilyAnchorState.NativeAnchorRun

variable {v g c K w : Nat} {i : Fin g} {F : Family g} {U : AtomDecomposition F K}
    (D : U.Trim) {R : D.body.Expansion} {B : BulkBoard R v c}
    {limit L : Fin g→Nat} {exp : Nat} {price C err fee : Rat}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : U.Sound}
    {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    (T : BulkReport B i)

theorem path_skeleton_score_zero (X : U.Scaffold v) :
    X.skelScore (T.scaledRow v)=0 :=
  T.skeleton_score_zero X (retained_nonhubs_exceptional (fun _=>rfl) (fun _=>rfl)) v

/-- Actual ordinary, marked-parent, slot, and weighted degree reports
use one transfer rule. Blocked outer addresses do not require fictitious
paint/forecast reads, and the original skeleton contributes no signed fee. -/
theorem path_bank_live (dom : D.body.Recrop U) (early : B.Earlier) (zero : (A.cur.A i).1=0)
    (names : B.label=Z.cur.label) (M : NativeAnchorRun good p A W)
    (ready : U.Ready L w v exp price C) (cost : D.body.Costed w v limit)
    (X : U.Scaffold v) {Y : List (Fin v)} {r : Nat}
    (J : ActualHubAllocation X.hub (X.actualPinPool Y r))
    (bound : T.peak≤C) (keep : X.extendsOld J B.label)
    {t n : Rat} (pin : T.factor≠0 → Box (X.paidScore J (T.scaledRow v)) t)
    (res : BulkSeed.NewScore (T.pulse.onOriginal U) M Z tr U err C)
    (drift : T.factor≠0 → Box ((T.pulse.onOriginal U).compensator M tr/(v:Rat)) n)
    (fee0 : 0≤t+(err+n)) :
    T.Banked (t+(err+n)) := by
  have budget : (T.pulse.onOriginal U).Priced (U.fixedTest i []) C :=
    fun z u => (T.fixed_envelope cost dom z u).weaken (Rat.mul_le_mul_of_nonneg_left bound Rat.natCast_nonneg)
  apply T.of_scaled cost ready.pos fee0
  intro live
  have skeleton : Box (X.skelScore (T.scaledRow v)) 0 := by
    rw [T.path_skeleton_score_zero D X,Box,Rat.neg_zero]
    exact ⟨Rat.le_refl,Rat.le_refl⟩
  have h := T.assembled X J ready cost dom bound keep (n:=err+n) skeleton (pin live)
  rw [Rat.zero_add] at h
  apply h
  have rr := res budget
  rw [show ((T.pulse.onOriginal U).invoice A Z-(T.pulse.onOriginal U).compensator M tr)/(v:Rat)=
    (T.pulse.onOriginal U).invoice A Z/(v:Rat)-(T.pulse.onOriginal U).compensator M tr/(v:Rat) from by
      simp only [Rat.div_def,Rat.sub_eq_add_neg,Rat.add_mul,Rat.neg_mul]] at rr
  have k := rr.add (drift live)
  rwa [Rat.sub_add_cancel,←T.original_full_new dom early zero names] at k

end BHPT.AtomPrep.PinMerge.BulkReport
