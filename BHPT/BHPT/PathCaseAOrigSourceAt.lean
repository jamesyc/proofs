module
public import BHPT.PathCaseAOrigSourceJoin
public import BHPT.PathCaseAWorkingDebt
public import BHPT.PathCaseAWorkingMarginals

@[expose] public section

/-! P uses the same payment/frozen bank at every step. This join
keeps each named source liability visible in the eventual scalar test. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinColor PinMerge FamilyAnchorState FamilyAnchorState.NativeAnchorRun BulkSnapshot
variable {v g K w n A₀ c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v) {R : D.Expansion} (B : BulkBoard R v c)
    {d H : Rat} {V : LoadProfile v} (J : RosterJointBook X.hub n A₀ d H V)
    {O : Fin g→List (Fin v)} {E : List (Edge v)}
    (A : NativeAnchorState U v O E)
    (P : NativeAnchorPaint v g c) (z : Fin v)

theorem path_join_source_at (v0 : 0<v) (base : P.base=(J.law none).first)
    (F₀ paintFee hubFee oldFee freshFee : Rat)
    (ideal : B.sourcePlan (fun _=>1) z ≤
      R.rawPrimary ((J.law none).first z)+X.primaryHubGoal R J.pin.O z+
      sourceDebtAt v g w J.badGuests.length F₀ H)
    (paint : R.rawPrimary (P.base z) ≤
      newBill U (baseFare ((aux P).tags B.status B.tape) z (asFare R.primaryWeight))+paintFee)
    (hub : X.primaryHubGoal R J.pin.O z≤(v:Rat)*(A.cur.measuredWeight R.primaryWeight [z]:Rat)+hubFee)
    (old : -oldFee≤oldDirect A ((aux P).tags B.status B.tape) z (asFare R.primaryWeight))
    (fresh : (v:Rat)*(A.cur.measuredWeight R.primaryWeight [z]:Rat)+
      banked A ((aux P).tags B.status B.tape) z (asFare R.primaryWeight)≤
      (v:Rat)*B.primaryCount z+freshFee) :
    B.sourcePlan (fun _=>1) z/(v:Rat) -
      (sourceDebtAt v g w J.badGuests.length F₀ H + paintFee + hubFee + oldFee + freshFee)/(v:Rat)≤
        B.primaryCount z := by
  unfold banked at fresh
  rw [base] at paint
  have p := Rat.natCast_pos.mpr v0
  apply Rat.le_of_mul_le_mul_right _ p
  rw [show ∀ x y z : Rat,(x-y)*z=x*z-y*z from by intros;grind only,
    Rat.div_mul_cancel (Rat.ne_of_gt p),Rat.div_mul_cancel (Rat.ne_of_gt p)]
  grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold
