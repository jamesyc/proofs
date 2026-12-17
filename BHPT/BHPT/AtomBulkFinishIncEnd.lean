module
public import BHPT.AtomBulkFinishIncPaid

@[expose] public section

/-! # Signed measured incidence at every booked host
Use the position-weighted (C) test. There is no independence
assumption on neighboring occupied edges. The fixed-end count is
integer-exact even on the paths purchased from the reserve. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {v g c j K w : Nat} {S : AtomTemplate v g} {F : Family g}
    {D : AtomDecomposition F K} {R : D.Expansion} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

noncomputable def degreeReport (i : Fin g) (y : Fin v) :=
  B.census i y B.degreeField B.degree_coeffs

noncomputable def incidentPlan (y : Fin v) :=
  ((List.finRange g).map fun i => B.slotPrice i y*B.ideal i y B.degreeField).sum

noncomputable def incidentDebt (e : Rat) (y : Fin v) :=
  ((List.finRange g).map fun i => B.debit (B.degreeReport i y) e+
    (B.degreeReport i y).ticket*(B.lost i y:Rat)).sum

theorem incidence_calibration {e : Rat}
    (early : B.Earlier) (cost : D.Costed w v limit) (within : ∀i,(F i).order≤v)
    (y : Fin v) (credit : ∀i,(B.degreeReport i y).Banked e) :
    Box ((v:Rat)*B.scorePrice (B.incidence y)-B.incidentPlan y) (B.incidentDebt e y) := by
  rw [degree_prediction,incidentPlan,incidentDebt,←rat_sum_map_scale,←rat_sum_map_sub]
  exact sum_box _ _ _ (fun i _ =>
    (B.slot_bill early cost (within i) y B.degreeField B.degree_coeffs (credit i)).both)

end BulkBoard

namespace BulkBoard.Built
variable {B : BulkBoard R v c} {keep : NativePort v g→Bool}
    {tests : List (BulkWatch B.job)} {η e : Rat}
    (Q : B.Built B.noChanges keep tests η)

theorem degree_signed (early : B.Earlier) (cost : D.Costed w v limit) (within : ∀i,(F i).order≤v)
    (y : Fin v) (credit : ∀i,(B.degreeReport i y).Banked e)
    (requested : B.degreeWatch y∈tests) :
    Box ((v:Rat)*(count ((R.pay Q.paid).choices.flatMap AtomChoice.edges)
      (fun f => backupTouches f y):Rat) -
        ((v:Rat)*(B.contacts y:Rat)+B.incidentPlan y))
      ((v:Rat)*(η*(v:Rat))+B.incidentDebt e y) := by
  have test := Q.score_column (B.incidence y) y (fun _ _ _ ne => ite_eq_right ne) requested
  have scalar : Box (v:Rat) (v:Rat) := ⟨by have := Rat.natCast_nonneg (a:=v);grind,Rat.le_refl⟩
  have total := (scalar.mul test).add (B.incidence_calibration early cost within y credit)
  rw [B.native_paid,B.degree_paid]
  rw [show ∀ a b c d : Rat,a*(b+c)-(a*c+d)=a*(b-B.scorePrice (B.incidence y))+
    (a*B.scorePrice (B.incidence y)-d) by intros;grind]
  exact total

theorem measured_degree (y : Fin v) (requested : B.degreeWatch y∈tests) :
    Box ((count ((R.pay Q.paid).choices.flatMap AtomChoice.edges)
      (fun f => backupTouches f y):Rat) -
        ((B.contacts y:Rat)+B.scorePrice (B.incidence y))) (η*(v:Rat)) := by
  rw [B.native_paid,B.degree_paid,show ∀ a b c : Rat,a+b-(b+c)=a-c by intros;grind]
  exact Q.score_column (B.incidence y) y (fun _ _ _ ne => ite_eq_right ne) requested

end BulkBoard.Built
end BHPT.AtomPrep.PinMerge
