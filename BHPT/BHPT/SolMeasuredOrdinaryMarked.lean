module
public import BHPT.SolSettledMarkedWatch

@[expose] public section

/-! Price a signed matching receipt constructed on the actual installed
mask, against the provisional board’s unchanged analytical census. -/
namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinMerge PinColor Binary TerminalMoments
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n) (P : BulkBoard R v c)

theorem measured_ordinary_marked
    {w : Nat} {L : Fin g→Nat} {η e ξ τ pay : Rat}
    (k : BulkKeep v g) (d : Nat) (ω : PlanAddress (bulkPlanSize P.paint k)→Bool)
    (status : P.status=fun u => P.paint.bank.portState P.paint.rounds d k u ω)
    (y z : Fin v) (away : z≠y) (f : D.LeafID→Rat) (cap : ∀ u,Box (f u) 1) (ρ a : Rat) (a0 : 0<a)
    (floor : ∀ i,a≤(P.paint.stock (guestSlotPort i y)).wanted P.ink.ordinarySlot)
    (density : ∀ i,P.paint.density (guestSlotPort i y,P.ink.ordinarySlot)=
      (P.paint.stock (guestSlotPort i y)).wanted P.ink.ordinarySlot)
    (book : P.before=J.seat) (early : P.Earlier) (cost : D.Costed w v L)
    (I : D.Installed v) (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK)) :
    let E := protectedSurvey (D:=D) k y z f cap ρ
    let C := J.ordinaryMarkedColumn P.paint y z away P.ink.ordinarySlot f a a0 floor cap
    Box (J.route.matched R I W E.q-P.scorePrice (E.actual P J.route)) (η*(v:Rat)) →
    (∀ z∈E.axis.sites,(E.notice P J.route z).Banked e) →
    Box (scoreOf (C.late P.paint d k ω) P.tape-
      J.goal (column (D:=D) y (fun u => if J.ordinaryOwner u then f u else 0) (fun _ => ρ))/(v:Rat)) ξ →
    Box (lostMarks P C d k ω) τ →
    E.invoice P J.route e≤pay*(v:Rat)*(v:Rat) →
    Box (J.route.matched R I W E.q-J.atomGoal E.f) ((η+ξ+τ+pay)*(v:Rat)) := by
  intro E C selected bank obs lost invoice
  have o := J.ordinary_column_eq_atomGoal f y (fun _ => ρ)
  change Box (scoreOf (C.late P.paint d k ω) P.tape-
    J.goal (column (D:=D) y (fun u => if J.ordinaryOwner u then f u else 0) (fun _ => ρ))/(v:Rat)) ξ at obs
  rw [o] at obs
  change Box (scoreOf (C.late P.paint d k ω) P.tape-J.atomGoal E.f/(v:Rat)) ξ at obs
  have loss : Box (scoreOf (C.late P.paint d k ω) P.tape-lostMarks P C d k ω-
      J.atomGoal E.f/(v:Rat)) (ξ+τ) :=
    ⟨by have a := obs.1;have b := lost.2;grind,by have a := obs.2;have b := lost.1;grind⟩
  let v2 := (v:Rat)*(v:Rat)
  have v0 := Rat.natCast_pos.mpr J.v0
  have v20 : 0≤v2 := Rat.le_of_lt (Rat.mul_pos v0 v0)
  have obs' := (show Box v2 v2 from ⟨by grind,Rat.le_refl⟩).mul loss
  have forecast := J.protected_forecast_observed P book k d ω status y z away f cap ρ a a0 floor density
  change E.forecast P J.route=v2*(scoreOf (C.late P.paint d k ω) P.tape-lostMarks P C d k ω) at forecast
  have paper : E.paper P J.route=(v:Rat)*J.atomGoal E.f := (E.center (J:=J) P book).symm
  have printed : Box (E.forecast P J.route-E.paper P J.route) (v2*(ξ+τ)) := by
    rw [forecast,paper]
    have scale : v2*(J.atomGoal E.f/(v:Rat))=(v:Rat)*J.atomGoal E.f := by
      have h := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt v0)
      unfold v2
      rw [Rat.div_def]
      grind
    have mulsub : ∀ x y z : Rat,x*(y-z)=x*y-x*z := by intros; grind
    simpa only [mulsub,scale] using obs' 
  have room : E.invoice P J.route e+v2*(ξ+τ)≤(ξ+τ+pay)*(v:Rat)*(v:Rat) := by
    unfold v2
    grind
  have within (i : Fin g) : (F i).order≤v := Nat.le_trans (J.size i) (by have s := J.order; omega)
  have read := E.terminal_price (J:=J) P book early cost within bank printed room
  have both := selected.add read
  have collapse : J.route.matched R I W E.q-P.scorePrice (E.actual P J.route)+
      (P.scorePrice (E.actual P J.route)-J.atomGoal E.f)=
      J.route.matched R I W E.q-J.atomGoal E.f := by grind
  have bill : η+(ξ+τ+pay)=η+ξ+τ+pay := by grind
  rw [collapse,←Rat.add_mul,bill] at both
  exact both

end BHPT.AtomPrep.AtomDecomposition.TipBook
