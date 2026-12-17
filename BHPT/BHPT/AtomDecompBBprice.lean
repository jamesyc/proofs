module
public import BHPT.AtomDecompBBaxis

@[expose] public section

/-! Price each role at the original frozen orientation. No revised
row profile is fitted to the observed host labels. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Coins Nibble PinMerge TerminalMoments PinColor
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : TipBook.Tape J B C)
    (P : BulkBoard R v c)
    {a p b e δ η : Rat}

namespace Survey
variable (E : Survey D v)

theorem native (book : P.before=J.seat) (a) (x : SortedIndex R a) (y : Fin v) :
    (J.seat.profile a x).first y=
      ((P.cell a).source.orient ((P.cell a).root.polarity (P.cell a).trials x.val)).first y := by
  rw [←(congrArg (fun S : SeatPlan R v => (S.profile a x).first y) book :
     (P.before.profile a x).first y=(J.seat.profile a x).first y),P.shape]
  rfl

theorem center (book : P.before=J.seat) :
    (v:Rat)*J.atomGoal E.f=(E.axis.sites.map fun z =>
      P.ideal z.1 z.2 (fun a x => E.mean P J.route a x z.2)).sum := by
  rw [←E.axis.total (fun i y => P.ideal i y (fun a x => E.mean P J.route a x y))
    (E.goal_zero P J.route)]
  rw [TipBook.atomGoal,←BulkBoard.all_guests (D:=D),←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  unfold BulkBoard.ideal BulkBoard.total
  rw [rat_sum_map_swap (List.finRange v) (D.atGuest i),←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [rat_sum_map_swap (List.finRange v) (List.finRange (P.job a).free),←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  unfold TipBook.testMean
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  rw [native P book a x y,Rat.div_def]
  have h := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
  have rule (a b : Rat) : (v:Rat)*(a*b*(v:Rat)⁻¹)=b*a := by
    rw [Rat.mul_comm (a*b),←Rat.mul_assoc,h,Rat.one_mul,Rat.mul_comm]
  exact rule _ _

end Survey

/- A reservation receipt has no extra choices. It fixes the very
same labels and masks as the public ordinary board. -/
structure Recorded (P : BulkBoard R v c) : Prop where
  sound : D.Sound
  inj : ∀ i,∀ x∈(D i).anchors,∀ y∈(D i).anchors,P.label i x=P.label i y→x=y
  booked : ∀ i,∀ x∈(D i).anchors,P.slots i (P.label i x)=false
  exclusive : ∀ o,D.Prior o→∀ p,D.Prior p→name P.label o=name P.label p→o=p
  reserved : ∀ o,D.Prior o→∀ e : Edge v, e.val=name P.label o→P.edges e=false

namespace Recorded
variable {P}

noncomputable def installed (h : Recorded P) : D.Installed v where
  valid := h.sound
  label := P.label
  slotOK := P.slots
  edgeOK := P.edges
  inj := h.inj
  booked := h.booked
  exclusive := h.exclusive
  reserved := h.reserved

theorem captured (h : Recorded P) (H : D.Routing A)
    {k : NativePort v g→Bool} {tests : List (BulkWatch P.job)}
    (Q : P.Built P.noChanges k tests η) (E : Survey D v)
    (mem : E.watch P H∈tests) :
    Box (H.matched R h.installed Q.paid E.q-
      (E.axis.sites.map fun z => P.actual z.1 z.2 (E.coeff P H z.2)).sum) (η*(v:Rat)) := by
  rw [←E.receipt P H]
  exact Q.score_close (E.actual P H) E.axis (E.active P H) mem

end Recorded
end BHPT.AtomPrep.AtomDecomposition
