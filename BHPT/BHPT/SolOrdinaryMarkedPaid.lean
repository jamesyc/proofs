module
public import BHPT.SolOrdinaryMarkedSheet

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge PinColor TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    (P : BulkBoard R v 5)

/-- Stage §7 ordinary marked incidence on the actual paid atom frame:
the watch must have been enrolled, the signed census price is bounded
on its original stripe, and the only extra loss is scaffold clipping. -/
theorem ordinary_marked_paid_from_bank
    {w : Nat} {Limit : Fin g→Nat} {η e ξ τ pay : Rat}
    (k : BulkKeep v g) (d : Nat) (ω : PlanAddress (bulkPlanSize P.paint k)→Bool)
    (status : P.status=fun u => P.paint.bank.portState P.paint.rounds d k u ω)
    (y z : Fin v) (away : z≠y) (ρ a : Rat) (a0 : 0<a) (τ0 : 0<τ)
    (floor : ∀ i,a≤(P.paint.stock (guestSlotPort i y)).wanted P.ink.ordinarySlot)
    (density : ∀ i,P.paint.density (guestSlotPort i y,P.ink.ordinarySlot)=
      (P.paint.stock (guestSlotPort i y)).wanted P.ink.ordinarySlot)
    (book : P.before=J.seat) (early : P.Earlier) (cost : D.Costed w v Limit)
    (h : Recorded P) {tests : List (BulkWatch P.job)} (Q : P.Built P.noChanges k tests η)
    (enrolled : J.ordinaryWitnessWatches P k ρ⊆tests)
    (bank : ∀ i,((protectedSurvey (D:=D) k y z (fun _=>1) (fun _=>⟨by decide,Rat.le_refl⟩) ρ).notice
      P J.route (i,y)).Banked e)
    (e0 : 0≤e) (w0 : 0<w) (hosts : g≤2*v)
    (thin : P.Sparse) {cap : Nat} (capture : U.SmallCapture P.radius cap P.label)
    (room : 6*BulkReport.error P+2*P.floor⁻¹*e+2*Survey.singletonSurcharge P/(w:Rat)+
        Survey.singletonTicket P*((2*cap:Nat):Rat)/((v:Rat)*(v:Rat))≤pay)
    (pal : P.sparse=A.scaffoldPalette) (roster : P.bank.roster=A.hub)
    (big : markedClipCutoff A.bound.fixedDegree P.reach A.columnCap a τ≤v)
    (obs : let C := (J.ordinaryMarkedColumn P.paint y z away P.ink.ordinarySlot
        (fun _=>1) a a0 floor (fun _=>⟨by decide,Rat.le_refl⟩));
      Box (scoreOf (C.late P.paint d k ω) P.tape-
        J.goal (column (D:=D) y (fun u=>if J.ordinaryOwner u then 1 else 0) (fun _=>ρ))/(v:Rat)) ξ) :
    let E := protectedSurvey (D:=D) k y z (fun _=>1) (fun _=>⟨by decide,Rat.le_refl⟩) ρ
    Box (J.route.matched R h.installed Q.paid E.q-J.atomGoal E.f) ((η+ξ+τ+pay)*(v:Rat)) := by
  intro E
  let C := J.ordinaryMarkedColumn P.paint y z away P.ink.ordinarySlot (fun _=>1) a a0 floor
    (fun _=>⟨by decide,Rat.le_refl⟩)
  apply J.paid_initialized_ordinary_marked P k d ω status y z away (fun _=>1)
    (fun _=>⟨by decide,Rat.le_refl⟩) ρ a a0 floor density book early cost h Q
  · exact enrolled (J.ordinary_witness_watch_mem P k ρ away)
  · intro s m
    have hy := (Stripe.at_column y s).mp m
    obtain ⟨i,r⟩ := s
    change r=y at hy
    subst r
    exact bank i
  · exact obs
  · exact lost_marks_at_cutoff P C d k ω J.v0 a τ a0 τ0 rfl pal roster big
  · exact E.invoice_column_room P J.route y rfl e pay e0 w0 J.v0 hosts cost thin J.same capture room

end BHPT.AtomPrep.AtomDecomposition.TipBook
