module
public import BHPT.SolTerminalDiagonal

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Binary Coins Nibble PinMerge PinColor TerminalMoments PinSample
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B₀ : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B₀ C)
    (I : D.Installed v) {Z : List (Fin v)} {r : Nat}
    (B : FrozenHubCopies A.hub (A.actualPinPool Z r))
    {L : List (List B.Copy)} (paid : Joint B.stock L)
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    (P : BulkPaint v g 5) (st : BulkStatus v g) (σ : BulkTape v g 5)

include T in
theorem actual_diagonal_with_slack
    (bits : ∀ u,(st u).protectedBit= !(B.keep u))
    (terminal : ∀ u,(P.stock u).terminal=1)
    (survive : ProtectedSurvival (notTerminal P.stock st σ)
      (Leaf.paidResidual (I.layout.frame (R.pay W))) (Leaf.unpaidSeats (I.layout.frame (R.pay W))))
    (mask : ∀ i,survive.masked i⊆A.occupied i)
    (agree : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel (B.allocation paid) i x)
    (c uPin eOrd charge : Rat)
    (measure : ∀ y z,
      let V := protectedSurvey (D:=D) B.keep y z (fun _=>1)
        (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ
      B.fixedDrift (J.pinMarkWeight B.keep z) y-uPin*(v:Rat)-1<
        J.route.pinned (B.allocation paid) V.q)
    (center : ∀ y z,z≠y→J.pinGoal (jMean D C.ρ y)-uPin*(v:Rat)≤
      B.fixedDrift (J.pinMarkWeight B.keep z) y)
    (ordinary : ∀ y z,z≠y→
      let V := protectedSurvey (D:=D) B.keep y z (fun _=>1)
        (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ
      Box (J.route.matched R I W V.q-J.atomGoal V.f) (eOrd*(v:Rat)))
    (room : c*(v:Rat)+charge+(A.columnCap:Rat)+(uPin*(v:Rat)+uPin*(v:Rat)+1)+eOrd*(v:Rat)≤
      C.leaf*J.b*C.ρ/3*(v:Rat)) :
    ∀ t : EdgeTag v,c*(v:Rat)+charge≤
      ((guestsAt (Leaf.requests (I.layout.frame (R.pay W)))
        (Leaf.reservedSeats (I.layout.frame (R.pay W)) (rawTerminalSlots P st σ 1)) t).length:Rat) := by
  let c' := c+charge/(v:Rat)
  have e : c'*(v:Rat)=c*(v:Rat)+charge := by
    unfold c'
    rw [Rat.add_mul,Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))]
  have h := T.actual_diagonal_from_stock I B paid W P st σ bits terminal survive mask agree
    c' uPin eOrd measure center ordinary (e.symm ▸ room)
  simpa only [e] using h

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
