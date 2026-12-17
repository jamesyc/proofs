module
public import BHPT.SolPinSlotReceipt
public import BHPT.AtomDecompBAdamage

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (I : D.Installed v) (Q : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    {Z : List (Fin v)} {r : Nat} (W : FrozenHubCopies A.hub (A.actualPinPool Z r))
    {L : List (List W.Copy)} (paid : Joint W.stock L)
    (raw allow : Fin g×Fin v→Bool) (geo G : Graph v)
    (qd qs : TailScale) (stepD : qd.scale*4≤1/2) (stepS : qs.scale*4≤1/2)
    (burnD : 32*qd.scale*qd.scale*(A.hub.length:Rat)≤1/2)
    (burnS : 32*qs.scale*qs.scale*(v:Rat)≤1/2)

private theorem attach_weighted_credit {u y z e d p : Rat} (h : Box (u-y) e) (g : Box (y-z) d)
    (room : e+d≤p) : Box (u-z) p := by
  have s := (h.add g).weaken room
  exact ⟨by have p := s.1;grind,by have p := s.2;grind⟩

theorem paid_weighted_direction (loose : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel (W.allocation paid) i x)
    (seen : ∀ h∈T.weightedPinAlarms a0 a1 raw W geo qd qs stepD stepS burnD burnS,h.signal L=false)
    (y z : Fin v) (e δ budget : Rat)
    (damage : ∀ i,z∉A.occupied i→allow (i,z)=raw (i,z))
    (center : Box (W.signedSourceMean (fun h j x=>J.route.pinPart (T.dTask a raw y z) h j x)-
      J.pinGoal (T.dMean a y z)) budget)
    (ordinary : Box (J.route.matched R I Q (T.dTask a raw y z)-J.atomGoal (T.dMean a y z)) (e*(v:Rat)))
    (space : qd.error+budget≤e*(v:Rat))
    (total : (A.columnCap:Rat)+2*e*(v:Rat)≤δ*(v:Rat)) :
    Box ((T.rows a).dirObs (I.ledger (R.pay Q)) allow y z-J.goal (T.dMean a y z)) (δ*(v:Rat)) := by
  have pin := (T.weighted_pin_alarm_checks a0 a1 raw W geo qd qs stepD stepS burnD burnS paid seen).1 y z
  exact T.paid_dir I (W.allocation paid) Q a0 a1 loose y z damage
    ⟨attach_weighted_credit pin center space,ordinary⟩ total

theorem paid_weighted_slot (loose : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel (W.allocation paid) i x)
    (seen : ∀ h∈T.weightedPinAlarms a0 a1 raw W geo qd qs stepD stepS burnD burnS,h.signal L=false)
    (i : Fin g) (z : Fin v) (e δ budget : Rat)
    (center : Box (W.signedSourceMean (fun h j x=>J.route.pinPart (T.sTask a geo i z) h j x)-
      J.pinGoal (T.sMean a i z)) budget)
    (ordinary : Box (J.route.matched R I Q (T.sTask a geo i z)-J.atomGoal (T.sMean a i z)) (e*(v:Rat)))
    (space : qs.error+budget≤e*(v:Rat))
    (total : ((changedNeighbors G geo z).length:Rat)+2*e*(v:Rat)≤δ*(v:Rat)) :
    Box ((T.rows a).slotObs (I.ledger (R.pay Q)) G i z-J.goal (T.sMean a i z)) (δ*(v:Rat)) := by
  have pin := (T.weighted_pin_alarm_checks a0 a1 raw W geo qd qs stepD stepS burnD burnS paid seen).2 i z
  exact T.paid_slot I (W.allocation paid) Q a0 a1 loose i z
    ⟨attach_weighted_credit pin center space,ordinary⟩ total

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
