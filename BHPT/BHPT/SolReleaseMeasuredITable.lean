module
public import BHPT.SolPaidWeightedRows
public import BHPT.SolFarTerminalTable

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (I : D.Installed v) (Q : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    {Z : List (Fin v)} {r₀ : Nat} (W : FrozenHubCopies A.hub (A.actualPinPool Z r₀))
    {L : List (List W.Copy)} (paid : Joint W.stock L)
    (raw : Fin g×Fin v→Bool) (geo : Graph v)
    (qd qs : TailScale) (stepD : qd.scale*4≤1/2) (stepS : qs.scale*4≤1/2)
    (burnD : 32*qd.scale*qd.scale*(A.hub.length:Rat)≤1/2)
    (burnS : 32*qs.scale*qs.scale*(v:Rat)≤1/2)
    (r D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)

local notation "Q₁" => R.pay Q
local notation "H" => I.layout.frame Q₁
local notation "P" => I.ledger Q₁
local notation "G" => Leaf.paidResidual H
local notation "A₀" => Leaf.reservedSeats H raw
local notation "A₁" => Leaf.reservedSeats H (farTerminalSlots A.hub r raw)
local notation "far" => terminalFar A.hub r
local notation "C₀" => terminalCoefficientCap (TipPlan.floor a C.δ C.κ J.M)

set_option maxHeartbeats 1200000 in
include degree in
theorem release_measured_i_table
    (agree : ∀ i,∀ x∈(U i).old,I.label i x=A.oldLabel (W.allocation paid) i x)
    (seen : ∀ h∈T.weightedPinAlarms a0 a1 raw W geo qd qs stepD stepS burnD burnS,h.signal L=false)
    (dmg : ∀ i z,z∉A.occupied i→A₀ (i,z)=raw (i,z))
    (d₀ s₀ err ε : Rat)
    (hp : Fin v→Fin v→Rat) (hs : Fin g→Fin v→Rat)
    (pinD : ∀ y z,far (y,z)=true→
      Box (W.signedSourceMean (fun h j x=>J.route.pinPart (T.dTask a raw y z) h j x)-
        J.pinGoal (T.dMean a y z)) (hp y z))
    (pinS : ∀ i z,¬Within (hubIncidence (rosterHome A.hub)) r (.inr i) (.inl z)→
      Box (W.signedSourceMean (fun h j x=>J.route.pinPart (T.sTask a geo i z) h j x)-
        J.pinGoal (T.sMean a i z)) (hs i z))
    (ordD : ∀ y z,far (y,z)=true→
      Box (J.route.matched R I Q (T.dTask a raw y z)-J.atomGoal (T.dMean a y z)) (d₀*(v:Rat)))
    (ordS : ∀ i z,¬Within (hubIncidence (rosterHome A.hub)) r (.inr i) (.inl z)→
      Box (J.route.matched R I Q (T.sTask a geo i z)-J.atomGoal (T.sMean a i z)) (s₀*(v:Rat)))
    (costD : ∀ y z,far (y,z)=true→qd.error+hp y z≤d₀*(v:Rat))
    (costS : ∀ i z,¬Within (hubIncidence (rosterHome A.hub)) r (.inr i) (.inl z)→qs.error+hs i z≤s₀*(v:Rat))
    (totalD : (A.columnCap:Rat)+2*d₀*(v:Rat)≤err*(v:Rat))
    (totalS : ∀ z,((changedNeighbors G geo z).length:Rat)+2*s₀*(v:Rat)≤err*(v:Rat))
    (room : err*(v:Rat)+(((D₀+1)^r:Nat):Rat)≤ε*(v:Rat)) (error : err≤ε)
    (tail : ∀ u,Box ((T.rows a).tailObs P G A₀ u ((P).image u)-
      (T.rows a).tailRef P (T.density I Q₁ far) u ((P).image u)) (err*(v:Rat))) :
    TerminalITable G (Leaf.requests H) A₁ (T.density I Q₁ far) C₀ ε := by
  apply T.far_terminal_table a0 a1 I Q₁ r D₀ degree raw err ε room error tail
  · intro y z f
    exact T.paid_weighted_direction a0 a1 I Q W paid raw A₀ geo qd qs stepD stepS burnD burnS
      agree seen y z d₀ err (hp y z) (fun i outside=>dmg i z outside) (pinD y z f) (ordD y z f)
      (costD y z f) totalD
  · intro i z f
    exact T.paid_weighted_slot a0 a1 I Q W paid raw geo G qd qs stepD stepS burnD burnS
      agree seen i z s₀ err (hs i z) (pinS i z f) (ordS i z f) (costS i z f) (totalS z)

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
