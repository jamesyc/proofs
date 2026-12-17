module
public import BHPT.SolFarSeatDamage
public import BHPT.TerminalFarBound

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (I : D.Installed v) (Q : PaidOrdinaryAtoms I.templates)
    (r D₀ : Nat) (degree : ∀ x,(rosterIncidence A.hub x).length≤D₀)
    (raw : Fin g×Fin v→Bool)

local notation "L" => I.layout.frame Q
local notation "P" => I.ledger Q
local notation "G" => Leaf.paidResidual L
local notation "rawA" => Leaf.reservedSeats L raw
local notation "allow" => Leaf.reservedSeats L (farTerminalSlots A.hub r raw)
local notation "far" => terminalFar A.hub r
local notation "price" => ((((D₀+1)^r:Nat):Rat))

include a0 a1 degree in
set_option maxHeartbeats 400000 in
theorem far_terminal_table (err ε : Rat)
    (room : err*(v:Rat)+price≤ε*(v:Rat)) (error : err≤ε)
    (tail : ∀ u,Box ((T.rows a).tailObs P G rawA u ((P).image u)-
      (T.rows a).tailRef P (T.density I Q far) u ((P).image u)) (err*(v:Rat)))
    (dir : ∀ y z,far (y,z)=true→
      Box ((T.rows a).dirObs P rawA y z-J.goal (T.dMean a y z)) (err*(v:Rat)))
    (slot : ∀ i z,¬Within (hubIncidence (rosterHome A.hub)) r (.inr i) (.inl z)→
      Box ((T.rows a).slotObs P G i z-J.goal (T.sMean a i z)) (err*(v:Rat))) :
    TerminalITable G (Leaf.requests L) allow (T.density I Q far)
      (terminalCoefficientCap (TipPlan.floor a C.δ C.κ J.M)) ε := by
  apply T.active I Q far a ε G allow
  · intro u
    have b := far_tail_bound A.hub r P L raw (T.rows a) G u ((P).image u)
      (fun z=>T.boxed a0 a1 u ((P).image u) z)
    have cap := Rat.natCast_le_natCast.mpr (ball_hosts_card A.hub r D₀ ((P).guest u) degree)
    exact TipBook.debit (b.weaken cap) (tail u) (by grind)
  · intro y z h
    have b := permission_change P z y (fun u=>(T.rows a).weight u y z)
      (fun u=>T.boxed a0 a1 u y z) allow rawA (ballGuests A.hub r z)
      (fun i out=>reserved_far_agree A.hub r L raw i z out)
    have cap := Rat.natCast_le_natCast.mpr (ball_guests_card A.hub r D₀ degree z)
    exact TipBook.debit (b.weaken cap) (dir y z h) (by grind)
  · intro i z has
    exact (slot i z (reserved_far_paid A.hub r L raw i z has)).weaken
      (Rat.mul_le_mul_of_nonneg_right error Rat.natCast_nonneg)

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
