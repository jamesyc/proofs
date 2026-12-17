module
public import BHPT.SolReleaseMeasuredITable
public import BHPT.SolRawTerminalFinish
public import BHPT.SolTerminalDiagonalSlack
public import BHPT.TerminalTailSameTape

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Binary Coins Nibble PinMerge PinColor TerminalMoments PinSample
variable {g K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold (hostOrder n)} {B₀ : NativeBank (hostOrder n) g}
    {C : SColorScale} {J : TipBook R X n} (T : Tape J B₀ C)
    (I : D.Installed (hostOrder n)) (Q : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))

local notation "v" => hostOrder n
local notation "H" => I.layout.frame (R.pay Q)
local notation "P" => I.ledger (R.pay Q)
local notation "G" => Leaf.paidResidual H

variable {Z : List (Fin (hostOrder n))} {r₀ : Nat} (W : FrozenHubCopies X.hub (X.actualPinPool Z r₀))
    {L : List (List W.Copy)} (paid : Joint W.stock L)
    (paint : BulkPaint (hostOrder n) g 5) (st : BulkStatus (hostOrder n) g) (σ : BulkTape (hostOrder n) g 5)
    (r : Nat)
    {a : Rat} (a0 : 0<a) (aCap : a≤C.leaf)

local notation "raw" => rawTerminalSlots paint st σ 1
local notation "geo" => rawTerminalGraph paint st σ 1
local notation "far" => terminalFar X.hub r
local notation "Dens" => T.density I (R.pay Q) far
local notation "c" => TipPlan.floor a C.δ C.κ J.M
local notation "κ" => C.κ/20

variable (qd qs : TailScale) (stepD : qd.scale*4≤1/2) (stepS : qs.scale*4≤1/2)
    (burnD : 32*qd.scale*qd.scale*(X.hub.length:Rat)≤1/2)
    (burnS : 32*qs.scale*qs.scale*((hostOrder n):Rat)≤1/2)

private theorem measuredMassPos {m : Rat} (q : 1≤m) : 0<m := by grind

set_option maxHeartbeats 8000000
set_option maxRecDepth 3000
set_option Elab.async false
-- The linter treats later uses under this long dependent telescope as unreferenced.
set_option linter.unusedVariables false
theorem finish_measured_terminal
    (sat : totalEdges F=hostBudget n) (guests : g≤2*v) (n₄ : 4≤v)
    (D₀ budget : Nat) (deg : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (sizes : ∀ i,(U i).skeleton.length≤budget)
    (δ ε τ : Rat)
    (large : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (measuredMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      (Leaf.terminalSchedule c κ c0 c1 κ0).cutoff≤v)
    (clip : δ≤C.ρ^3/8) (lower : c≤C.ρ^3/4) (pr : 0<C.ρ) (pr1 : C.ρ≤1)
    (ε0 : 0≤ε) (τ0 : 0≤τ)
    (εRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (measuredMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      ε≤(Leaf.terminalSchedule c κ c0 c1 κ0).epsilon)
    (τRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (measuredMassPos J.m1)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      τ≤(Leaf.terminalSchedule c κ c0 c1 κ0).near)
    (near : ((D₀+1)^r:Nat)≤τ*(v:Rat))
    (draw : ProtectedExtra C.ρ δ W.keep)
    (bits : ∀ u,(st u).protectedBit= !(W.keep u))
    (terminal : ∀ u,(paint.stock u).terminal=1)
    (survive : ProtectedSurvival (notTerminal paint.stock st σ)
      (Leaf.paidResidual (I.layout.frame (R.pay Q))) (Leaf.unpaidSeats (I.layout.frame (R.pay Q))))
    (old : survive.old=X.skeletonEdges) (mask : survive.masked=X.occupied)
    (edgeDamage : (2:Rat)*((X.columnCap*budget:Nat):Rat)≤C.ρ^3/8*(v:Rat))
    (bothDamage : ((X.columnCap*budget:Nat):Rat)+2*((budget+(D₀+1)^r:Nat):Rat)≤C.ρ^3/8*(v:Rat))
    (degreeCap : Nat) (incident : ∀ y,(G).degree y≤(geo).degree y+degreeCap)
    (agree : ∀ i,∀ x∈(U i).old,I.label i x=X.oldLabel (W.allocation paid) i x)
    (seen : ∀ h∈T.weightedPinAlarms a0 aCap raw W geo qd qs stepD stepS burnD burnS,h.signal L=false)
    (d₀ s₀ err : Rat)
    (hp : Fin v→Fin v→Rat) (hs : Fin g→Fin v→Rat)
    (pinD : ∀ y z,far (y,z)=true→
      Box (W.signedSourceMean (fun h j x=>J.route.pinPart (T.dTask a raw y z) h j x)-
        J.pinGoal (T.dMean a y z)) (hp y z))
    (pinS : ∀ i z,¬Within (hubIncidence (rosterHome X.hub)) r (.inr i) (.inl z)→
      Box (W.signedSourceMean (fun h j x=>J.route.pinPart (T.sTask a geo i z) h j x)-
        J.pinGoal (T.sMean a i z)) (hs i z))
    (ordD : ∀ y z,far (y,z)=true→
      Box (J.route.matched R I Q (T.dTask a raw y z)-J.atomGoal (T.dMean a y z)) (d₀*(v:Rat)))
    (ordS : ∀ i z,¬Within (hubIncidence (rosterHome X.hub)) r (.inr i) (.inl z)→
      Box (J.route.matched R I Q (T.sTask a geo i z)-J.atomGoal (T.sMean a i z)) (s₀*(v:Rat)))
    (costD : ∀ y z,far (y,z)=true→qd.error+hp y z≤d₀*(v:Rat))
    (costS : ∀ i z,¬Within (hubIncidence (rosterHome X.hub)) r (.inr i) (.inl z)→qs.error+hs i z≤s₀*(v:Rat))
    (totalD : (X.columnCap:Rat)+2*d₀*(v:Rat)≤err*(v:Rat))
    (totalS : ((degreeCap+2*(X.columnCap*budget):Nat):Rat)+2*s₀*(v:Rat)≤err*(v:Rat))
    (room : err*(v:Rat)+(((D₀+1)^r:Nat):Rat)≤ε*(v:Rat)) (error : err≤ε)
    (tail : ∀ u,Box ((T.rows a).tailObs P G (Leaf.reservedSeats H raw) u ((P).image u)-
      (T.rows a).tailRef P Dens u ((P).image u)) (err*(v:Rat)))
    (uPin eOrd : Rat)
    (measure : ∀ y z,
      let V := protectedSurvey (D:=D) W.keep y z (fun _=>1)
        (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ
      W.fixedDrift (J.pinMarkWeight W.keep z) y-uPin*(v:Rat)-1<
        J.route.pinned (W.allocation paid) V.q)
    (center : ∀ y z,z≠y→J.pinGoal (jMean D C.ρ y)-uPin*(v:Rat)≤
      W.fixedDrift (J.pinMarkWeight W.keep z) y)
    (ordJ : ∀ y z,z≠y→
      let V := protectedSurvey (D:=D) W.keep y z (fun _=>1)
        (fun _=>⟨by decide,Rat.le_refl⟩) C.ρ
      Box (J.route.matched R I Q V.q-J.atomGoal V.f) (eOrd*(v:Rat)))
    (roomJ : c*(v:Rat)+(((D₀+1)^r:Nat):Rat)+(X.columnCap:Rat)+(uPin*(v:Rat)+uPin*(v:Rat)+1)+eOrd*(v:Rat)≤
      C.leaf*J.b*C.ρ/3*(v:Rat)) : Nonempty (Packing n F) := by
  have dmg (i : Fin g) (z : Fin v) (out : z∉X.occupied i) :
      Leaf.reservedSeats H raw (i,z)=raw (i,z) :=
    raw_terminal_slot_agree paint st σ 1 terminal H survive i z (by rwa [mask])
  have slot (z : Fin v) : ((changedNeighbors G geo z).length:Rat)+2*s₀*(v:Rat)≤err*(v:Rat) := by
    have oldCap : (oldNeighbors survive.old z).length≤X.columnCap*budget := by
      rw [old]
      exact X.physical_skeleton_degree _ sizes z
    have d := raw_terminal_symmetric_change paint st σ 1 terminal G (Leaf.unpaidSeats H) survive
      degreeCap (X.columnCap*budget) z (incident z) oldCap
    exact Rat.le_trans (rat_add_le (Rat.natCast_le_natCast.mpr d) Rat.le_refl) totalS
  have table := T.release_measured_i_table a0 aCap I Q W paid raw geo qd qs stepD stepS burnD burnS r D₀
    deg agree seen dmg d₀ s₀ err ε hp hs pinD pinS ordD ordS costD costS totalD slot room error tail
  let oldStock := survive.for_initial_keep H paint st σ 1 terminal W.keep bits
  have first := T.actual_diagonal_with_slack I W paid Q paint st σ bits terminal survive
    (fun i=>by rw [mask];intro x m;exact m) agree c uPin eOrd (((D₀+1)^r:Nat):Rat)
    measure center ordJ roomJ
  exact T.finish_actual_terminal_far I (R.pay Q) r a0 aCap sat guests n₄ D₀ budget deg sizes δ ε τ
    large clip lower pr pr1 ε0 τ0 εRoom τRoom near draw raw oldStock old mask edgeDamage bothDamage first table


end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
