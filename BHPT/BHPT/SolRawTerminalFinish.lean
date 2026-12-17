module
public import BHPT.SolFarTerminalFinish
public import BHPT.SolFarTerminalTable
public import BHPT.TerminalFarBound
public import BHPT.TerminalIToPacking

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Binary Coins Nibble PinMerge PinColor TerminalMoments
variable {g K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {X : U.Scaffold (hostOrder n)} {B : NativeBank (hostOrder n) g}
    {C : SColorScale} {J : TipBook R X n} (T : Tape J B C)
    (I : D.Installed (hostOrder n)) (paid : PaidOrdinaryAtoms I.templates)
    (r : Nat)

local notation "v" => hostOrder n
local notation "H" => I.layout.frame paid
local notation "P" => I.ledger paid
local notation "far" => terminalFar X.hub r
local notation "Dens" => J.plan.posted P T.colors far
local notation "leaf" => J.plan.leaf P
variable {a : Rat} (a0 : 0<a) (aCap : a≤C.leaf)
local notation "c" => TipPlan.floor a C.δ C.κ J.M
local notation "κ" => C.κ/20

set_option maxHeartbeats 1600000 in
include aCap in
/-- Enter the binary endgame on the one actual paid frame once the
three weighted rows of I and the marked lower row of J are measured.
The canonical ideal law, near cap, pair-stock lines of J, counts,
compatibility, and disjointness are not further caller assumptions. -/
theorem finish_from_raw_terminal
    (sat : totalEdges F=hostBudget n) (guests : g≤2*v)
    (n₄ : 4≤v) (D₀ budget : Nat) (deg : ∀ x,(rosterIncidence X.hub x).length≤D₀)
    (sizes : ∀ i,(U i).skeleton.length≤budget)
    (δ ε τ : Rat)
    (large : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (show 0<J.M by have h := J.m1; grind)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      (Leaf.terminalSchedule c κ c0 c1 κ0).cutoff≤v)
    (clip : δ≤C.ρ^3/8) (lower : c≤C.ρ^3/4) (pr : 0<C.ρ) (pr1 : C.ρ≤1)
    (ε0 : 0≤ε) (τ0 : 0≤τ)
    (εRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (show 0<J.M by have h := J.m1; grind)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      ε≤(Leaf.terminalSchedule c κ c0 c1 κ0).epsilon)
    (τRoom : let c0 := TipPlan.floor_pos a0 C.δ0 C.κ0 (show 0<J.M by have h := J.m1; grind)
      let c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
      let κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
      τ≤(Leaf.terminalSchedule c κ c0 c1 κ0).near)
    (near : ((D₀+1)^r:Nat)≤τ*(v:Rat))
    {keep : BulkKeep v g} (draw : ProtectedExtra C.ρ δ keep)
    (M : Fin g×Fin v→Bool)
    (survive : ProtectedSurvival keep (Leaf.paidResidual H) (Leaf.reservedSeats H M))
    (old : survive.old=X.skeletonEdges) (mask : survive.masked=X.occupied)
    (edgeDamage : (2:Rat)*((X.columnCap*budget:Nat):Rat)≤C.ρ^3/8*(v:Rat))
    (bothDamage : ((X.columnCap*budget:Nat):Rat)+2*((budget+(D₀+1)^r:Nat):Rat)≤C.ρ^3/8*(v:Rat))
    (firstJ : ∀ t : EdgeTag v,c*(v:Rat)+(((D₀+1)^r:Nat):Rat)≤((guestsAt (Leaf.requests H) (Leaf.reservedSeats H M) t).length:Rat))
    (err : Rat) (room : err*(v:Rat)+((((D₀+1)^r:Nat)):Rat)≤ε*(v:Rat)) (errLe : err≤ε)
    (tail : ∀ u,Box ((T.rows a).tailObs P (Leaf.paidResidual H) (Leaf.reservedSeats H M) u ((P).image u)-
      (T.rows a).tailRef P (T.density I paid far) u ((P).image u)) (err*(v:Rat)))
    (dir : ∀ y z,far (y,z)=true→Box ((T.rows a).dirObs P (Leaf.reservedSeats H M) y z-
      J.goal (T.dMean a y z)) (err*(v:Rat)))
    (slot : ∀ i z,¬Within (hubIncidence (rosterHome X.hub)) r (.inr i) (.inl z)→
      Box ((T.rows a).slotObs P (Leaf.paidResidual H) i z-J.goal (T.sMean a i z)) (err*(v:Rat))) :
    Nonempty (Packing n F) := by
  have table := T.far_terminal_table a0 aCap I paid r D₀ deg M err ε room errLe tail dir slot
  exact T.finish_actual_terminal_far I paid r a0 aCap sat guests n₄ D₀ budget deg sizes δ ε τ
    large clip lower pr pr1 ε0 τ0 εRoom τRoom near draw M survive old mask edgeDamage bothDamage firstJ table

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
