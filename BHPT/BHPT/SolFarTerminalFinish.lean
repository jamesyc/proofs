module
public import BHPT.SolPaidTerminalFinish
public import BHPT.SolFarSeatDamage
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
theorem finish_actual_terminal_far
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
    (table : TerminalITable (Leaf.paidResidual H) (Leaf.requests H)
      (Leaf.reservedSeats H (farTerminalSlots X.hub r M))
      Dens (terminalCoefficientCap c) ε) : Nonempty (Packing n F) := by
  have c0 := TipPlan.floor_pos a0 C.δ0 C.κ0
    (show 0<J.M by have h := J.m1; grind)
  have c1 := TipPlan.floor_le_one (a:=a) (δ:=C.δ) (pad:=C.κ) J.m1
  have κ0 := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  obtain ⟨sym,close⟩ := terminal_close_rel (Leaf.paidResidual H) Dens X.hub r D₀ deg rfl τ near
  have edgeCap (x) : (oldNeighbors survive.old x).length≤X.columnCap*budget := by
    rw [old]
    exact X.physical_skeleton_degree budget sizes x
  have slotCap (i) : (survive.masked i).length≤budget := by
    rw [mask,Scaffold.occupied,List.length_map]
    exact sizes i
  let surviveFar := ProtectedSurvival.withFarSeats X.hub r H keep M survive
  have B (i : Fin g) : (surviveFar.masked i).length≤budget+(D₀+1)^r :=
    Nat.le_trans (ProtectedSurvival.with_far_seats_card X.hub r H keep M survive D₀ deg i)
      (Nat.add_le_add_right (slotCap i) _)
  have edgeFar (x : Fin v) : (oldNeighbors surviveFar.old x).length≤X.columnCap*budget := edgeCap x
  have lowerFar (t : EdgeTag v) :
      c*(v:Rat)≤((guestsAt (Leaf.requests H) (Leaf.reservedSeats H (farTerminalSlots X.hub r M)) t).length:Rat) := by
    have q := far_guest_count X.hub r P H M t
    rw [I.queue paid] at q
    have d := Rat.natCast_le_natCast.mpr (ball_guests_card X.hub r D₀ deg t.arc.2)
    have e := firstJ t
    grind
  exact I.payment.finish_from_paid_stock paid sat guests Dens leaf c κ C.ρ δ ε τ c0 c1 κ0
    pr pr1 large n₄ clip lower ε0 εRoom τ0 τRoom draw (farTerminalSlots X.hub r M) surviveFar
    (X.columnCap*budget) (budget+(D₀+1)^r) edgeFar B edgeDamage bothDamage
    (T.actual_ideal_terminal_law I paid r a0 aCap)
    (fun t _=>lowerFar t) sym close table

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
