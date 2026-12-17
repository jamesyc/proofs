module
public import BHPT.TerminalTailSameTape
public import BHPT.TerminalParentFar
public import BHPT.AtomDecompAZprofile

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
open Coins Nibble PinMerge PinColor PinSample Binary TerminalMoments
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    {a : Rat} (a0 : 0<a) (a1 : a≤C.leaf)
    (I : D.Installed v) (Q : PaidOrdinaryAtoms I.templates)
    (t : Nat) (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize (T.colors.bulkPaint t scale protect) k)→Bool)
    (σ : BulkTape v g 5)

local notation "L" => I.layout.frame Q
local notation "R₀" => I.ledger Q
local notation "paint" => T.colors.bulkPaint t scale protect
local notation "st" => BulkGauge.state paint d k ω
local notation "raw" => rawTerminalSlots paint st σ 1
local notation "M" => terminalCoefficientCap (TipPlan.floor a C.δ C.κ J.M)

set_option maxHeartbeats 700000 in
theorem actual_weighted_tail (h : Nat) (far : Directed v→Bool) (δ e : Rat) (e0 : 0≤e)
    (sym : ∀ y z,T.colors.ideal y z=T.colors.ideal z y)
    (parent : ∀ u,¬Within (hubIncidence (rosterHome A.hub)) (h+h)
      (.inl ((R₀).image u)) (.inr ((R₀).guest u)))
    (obs : ∀ Y∈(J.plan.pre T.colors (fun _=>true)).tailMenu M (T.boxed a0 a1) J.v0 (rosterHome A.hub) h,
      Box (scoreOf (Y.late paint d k ω) σ-Y.Estimate paint) (3*δ+Y.cost paint*e))
    (survive : ProtectedSurvival (notTerminal (paint).stock st σ) (Leaf.paidResidual L) (Leaf.unpaidSeats L))
    (S D₀ Q₀ : Nat)
    (upper : ∀ y,(Leaf.paidResidual L).degree y≤(rawTerminalGraph paint st σ 1).degree y+S)
    (edge : ∀ y,(oldNeighbors survive.old y).length≤D₀)
    (slots : ∀ i,(survive.masked i).length≤Q₀) :
    ∀ u,Box ((T.rows a).tailObs R₀ (Leaf.paidResidual L) (Leaf.reservedSeats L raw) u ((R₀).image u)-
      (T.rows a).tailRef R₀ (T.density I Q far) u ((R₀).image u))
      ((3*δ+2*e+(2*C.ε*C.stock⁻¹+(v:Rat)⁻¹))*(v:Rat)+((S+2*D₀+Q₀:Nat):Rat)) := by
  have h := FrozenOrigins.paid_tail_menu (J.plan.pre T.colors (fun _=>true)) M (T.boxed a0 a1)
    T.colors J.v0 t scale protect sym (rosterHome A.hub) h δ e e0 d k ω σ L R₀
    rfl rfl rfl parent obs survive S D₀ Q₀ upper edge slots
  intro u
  rw [show st=(fun y=>(paint).bank.portState (paint).rounds d k y ω) from rfl]
  simpa only [FrozenOrigins.observedTest,FrozenOrigins.idealTest,FrozenOrigins.tailIdeal,
    FrozenTerminalCoefficients.tailRef,TipPlan.pre,TipPlan.posted,TipBook.Tape.density,rows,show (R₀).guest = J.plan.guest from rfl] using h u

end BHPT.AtomPrep.AtomDecomposition.TipBook.Tape
