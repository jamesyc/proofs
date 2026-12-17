module
public import BHPT.AtomDecompBAsplit

@[expose] public section

/-! Only observed rows are needed for the endgame. In particular,
a hypothetical parent label inside a guard ball is not a valid
tail test. -/
namespace BHPT.TerminalMoments
open Binary Coins Nibble
variable {v g m : Nat}

theorem active_table (F : FrozenTerminalCoefficients m v)
    (P : TerminalRoster m v g) (J : TerminalDensities v g) (R : Graph v)
    (allow : Fin g×Fin v→Bool) (M ε : Rat)
    (coefficients : ∀ u y z,F.weight u y z=coeffDirection J M y z (P.request u))
    (tail : ∀ u,Box (F.tailObs P R allow u (P.image u)-
      F.tailRef P J u (P.image u)) (ε*(v:Rat)))
    (dir : ∀ y z,J.far (y,z)=true→Box (F.dirObs P allow y z-F.dirRef P J y z) (ε*(v:Rat)))
    (slot : ∀ i z,allow (i,z)=true→Box (F.slotObs P R i z-F.slotRef P J i z) (ε*(v:Rat))) :
    TerminalITable R P.queue allow J M ε := by
  constructor
  · intro q hq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hq
    rw [request_reindex]
    have A : F.weight u (P.image u)=(fun z => M⁻¹*J.coefficient (P.request u) (P.image u) z) :=
      funext (coefficients u (P.image u))
    have f := tail u
    unfold FrozenTerminalCoefficients.tailObs FrozenTerminalCoefficients.tailRef at f
    rw [A] at f
    exact f
  · intro t _ far
    rw [direction_reindex]
    have h := dir t.arc.1 t.arc.2 far
    unfold FrozenTerminalCoefficients.dirObs FrozenTerminalCoefficients.dirRef at h
    simp only [coefficients,coeffDirection] at h
    unfold idealDirectionTest TerminalRoster.queue
    rw [List.map_map]
    exact h
  · intro i z ha
    rw [slot_reindex]
    have h := slot i z ha
    unfold FrozenTerminalCoefficients.slotObs FrozenTerminalCoefficients.slotRef at h
    simp only [coefficients,coeffDirection] at h
    unfold idealSlotTest TerminalRoster.queue
    rw [List.filter_map,List.map_map]
    exact h

end BHPT.TerminalMoments

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Binary Coins Nibble PinMerge TerminalMoments PinColor
variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} {B : NativeBank v g} {C : SColorScale}
    {J : TipBook R A n} (T : Tape J B C)
    (I : D.Installed v) {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))
    (W : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK))
    {a p b e δ : Rat}

namespace Tape

theorem active (W : PaidOrdinaryAtoms I.templates) (far : Directed v→Bool)
    (a ε : Rat) (G : Graph v) (allow : Fin g×Fin v→Bool)
    (tail : ∀ u,Box ((T.rows a).tailObs (I.ledger W) G allow u ((I.ledger W).image u)-
      (T.rows a).tailRef (I.ledger W) (T.density I W far) u ((I.ledger W).image u)) (ε*(v:Rat)))
    (dir : ∀ y z,far (y,z)=true→Box ((T.rows a).dirObs (I.ledger W) allow y z-
      J.goal (T.dMean a y z)) (ε*(v:Rat)))
    (slot : ∀ i z,allow (i,z)=true→Box ((T.rows a).slotObs (I.ledger W) G i z-
      J.goal (T.sMean a i z)) (ε*(v:Rat))) :
    TerminalITable G (Leaf.requests (I.layout.frame W)) allow (T.density I W far)
      (terminalCoefficientCap (TipPlan.floor a C.δ C.κ J.M)) ε := by
  rw [←I.queue W]
  apply active_table (T.rows a)
  · exact J.plan.fetch_coeff (I.ledger W) T.colors far rfl _
  · exact tail
  · intro y z h
    have s := dir y z h
    rw [dMean,J.column_goal] at s
    simp only [FrozenTerminalCoefficients.dirRef,density,TipPlan.posted,J.plan.original]
    exact s
  · intro i z h
    have s := slot i z h
    rw [sMean,J.lane_goal] at s
    simp only [FrozenTerminalCoefficients.slotRef,density,TipPlan.posted,J.plan.original]
    exact s

end Tape
end BHPT.AtomPrep.AtomDecomposition.TipBook
