module
public import BHPT.TerminalFixedPackets

@[expose] public section

namespace BHPT.TerminalMoments
open Binary Coins Nibble
variable {v g m : Nat}

/-- Coefficients indexed by immutable terminal-parent tokens. Their
arguments cover all possible realized host labels, so no roster of
new tests may be generated after reading the sample. -/
structure FrozenTerminalCoefficients (m v : Nat) where
  weight : Fin m→Fin v→Fin v→Rat

noncomputable def FrozenTerminalCoefficients.tailObs (F : FrozenTerminalCoefficients m v)
    (P : TerminalRoster m v g) (R : Graph v) (allow : Fin g×Fin v→Bool) (u : Fin m) (y : Fin v) : Rat :=
  ((tailIndex R allow y (P.guest u)).map (F.weight u y)).sum

def FrozenTerminalCoefficients.dirObs (F : FrozenTerminalCoefficients m v)
    (P : TerminalRoster m v g) (allow : Fin g×Fin v→Bool) (y z : Fin v) : Rat :=
  ((P.directionIndex allow y z).map (fun u => F.weight u y z)).sum

noncomputable def FrozenTerminalCoefficients.slotObs (F : FrozenTerminalCoefficients m v)
    (P : TerminalRoster m v g) (R : Graph v) (i : Fin g) (z : Fin v) : Rat :=
  ((P.slotIndex R i z).map (fun u => F.weight u (P.image u) z)).sum

def FrozenTerminalCoefficients.tailRef (F : FrozenTerminalCoefficients m v) (P : TerminalRoster m v g)
    (J : TerminalDensities v g) (u : Fin m) (y : Fin v) : Rat :=
  ((List.finRange v).map (fun z => J.physical (y,z)*J.mask (P.guest u) z*F.weight u y z)).sum

def FrozenTerminalCoefficients.dirRef (F : FrozenTerminalCoefficients m v) (P : TerminalRoster m v g)
    (J : TerminalDensities v g) (y z : Fin v) : Rat :=
  ((List.finRange m).map
    (fun u => J.parent (P.request u) y*J.mask (P.guest u) z*F.weight u y z/(v:Rat))).sum

def FrozenTerminalCoefficients.slotRef (F : FrozenTerminalCoefficients m v) (P : TerminalRoster m v g)
    (J : TerminalDensities v g) (i : Fin g) (z : Fin v) : Rat :=
  (((List.finRange m).filter (fun u => decide (P.guest u=i))).map
    (fun u => ((List.finRange v).map
      (fun y => J.parent (P.request u) y*J.physical (y,z)*F.weight u y z/(v:Rat))).sum)).sum

def coeffDirection (J : TerminalDensities v g) (M : Rat) (y z : Fin v) (q : Request v g) : Rat :=
  M⁻¹*J.coefficient q y z

/-- The finite packet corresponding to (I). The graph and allowed
mask are an observed sample here; coefficient arrays and their
reference values must be fixed before concentration is invoked. -/
structure FrozenTerminalIProof (F : FrozenTerminalCoefficients m v) (P : TerminalRoster m v g)
    (J : TerminalDensities v g) (R : Graph v) (allow : Fin g×Fin v→Bool) (M ε : Rat) : Prop where
  coefficients : ∀ u y z,F.weight u y z=coeffDirection J M y z (P.request u)
  tail : ∀ u y,Box (F.tailObs P R allow u y-F.tailRef P J u y) (ε*(v:Rat))
  dir : ∀ y z,J.far (y,z)=true→
    Box (F.dirObs P allow y z-F.dirRef P J y z) (ε*(v:Rat))
  slot : ∀ i z,allow (i,z)=true→
    Box (F.slotObs P R i z-F.slotRef P J i z) (ε*(v:Rat))

theorem FrozenTerminalIProof.to_table (F : FrozenTerminalCoefficients m v)
    (P : TerminalRoster m v g) (J : TerminalDensities v g) (R : Graph v)
    (allow : Fin g×Fin v→Bool) (M ε : Rat) (h : FrozenTerminalIProof F P J R allow M ε) :
    TerminalITable R P.queue allow J M ε := by
  constructor
  · intro q hq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hq
    rw [request_reindex]
    have A : F.weight u (P.image u)=(fun z => M⁻¹*J.coefficient (P.request u) (P.image u) z) :=
      funext (h.coefficients u (P.image u))
    have f := h.tail u (P.image u)
    unfold FrozenTerminalCoefficients.tailObs FrozenTerminalCoefficients.tailRef at f
    rw [A] at f
    exact f
  · intro t _ far
    rw [direction_reindex]
    have A := h.dir t.arc.1 t.arc.2 far
    unfold FrozenTerminalCoefficients.dirObs FrozenTerminalCoefficients.dirRef at A
    simp only [h.coefficients,coeffDirection] at A
    unfold idealDirectionTest TerminalRoster.queue
    rw [List.map_map]
    exact A
  · intro i z ha
    rw [slot_reindex]
    have A := h.slot i z ha
    unfold FrozenTerminalCoefficients.slotObs FrozenTerminalCoefficients.slotRef at A
    simp only [h.coefficients,coeffDirection] at A
    unfold idealSlotTest TerminalRoster.queue
    rw [List.filter_map,List.map_map]
    exact A

end BHPT.TerminalMoments
