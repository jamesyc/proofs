module
public import BHPT.AtomAnchorChargeProfile

@[expose] public section

namespace BHPT.AtomPrep
open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}

namespace AtomDecomposition.Scaffold

variable (A : D.Scaffold v) {Z : List (Fin v)} {r : Nat}
variable (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

/-- The uncolored old sites cross neither the new-occurrence
account nor an arbitrary numeric quota. Every initial credit
is an exact original incident-link charge. -/
noncomputable def initialCharges : List (Fin v) :=
  (List.finRange g).flatMap fun i => (D i).old.flatMap fun a =>
    List.replicate (FamilyAnchorState.anchorCharge D i a) (A.oldLabel O i a)

noncomputable def chargedAnchors (radius pair cap : Nat) :
    FamilyAnchorState.NativeAnchorState D v (A.oldSlots O) (A.oldEdges O) :=
  A.initial_anchors O radius pair cap (A.initialCharges O)

theorem initial_charge_exact (radius pair cap : Nat) :
    (A.chargedAnchors O radius pair cap).cur.exactCharges := by
  intro x
  change labelMultiplicity (A.initialCharges O) x=
    Series (fun i => (((D i).placedIDs 0).map (fun a =>
      if x=A.oldLabel O i a then FamilyAnchorState.anchorCharge D i a else 0)).sum)
  simp only [AnchorTopology.placedIDs,List.take_zero,List.append_nil]
  unfold labelMultiplicity initialCharges
  rw [List.countP_flatMap,Orientation.series_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [List.countP_replicate,eq_comm]

end AtomDecomposition.Scaffold

namespace FamilyAnchorState.NativeAnchorState

variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

structure Priced (A : NativeAnchorState D v O E) (b : Nat) : Prop where
  links : A.links.Original
  ordered : A.cur.S.liveDirect.Sublist A.cur.S.allLinks
  stocks : A.cur.exactCharges
  actual : ∀ x,labelMultiplicity A.cur.S.charges x≤A.cur.S.hostCap+b

theorem Priced.advance {A : NativeAnchorState D v O E} {b : Nat} (s : A.Priced b)
    (good : D.Sound) (i : Fin g) {hk p} (R : A.cur.AnchorRow i hk p)
    (u : Fin v) (m : 0<R.mass u) (charge : R.charge=anchorCharge D i ((D i).current (A.cur.A i).1 hk))
    (size : R.charge≤b) :
    (A.next good i R u m).Priced b := by
  let pay := (R.paid u m).val
  exact ⟨A.links.original_advance good s.links i pay,pay.direct_containment s.ordered,
    A.cur.exact_charges_advance good s.stocks i pay charge,pay.charge_invariant b size s.actual⟩

theorem Priced.raw_degrees {A : NativeAnchorState D v O E} {b : Nat} (p : A.Priced b)
    (good : D.Sound) (x : Fin v) :
    (oldNeighbors A.cur.S.allLinks x).length≤A.cur.S.hostCap+b ∧
      (oldNeighbors A.cur.S.liveDirect x).length≤A.cur.S.hostCap+b := by
  obtain ⟨u,w⟩ := A.links.guard_degrees p.links good p.stocks p.ordered x
  exact ⟨Nat.le_trans u (p.actual x),Nat.le_trans w (p.actual x)⟩

end FamilyAnchorState.NativeAnchorState

namespace AtomDecomposition.Scaffold
variable (A : D.Scaffold v) {Z : List (Fin v)} {r : Nat}
variable (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

theorem charged_start (radius pair cap b : Nat)
    (lower : ∀ x,labelMultiplicity (A.initialCharges O) x≤cap+b) :
    (A.chargedAnchors O radius pair cap).Priced b := by
  refine ⟨⟨by simp [chargedAnchors,initial_anchors,FamilyAnchorState.start_paid],?_⟩,?_ ,A.initial_charge_exact O radius pair cap,lower⟩
  · intro u none
    change u∈[] at none
    simp at none
  · exact List.Sublist.refl []

end AtomDecomposition.Scaffold
end BHPT.AtomPrep
