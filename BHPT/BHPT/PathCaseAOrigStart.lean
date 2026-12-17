module
public import BHPT.PhysicalStart
public import BHPT.AtomPinSourceJoin

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun

variable {v g K : Nat} {F : Family g} {U : AtomDecomposition F K}
    (X : U.Scaffold v) {Z : List (Fin v)} {r : Nat}

theorem original_ready_start (J : ActualHubAllocation X.hub (X.actualPinPool Z r))
    (pair cap slack : Nat) (radius : X.bound.radius=r)
    (charges : ∀ y,labelMultiplicity (X.initialCharges J) y≤cap+slack) :
    (X.chargedAnchors J r pair cap).ShortReady X.hub r pair cap slack :=
  ⟨X.charged_start J r pair cap slack charges,X.initial_guest_far J pair cap radius,
   X.initial_fixed_far J pair cap radius,rfl,rfl,rfl,rfl⟩

/-- Specialized initialization is on the original anchor graph. The
admissible later crop need not itself be a sound leaf-only crop. -/
theorem original_start_from_sources (B : FrozenHubCopies X.hub (X.actualPinPool Z r))
    {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (pair cap slack skel pin : Nat) (radius : X.bound.radius=r) (room : skel+pin≤cap+slack)
    (s : ∀ x,(U.nonhubSites.map (fun a=>if X.label a.1 a.2=x then
      sitePrice (FamilyAnchorState.anchorCharge U) a else 0)).sum≤skel)
    (p : ∀ x,PinSample.fibreSum
      ((B.fixedScores (X.pinRow (FamilyAnchorState.anchorCharge U)) x).map Prod.snd) L≤pin) :
    (X.chargedAnchors (B.allocation paid) r pair cap).ShortReady X.hub r pair cap slack ∧
    (∀ i,((X.chargedAnchors (B.allocation paid) r pair cap).cur.A i).1=0) ∧
    X.extendsOld (B.allocation paid) (X.chargedAnchors (B.allocation paid) r pair cap).cur.label := by
  refine ⟨⟨X.charged_start_of_sources B paid r pair cap slack skel pin room s p,
    X.initial_guest_far _ pair cap radius,X.initial_fixed_far _ pair cap radius,rfl,rfl,rfl,rfl⟩,
    fun _=>rfl,fun _ _ _=>rfl⟩

end BHPT.AtomPrep.AtomDecomposition.Scaffold
