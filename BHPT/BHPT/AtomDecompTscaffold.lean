module
public import BHPT.AtomDecompTlost

@[expose] public section

/-! The same *signed* observable before and after substituting
the actual old and new labels. This is simultaneous in the test
array: it is algebraic, not a forecast of a new random test. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Nibble Coins
variable {g K w N v : Nat} {F : Family g} {D : AtomDecomposition F K}
    {L : Fin g→Nat}

abbrev SignedRow (F : Family g) := (i : Fin g)→Fin (F i).order→Rat

def siteValue (b : SignedRow F) (s : FamilyAnchorSite F) := b s.1 s.2

theorem signed_gather (D : AtomDecomposition F K)
    (role : (i : Fin g)→List (Fin (F i).order)) (b : SignedRow F) :
    ((D.gatherSites role).map (siteValue b)).sum=
      ((List.finRange g).map fun i => ((role i).map (b i)).sum).sum := by
  rw [gatherSites,Tariff.signed_flat]
  simp only [List.map_map]
  rfl

theorem signed_split (b : SignedRow F) (silent : ∀ i,∀ x∈(D i).hubs,b i x=0) :
    ((List.finRange g).map fun i => ((D i).anchors.map (b i)).sum).sum=
    (D.nonhubSites.map (siteValue b)).sum+
    ((D.gatherSites (fun i => (D i).hubs.flatMap (D i).pins)).map (siteValue b)).sum+
    (D.chronNew.map (siteValue b)).sum := by
  unfold nonhubSites chronNew
  rw [D.signed_gather,D.signed_gather,D.signed_gather,←rat_sum_map_add,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [AnchorTopology.anchors,AnchorTopology.old,List.map_append,List.sum_append]
  have eq : ((D i).nonhubIDs.map (b i)).sum=((D i).skeleton.map (b i)).sum := by
    rw [AnchorTopology.nonhubIDs,sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases hm : a∈(D i).hubs
    · simp [hm,silent i a hm]
    · simp [hm]
  rw [eq]

namespace Scaffold
open PinMerge
variable (A : D.Scaffold v) {Z : List (Fin v)} {r : Nat}
    (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

abbrev Coefficient (F : Family g) (v : Nat) :=
  (i : Fin g)→Fin (F i).order→Fin v→Rat

def evalAt (b : Coefficient F v) (f : (i : Fin g)→Fin (F i).order→Fin v) :
    SignedRow F := fun i x => b i x (f i x)

noncomputable def paidScore (b : Coefficient F v) :=
  (A.hub.attach.map fun h => ((List.finRange h.val.pins).map fun j =>
    b (A.pinSite h j).1 (A.pinSite h j).2 (O.assigned h j).tip).sum).sum

def skelScore (b : Coefficient F v) :=
  (D.nonhubSites.map fun q => b q.1 q.2 (A.label q.1 q.2)).sum

def newScore (D : AtomDecomposition F K) (b : Coefficient F v)
    (f : (i : Fin g)→Fin (F i).order→Fin v) :=
  (D.chronNew.map (siteValue (evalAt b f))).sum

theorem signed_labels {f : (i : Fin g)→Fin (F i).order→Fin v}
    (keep : A.extendsOld O f) (b : Coefficient F v)
    (silent : ∀ i,∀ x∈(D i).hubs,∀ y,b i x y=0) :
    ((List.finRange g).map fun i => ((D i).anchors.map fun x => b i x (f i x)).sum).sum=
      A.skelScore b + A.paidScore O b + newScore D b f := by
  have e := signed_split (D:=D) (evalAt b f) (fun i x h => silent i x h _)
  rw [←rat_sum_perm A.original_pin_perm,pinSiteRoster,Tariff.signed_flat] at e
  refine e.trans ?_
  refine congrArg (fun z => z+newScore D b f) ?_
  congr 1
  · unfold skelScore
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨i,a⟩ h
    have m := (List.mem_filter.mp (D.nonhub_sites_mem.mp h)).1
    have t := keep i a (List.mem_append_left _ m)
    rw [A.label_keeps_scaffold O m] at t
    change b i a (f i a)=b i a (A.label i a)
    rw [t]
  · unfold paidScore
    apply congrArg List.sum
    apply List.map_congr_left
    intro h _
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    have k := keep _ _ (List.mem_append_right _ (A.pin_site_original h j))
    rw [A.pin_site_label O h j] at k
    change b (A.pinSite h j).1 (A.pinSite h j).2 (f (A.pinSite h j).1 (A.pinSite h j).2)=_
    rw [k]

end Scaffold
end BHPT.AtomPrep.AtomDecomposition
