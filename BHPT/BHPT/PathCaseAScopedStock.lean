module
public import BHPT.PathCaseAP3Operational
public import BHPT.PathCaseAScopedExterior

@[expose] public section

/-! Take real installed masks from the completed original bank, not from
an assumed global admission of the preactivation catalogue. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor Binary FamilyAnchorState
variable {g K v r j : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (X : U.Scaffold v)
    {H : List (HubPlacement v g)} {Mask : HubPlacement v g→Fin v→Bool}
    (bank : FrozenHubCopies H Mask) {L : List (List bank.Copy)}
    (paid : PinSample.Joint bank.stock L)
    (Z : NativeAnchorState D v
      (fun i=>X.occupied i++(bank.allocation paid).paidSites i)
      (X.skeletonEdges++(bank.allocation paid).physicalEdges))
    (good : D.Sound) (done : Z.cur.done)
variable {C : PColorScale} (colors : PColorTargets bank.bank C) (n : Nat)
    (scale : bank.bank.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (slotsOK : Fin g→Fin v→Bool) (edgesOK : Edge v→Bool) (base : Fin v→Rat)
    (σ : BulkTape v g 5)
    (new : PaintedNew (colors.anchorPaint n scale slotsOK edgesOK base) bank.actualState σ Z)
variable {p ρ : Rat}
    (Pre Post : Fin j→AtomTemplate v g)
    (align : Pre=(fun a=>beforeActivation (Post a)))
    (I : Fin j→Trace v)
    (cell : ∀ a,BulkLocal (Pre a) (colors.bulkPaint n scale) SColorScale.ink (rosterHome X.hub) r p ρ)
    (M : ∀ a,SpurChain (cell a).root)

include new good done align in
theorem scoped_of_original_stock
    (ground : ∀ a,(cell a).ground=(X.scaffoldPalette.withEarlier X.hub r (I a)).ground X.hub r)
    (slots : ∀ a y,(Post a).slotOK y=(Z.install good done).slotOK (Post a).guest y)
    (edges : ∀ a e,(Post a).edgeOK e=(Z.install good done).edgeOK e) :
    ScopedActivation ⟨fun a=>(cell a).menu (M a) false⟩ ⟨fun a=>(cell a).menu (M a) true⟩
      bank.actualState σ Post := by
  subst Pre
  have admit (a : Fin j) (aux : Bool) :
      (((cell a).menu (M a) aux).installPermissions (Post a)).LocalAdmitted bank.actualState σ := by
    have f := (cell a).marked_fence (M a) aux
    rw [ground a] at f
    apply X.installed_p3_local_admission bank paid colors n scale slotsOK edgesOK base σ new
      (I a) ((cell a).menu (M a) aux) f
    · intro i
      change SColorScale.ink.slot aux≠(2:Fin 5)
      cases aux <;> decide
    · intro e _
      change SColorScale.ink.edge (cell a).root aux e≠(2:Fin 5)
      unfold BulkInk.edge
      split
      · decide
      split <;> decide
    · exact slots a
    · exact edges a
  refine ⟨rfl,?_,?_⟩
  · intro a
    exact admit a false
  · intro a
    exact admit a true

end BHPT.AtomPrep.AtomDecomposition.Scaffold
