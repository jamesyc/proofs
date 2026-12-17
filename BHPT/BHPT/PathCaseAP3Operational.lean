module
public import BHPT.TerminalOrdinaryDynamic
public import BHPT.TerminalNativeLocalPayment
public import BHPT.AtomStockChooseP
public import BHPT.AtomDecompANmenu

@[expose] public section

/-! Every positive registered P3 word is legal on the actual I masks.
Old scaffolding is paid by the geometric catalogue gate, pin winners
by the exact selected vacancy bits, and new anchor incidences by
their actual disjoint colors on the same tape. -/
namespace BHPT.AtomPrep.FamilyAnchorState.PaintedNew
open Coins Nibble PinMerge PinColor Binary
variable {g K v r : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

theorem word_avoids_new_p {A : NativeAnchorState D v O E} {B : NativeBank v g}
    {C : PColorScale} (X : PColorTargets B C) (n : Nat)
    (scale : B.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (slotsOK : Fin g→Fin v→Bool) (edgesOK : Edge v→Bool) (base : Fin v→Rat)
    {st : BulkStatus v g} {σ : BulkTape v g 5}
    (H : PaintedNew (X.anchorPaint n scale slotsOK edgesOK base) st σ A)
    {S : AtomTemplate v g} {home : Fin g→Fin v→Prop} {p ρ : Rat}
    (J : BulkLocal S (X.bulkPaint n scale) SColorScale.ink home r p ρ)
    (U : SpurChain J.root) (aux : Bool) (T : AtomRealization (beforeActivation S))
    (pos : 0<(J.menu U aux).realWeight st σ T.tuple) :
    (∀ x,T.atFree x∉A.cur.S.newSlots S.guest) ∧
    ∀ e∈S.graph.edges,Edge.map T.embedding e∉A.cur.S.liveDirect := by
  apply H.word_avoids_new (J.menu U aux).provisional rfl _ _ T pos
  · intro i
    change SColorScale.ink.slot aux≠(2:Fin 5)
    cases aux <;> decide
  · intro e _
    change SColorScale.ink.edge J.root aux e≠(2:Fin 5)
    unfold BulkInk.edge
    split
    · decide
    split <;> decide

end BHPT.AtomPrep.FamilyAnchorState.PaintedNew

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge PinColor Binary FamilyAnchorState
variable {g K v r : Nat} {F : Family g} {D U : AtomDecomposition F K}
variable (X : U.Scaffold v)
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {A : NativeAnchorState D v O E}
variable {H : List (HubPlacement v g)} {Mask : HubPlacement v g→Fin v→Bool}
variable (bank : FrozenHubCopies H Mask) {L : List (List bank.Copy)}
    (paid : PinSample.Joint bank.stock L)

theorem installed_p3_local_admission
    {C : PColorScale} (colors : PColorTargets bank.bank C) (n : Nat)
    (scale : bank.bank.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (slotsOK : Fin g→Fin v→Bool) (edgesOK : Edge v→Bool) (base : Fin v→Rat)
    (σ : BulkTape v g 5)
    (new : PaintedNew (colors.anchorPaint n scale slotsOK edgesOK base) bank.actualState σ A)
    {S : AtomTemplate v g}
    (prior : Trace v)
    (J : BulkMenu (beforeActivation S) (colors.bulkPaint n scale))
    (fence : J.Static (((X.scaffoldPalette.withEarlier X.hub r prior).ground X.hub r).exclusions (beforeActivation S)))
    (slot_ink : ∀ x,J.slot x≠(2:Fin 5))
    (edge_ink : ∀ e∈S.graph.edges,J.edge e≠(2:Fin 5))
    (slots : ∀ y,S.slotOK y=decide (y∉X.occupied S.guest ++
      (bank.allocation paid).paidSites S.guest ++ A.cur.S.newSlots S.guest))
    (edges : ∀ e,S.edgeOK e=decide (e∉X.skeletonEdges ++
      (bank.allocation paid).physicalEdges ++ A.cur.S.liveDirect)) :
    (J.installPermissions S).LocalAdmitted bank.actualState σ := by
  intro T pos
  have realFence : (J.installPermissions S).Static (((X.scaffoldPalette.withEarlier X.hub r prior).ground X.hub r).exclusions S) :=
    ⟨fence.mask,fence.inside,fence.injective⟩
  obtain ⟨oldS,oldE⟩ := X.painted_word_avoids_old (J.installPermissions S) bank.actualState σ prior realFence T pos
  obtain ⟨pinS,pinE⟩ := bank.painted_word_avoids_paid_pins paid J σ T pos
  obtain ⟨newS,newE⟩ := new.word_avoids_new J rfl slot_ink edge_ink T pos
  constructor
  · intro y
    rw [slots]
    exact decide_eq_true (fun h=>(List.mem_append.mp h).elim
      (fun m=>(List.mem_append.mp m).elim (oldS y) (pinS y)) (newS y))
  · intro e em
    rw [edges]
    exact decide_eq_true (fun h=>(List.mem_append.mp h).elim
      (fun m=>(List.mem_append.mp m).elim (oldE e em) (pinE e em)) (newE e em))


theorem marked_local_admission
    {C : PColorScale} (colors : PColorTargets bank.bank C) (n : Nat)
    (scale : bank.bank.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (slotsOK : Fin g→Fin v→Bool) (edgesOK : Edge v→Bool) (base : Fin v→Rat)
    (σ : BulkTape v g 5)
    (new : PaintedNew (colors.anchorPaint n scale slotsOK edgesOK base) bank.actualState σ A)
    {S : AtomTemplate v g} {p ρ : Rat}
    (prior : Trace v)
    (J : BulkLocal S (colors.bulkPaint n scale) SColorScale.ink (rosterHome X.hub) r p ρ)
    (U : SpurChain J.root) (aux : Bool)
    (ground : J.ground=(X.scaffoldPalette.withEarlier X.hub r prior).ground X.hub r)
    (slots : ∀ y,S.slotOK y=decide (y∉X.occupied S.guest ++
      (bank.allocation paid).paidSites S.guest ++ A.cur.S.newSlots S.guest))
    (edges : ∀ e,S.edgeOK e=decide (e∉X.skeletonEdges ++
      (bank.allocation paid).physicalEdges ++ A.cur.S.liveDirect)) :
    (J.menu U aux).LocalAdmitted bank.actualState σ := by
  have f := J.marked_fence U aux
  rw [ground] at f
  have ff : (J.menu U aux).provisional.Static
      (((X.scaffoldPalette.withEarlier X.hub r prior).ground X.hub r).exclusions (beforeActivation S)) :=
    ⟨f.mask,f.inside,f.injective⟩
  exact X.installed_p3_local_admission bank paid colors n scale slotsOK edgesOK base σ new prior
    (J.menu U aux).provisional ff
    (fun i=>by change SColorScale.ink.slot aux≠(2:Fin 5); cases aux <;> decide)
    (fun x _=>by
      change SColorScale.ink.edge J.root aux x≠(2:Fin 5)
      unfold BulkInk.edge
      split
      · decide
      split <;> decide)
    slots edges

end BHPT.AtomPrep.AtomDecomposition.Scaffold
