module
public import BHPT.AtomBulkFinishMenu
public import BHPT.AtomStockPaintS
public import BHPT.AtomAnchorNonterminalRun
public import BHPT.AtomPinJointNative

@[expose] public section

/-! A positive ordinary word cannot use a pin-winner port. The
argument reads the actual native vacancy on the same selected tape. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat}

theorem BulkPaint.occupied_none (P : BulkPaint v g c) (st : BulkStatus v g)
    (σ : BulkTape v g c) (u : NativePort v g) (used : (st u).vacant=false) :
    P.color st σ u=none := by
  have hp : (st u).protectedBit=false := by
    cases e : (st u).protectedBit
    · rfl
    · exact False.elim (Bool.noConfusion (((st u).protected_vacant e).symm.trans used))
  simp [BulkPaint.color,ColorStock.finiteChoice,hp,used]

namespace FrozenHubCopies
variable {H : List (HubPlacement v g)} {M : HubPlacement v g→Fin v→Bool}
variable (B : FrozenHubCopies H M)

noncomputable def actualState : BulkStatus v g := fun u => B.bank.portState B.n B.d B.keep u B.tape

theorem paid_pin_nonvacant {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    (h : {h : HubPlacement v g // h∈H}) (j : Fin h.val.pins) :
    let p := (B.allocation paid).assigned h j
    (B.actualState (physicalPort p.edge)).vacant=false ∧
    (B.actualState (guestSlotPort p.guest p.tip)).vacant=false := by
  dsimp only
  obtain ⟨q,hit,eq⟩ := B.allocated_provenance paid h j
  rw [eq]
  let p := B.bank.fiberName (rosterHome H) B.named B.n B.keep q
  have e := B.bank.fiber_name_line (rosterHome H) B.named B.n B.keep q
  have live := (List.mem_filter.mp hit).2
  have slot : touch (guestSlotPort p.guest p.tip) (B.bank.prepared B.n B.keep).colored[q.val].1 := by
    rw [e,←pin_native_slots]
    exact .inr rfl
  have edge : touch (physicalPort p.edge) (B.bank.prepared B.n B.keep).colored[q.val].1 := by
    rw [e,←pin_native_edges]
    exact .inl rfl
  exact ⟨B.bank.vacant_false_of_selected B.n B.d B.keep B.tape q _ live edge,
    B.bank.vacant_false_of_selected B.n B.d B.keep B.tape q _ live slot⟩

theorem painted_word_avoids_paid_pins {L : List (List B.Copy)} (paid : PinSample.Joint B.stock L)
    {S : AtomTemplate v g} {P : BulkPaint v g c} (J : BulkMenu S P) (σ : BulkTape v g c)
    (T : AtomRealization S) (pos : 0<J.realWeight B.actualState σ T.tuple) :
    (∀ x,T.atFree x∉(B.allocation paid).paidSites S.guest) ∧
    ∀ e∈S.graph.edges,Edge.map T.embedding e∉(B.allocation paid).physicalEdges := by
  constructor
  · intro x m
    obtain ⟨h,j,gg,yy⟩ := (B.allocation paid).paid_sites_back _ _ m
    have use := (B.paid_pin_nonvacant paid h j).2
    rw [gg,yy] at use
    have c := P.occupied_none B.actualState σ _ use
    have eq := (J.tape_slot B.actualState σ T pos x)
    rw [eq] at c
    cases c
  · intro e em m
    unfold ActualHubAllocation.physicalEdges at m
    obtain ⟨h,_,q⟩ := List.mem_flatMap.mp m
    obtain ⟨j,_,eq⟩ := List.mem_map.mp q
    have use := (B.paid_pin_nonvacant paid h j).1
    rw [eq] at use
    have c := P.occupied_none B.actualState σ _ use
    rw [J.tape_edge B.actualState σ T pos e em] at c
    cases c
end FrozenHubCopies
end BHPT.AtomPrep.PinMerge

namespace BHPT.AtomPrep.FamilyAnchorState
open Coins Nibble PinMerge PinColor Binary
variable {g K v c : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

private theorem slot_tag_zero_of_other (P : NativeAnchorPaint v g c)
    (st : BulkStatus v g) (σ : BulkTape v g c) (i : Fin g) (y : Fin v)
    (q : (P.stock (guestSlotPort i y)).finiteChoice (st (guestSlotPort i y))
      (fun a=>σ (guestSlotPort i y,a))≠some P.slotColor) :
    (P.tags st σ).slot i y=0 := by
  simp [NativeAnchorPaint.tags,colorTapeTag,ColorStock.finiteTag,q,indicator,Rat.mul_zero]

private theorem edge_tag_zero_of_other (P : NativeAnchorPaint v g c)
    (st : BulkStatus v g) (σ : BulkTape v g c) (x y : Fin v) (ne : x≠y)
    (q : (P.stock (physicalPort (Edge.ofDistinct x y ne))).finiteChoice
      (st (physicalPort (Edge.ofDistinct x y ne)))
      (fun a=>σ (physicalPort (Edge.ofDistinct x y ne),a))≠some P.directColor) :
    (P.tags st σ).direct x y=0 := by
  simp [NativeAnchorPaint.tags,ne,colorTapeTag,ColorStock.finiteTag,q,indicator,Rat.mul_zero]

/-- New occupied sites have their literal anchor ink, not merely a
nonterminal bit. Keep the exact ink throughout the anchor run. -/
structure PaintedNew (P : NativeAnchorPaint v g c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (A : NativeAnchorState D v O E) : Prop where
  slots : ∀ i y,y∈A.cur.S.newSlots i→(P.stock (guestSlotPort i y)).finiteChoice
    (st (guestSlotPort i y)) (fun a=>σ (guestSlotPort i y,a))=some P.slotColor
  edges : ∀ e,e∈A.cur.S.liveDirect→(P.stock (physicalPort e)).finiteChoice
    (st (physicalPort e)) (fun a=>σ (physicalPort e,a))=some P.directColor

namespace PaintedNew
theorem advance {A : NativeAnchorState D v O E} (P : NativeAnchorPaint v g c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    (H : PaintedNew P st σ A) (good : D.Sound) (i : Fin g) {hk p}
    (R : A.cur.AnchorRow i hk p) (u : Fin v) (pos : 0<R.mass u) (tags : R.tags=P.tags st σ) :
    PaintedNew P st σ (A.next good i R u pos) := by
  let W := (R.paid u pos).val
  have h := (AnchorGuardStock.law_support W.positive).2
  have ks : (P.stock (guestSlotPort i W.site)).finiteChoice
      (st (guestSlotPort i W.site)) (fun a=>σ (guestSlotPort i W.site,a))=some P.slotColor := by
    apply Classical.byContradiction
    intro bad
    have gone := slot_tag_zero_of_other P st σ i W.site bad
    have z := (congrArg (fun t : AnchorTags v g => t.slot i W.site) tags).trans gone
    exact h (PinMerge.AnchorTags.raw_zero_slot R.tags i _ _ z)
  have ke (x : Fin v) (m : x∈(A.cur.A i).2.directLabels hk) :
      let e := Edge.ofDistinct x W.site (W.directNe x m)
      (P.stock (physicalPort e)).finiteChoice (st (physicalPort e))
        (fun a=>σ (physicalPort e,a))=some P.directColor := by
    dsimp only
    apply Classical.byContradiction
    intro bad
    have gone := edge_tag_zero_of_other P st σ x W.site (W.directNe x m) bad
    have z := (congrArg (fun t : AnchorTags v g => t.direct x W.site) tags).trans gone
    exact h (PinMerge.AnchorTags.raw_zero_edge R.tags i _ m z)
  constructor
  · intro j y hy
    change y∈(if j=i then W.site::A.cur.S.newSlots j else A.cur.S.newSlots j) at hy
    by_cases e : j=i
    · subst j
      rw [ite_eq_left rfl] at hy
      rcases List.mem_cons.mp hy with rfl|z
      · exact ks
      · exact H.slots i y z
    · rw [ite_eq_right e] at hy
      exact H.slots j y hy
  · intro e he
    change e∈A.cur.S.liveDirect++edgesAtAnchor ((A.cur.A i).2.directLabels hk) W.site W.directNe at he
    rcases List.mem_append.mp he with h|h
    · exact H.edges e h
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact ke x.val x.property

theorem word_avoids_new {A : NativeAnchorState D v O E} {P : NativeAnchorPaint v g c}
    {st : BulkStatus v g} {σ : BulkTape v g c} (H : PaintedNew P st σ A)
    {S : AtomTemplate v g} {G : BulkPaint v g c} (J : BulkMenu S G)
    (stock : G.stock=P.stock) (slot : ∀ i,J.slot i≠P.slotColor)
    (edge : ∀ e∈S.graph.edges,J.edge e≠P.directColor)
    (T : AtomRealization S) (pos : 0<J.realWeight st σ T.tuple) :
    (∀ x,T.atFree x∉A.cur.S.newSlots S.guest) ∧
    ∀ e∈S.graph.edges,Edge.map T.embedding e∉A.cur.S.liveDirect := by
  constructor
  · intro x m
    have q := J.tape_slot st σ T pos x
    unfold BulkPaint.color at q
    rw [stock,H.slots S.guest (T.atFree x) m] at q
    exact slot x (Option.some.inj q).symm
  · intro e em m
    have q := J.tape_edge st σ T pos e em
    unfold BulkPaint.color at q
    rw [stock,H.edges (Edge.map T.embedding e) m] at q
    exact edge e em (Option.some.inj q).symm
end PaintedNew

namespace NativeAnchorRun
variable {A B : NativeAnchorState D v O E} {p : Rat} {good : D.Sound} {W : List (Fin g)}

theorem reached_painted_new (R : NativeAnchorRun good p A W) (P : NativeAnchorPaint v g c)
    (st : BulkStatus v g) (σ : BulkTape v g c)
    (first : PaintedNew P st σ A)
    (I : NativeAnchorState D v O E→Prop) (X : StepRule D v O E p)
    (tape : R.Consistent I (fun V i h row => row.tags=P.tags st σ ∧ X V i h row))
    {u : Trace v} (reached : R.Reaches B u) : PaintedNew P st σ B := by
  induction R generalizing u with
  | finish V _ =>
    cases u with
    | nil =>
      have e : B=V := reached
      exact e.symm ▸ first
    | cons _ _ => exact False.elim reached
  | draw V i U hh row next ih =>
    cases u with
    | nil => exact False.elim reached
    | cons y tail =>
      obtain ⟨pos,h⟩ := reached
      have future := first.advance P st σ good i row y pos tape.2.1.1
      exact ih y pos future (tape.2.2 y pos) h

end NativeAnchorRun
end BHPT.AtomPrep.FamilyAnchorState

namespace BHPT.AtomPrep.FamilyAnchorState.PaintedNew
open Coins Nibble PinMerge PinColor Binary
variable {g K v r : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

theorem word_avoids_new_s {A : NativeAnchorState D v O E} {B : NativeBank v g}
    {C : SColorScale} (X : SColorTargets B C) (n : Nat)
    (scale : B.scale=inflation (1-C.ρ) C.ζ) (protect : C.ρ<1)
    (slotsOK : Fin g→Fin v→Bool) (edgesOK : Edge v→Bool) (base : Fin v→Rat)
    {st : BulkStatus v g} {σ : BulkTape v g 5}
    (H : PaintedNew (X.anchorPaint n scale protect slotsOK edgesOK base) st σ A)
    {S : AtomTemplate v g} {home : Fin g→Fin v→Prop} {p ρ : Rat}
    (J : BulkLocal S (X.bulkPaint n scale protect) SColorScale.ink home r p ρ)
    (aux : Bool) (T : AtomRealization S) (pos : 0<(J.book aux).realWeight st σ T.tuple) :
    (∀ x,T.atFree x∉A.cur.S.newSlots S.guest) ∧
    ∀ e∈S.graph.edges,Edge.map T.embedding e∉A.cur.S.liveDirect := by
  apply H.word_avoids_new (J.book aux) rfl _ _ T pos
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
