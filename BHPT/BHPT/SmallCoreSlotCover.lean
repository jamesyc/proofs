module
public import BHPT.SmallCoreSlotJoin

@[expose] public section

/-! The retained matching pays literally the assigned physical row,
without re-debiting forest, pivot or high-placement edges. -/
namespace BHPT.SmallCore
namespace SlotJoin

theorem every_row_selected {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) {L : List (Edge v)} {R : List (Edge w)}
    (assignment : Hall.Selection (Compatible f) L R) (ln : L.Nodup)
    (same : L.length=R.length) :
    ∀ g∈R, ∃ e : {e : Edge v // e∈L}, assignment.pick e=g := by
  let chosen := L.attach.map assignment.pick
  have mapND : (L.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have sourceND : L.attach.Nodup :=
    List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) mapND
  have chosenND : chosen.Nodup :=
    List.pairwise_map.mpr (sourceND.imp (fun ne he => ne (assignment.injective he)))
  intro g inR
  apply Classical.byContradiction
  intro missing
  have sub : chosen⊆R.erase g := by
    intro h hg
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hg
    exact (List.mem_erase_of_ne (fun eq => missing ⟨e,eq⟩)).mpr (assignment.legal e).1
  have count := chosenND.length_le_of_subset sub
  change (L.attach.map assignment.pick).length ≤ (R.erase g).length at count
  rw [List.length_map,List.length_attach,List.length_erase_of_mem inR] at count
  have total : 0<R.length := List.length_pos_of_mem inR
  omega

section Installed
variable {T : Tree} {H : Graph w} {old : List (Fin T.order)}
variable (f : PartialEmbedding T.graph H old) {D : Nat} {L : List (Edge T.order)}
variable (slots : InducedSlots T D L) {R : List (Edge w)}
variable (assignment : Hall.Selection (Compatible f) L R) (matching : physicalMatching R)
variable (sourceSeparate : ∀ x∈old,x∉vertices L)
variable (hostSeparate : ∀ x∈old, ∀ e∈R, ¬endpoint e (f.image x))

theorem install_keeps (x : Fin T.order) (hx : x∈old) :
    (install f slots assignment matching sourceSeparate hostSeparate).image x = f.image x :=
  image_old f assignment (sourceSeparate x hx)

private theorem maps_owned_slot (e : PartialEmbedding.OwnedSource T.graph (old++vertices L)
    (fun a => decide (a∈L))) :
    (install f slots assignment matching sourceSeparate hostSeparate).transport e =
    assignment.pick ⟨e.val,of_decide_eq_true (PartialEmbedding.mem_ownedSource.mp e.property).2.2.2⟩ := by
  let i : {e : Edge T.order // e∈L} :=
    ⟨e.val,of_decide_eq_true (PartialEmbedding.mem_ownedSource.mp e.property).2.2.2⟩
  have low : (install f slots assignment matching sourceSeparate hostSeparate).image e.val.low=
      (assignment.pick i).low := image_low f slots assignment i
  have high : (install f slots assignment matching sourceSeparate hostSeparate).image e.val.high=
      (assignment.pick i).high := image_high f slots assignment i
  unfold PartialEmbedding.transport
  change Edge.ofDistinct _ _ _=assignment.pick i
  apply Subtype.ext
  simp only [Edge.ofDistinct]
  split
  · exact Prod.ext low high
  · have order : (assignment.pick i).low.val<(assignment.pick i).high.val := (assignment.pick i).property
    have input : ((install f slots assignment matching sourceSeparate hostSeparate).image e.val.low).val <
        ((install f slots assignment matching sourceSeparate hostSeparate).image e.val.high).val := by
      rw [low,high]
      exact order
    contradiction

/-- The exact Hall-bijection consumes the entire physical row. The owner
predicate is the literal list of original slots, not endpoint labels of the
full tree, so live earlier edges are excluded from this payment. -/
theorem pays_exact_row (rn : R.Nodup) (same : L.length=R.length) :
    ((install f slots assignment matching sourceSeparate hostSeparate).payment
      (fun e => decide (e∈L))).Perm R := by
  let new := install f slots assignment matching sourceSeparate hostSeparate
  let owner (e : Edge T.order) := decide (e∈L)
  apply (List.perm_ext_iff_of_nodup (new.payment_nodup owner) rn).2
  intro g
  constructor
  · intro hg
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hg
    rw [maps_owned_slot f slots assignment matching sourceSeparate hostSeparate e]
    exact (assignment.legal _).1
  · intro hg
    obtain ⟨e,selected⟩ := every_row_selected f assignment slots.distinct same g hg
    have source := (slot_edges_orig T slots e.property).1
    have low : e.val.low∈old++vertices L :=
      List.mem_append_right old (mem_vertices.mpr ⟨e.val,e.property,.inl rfl⟩)
    have high : e.val.high∈old++vertices L :=
      List.mem_append_right old (mem_vertices.mpr ⟨e.val,e.property,.inr rfl⟩)
    let original : PartialEmbedding.OwnedSource T.graph (old++vertices L) owner :=
      ⟨e.val,PartialEmbedding.mem_ownedSource.mpr ⟨source,low,high,decide_eq_true e.property⟩⟩
    apply List.mem_map.mpr
    exact ⟨original,by simp,(maps_owned_slot f slots assignment matching sourceSeparate hostSeparate original).trans selected⟩

/-- If the roster exhausts the original tree, rejoin yields an honest
total injection, not an embedding of a contracted surrogate. -/
noncomputable def complete {T : Tree} {H : Graph w} {old : List (Fin T.order)}
    (f : PartialEmbedding T.graph H old) {D : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T D L) {R : List (Edge w)}
    (assignment : Hall.Selection (Compatible f) L R) (matching : physicalMatching R)
    (sourceSeparate : ∀ x∈old,x∉vertices L)
    (hostSeparate : ∀ x∈old, ∀ e∈R, ¬endpoint e (f.image x))
    (all : ∀ x, x∈old++vertices L) : Edge.Embedding T.order w :=
  (install f slots assignment matching sourceSeparate hostSeparate).toFull all

end Installed
end SlotJoin
end BHPT.SmallCore
