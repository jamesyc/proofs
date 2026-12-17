module
public import BHPT.SmallCoreLeafFinish

@[expose] public section

/-! The literal final edge ledger of the already-verified native leaf
graft. The identification is bijective on original leaf copies, even
when two leaves have identical guest and parent classes. -/
namespace BHPT.SmallCore.MultiLeaf
open Binary

variable {F : Family m} {H : Graph v} (P : Frames F H)
variable {R : Graph v} {allowed : Fin (tape P).length→List (Fin v)}
variable (B : BipartiteCopies.LeafBill (copies P) R allowed) (inside : R.edges⊆H.edges)
variable (unused : ∀ i (x : {x : Fin (F i).order // x∈(P i).pending}), ∀ y∈(P i).live,
      headFor P B i x≠(P i).placed.image y)

def oldOcc : List (Leaf.Occurrence F) := (Leaf.occurrences F).filter (retained P)
def newOcc : List (Leaf.Occurrence F) := (Leaf.occurrences F).filter (fun o => !retained P o)

theorem from_newOcc {o : Leaf.Occurrence F} (h : o∈newOcc P) :
    o∈Leaf.occurrences F ∧ retained P o≠true := by
  have hs := List.mem_filter.mp h
  exact ⟨hs.1,by simpa only [Bool.not_eq_true',Bool.eq_false_iff] using hs.2⟩

private theorem leaf_index_exists {o : Leaf.Occurrence F} (h : o∈newOcc P) :
    ∃ x : Fin (F o.1).order,∃ hx : x∈(P o.1).pending,
      endpoint o.2 x ∧ finalName P B inside unused o=(B.physical (identify P hx)).val :=
  finalName_leaf P B inside unused (from_newOcc P h).1 (from_newOcc P h).2

noncomputable def leafIndex (o : {o // o∈newOcc P}) : Fin (tape P).length :=
  identify P (Classical.choose (Classical.choose_spec (leaf_index_exists P B inside unused o.property)))

theorem leafIndex_name (o : {o // o∈newOcc P}) :
    finalName P B inside unused o.val=(B.physical (leafIndex P B inside unused o)).val :=
  (Classical.choose_spec (Classical.choose_spec (leaf_index_exists P B inside unused o.property))).2

theorem leafIndex_inj {o t : {o // o∈newOcc P}}
    (eq : leafIndex P B inside unused o=leafIndex P B inside unused t) : o=t := by
  apply Subtype.ext
  exact copy_of_occurrence_injective P (from_newOcc P o.property).1 (from_newOcc P t.property).1 _ _
    (Classical.choose_spec (Classical.choose_spec (leaf_index_exists P B inside unused o.property))).1
    (Classical.choose_spec (Classical.choose_spec (leaf_index_exists P B inside unused t.property))).1 eq

private theorem pend_unique_end {i : Fin m} {x y : Fin (F i).order} {e : Edge (F i).order}
    (ex : e∈(F i).graph.edges)
    (xp : x∈(P i).pending) (yp : y∈(P i).pending) (xe : endpoint e x) (ye : endpoint e y) :
    x=y := by
  have adj : (F i).graph.Adj e.low e.high := ⟨e,ex,.inl ⟨rfl,rfl⟩⟩
  rcases xe with rfl|rfl <;> rcases ye with rfl|rfl
  · rfl
  · exact False.elim ((P i).separate _ (((P i).onlyParent _ xp _ adj).symm ▸ (P i).parentLive _ xp) yp)
  · exact False.elim ((P i).separate _ (((P i).onlyParent _ xp _ ((F i).graph.adj_symm adj)).symm ▸
      (P i).parentLive _ xp) yp)
  · rfl

theorem leafIndex_surj (k : Fin (tape P).length) :
    ∃ o : {o // o∈newOcc P},leafIndex P B inside unused o=k := by
  cases tagged : atCopy P k
  rename_i i x
  have h : (⟨i,x⟩ : Site F)=atCopy P k := tagged.symm
  have xp : x∈(P i).pending := by
    have z := atCopy_pending P k
    rw [tagged] at z
    exact z
  obtain ⟨e,em,m | m⟩ := (P i).parentEdge x xp
  all_goals
    have ep : endpoint e x := by first | exact .inl m.1 | exact .inr m.1
    let o : Leaf.Occurrence F := ⟨i,e⟩
    have belongs : o∈Leaf.occurrences F := Leaf.occurs_iff.mpr em
    have isNew : retained P o≠true := by
      intro old
      have r := (retained_spec P).mp old
      rcases ep with l | r'
      · exact (P i).separate _ (l.symm ▸ r.1) xp
      · exact (P i).separate _ (r'.symm ▸ r.2) xp
    let a : {o // o∈newOcc P} := ⟨o,List.mem_filter.mpr ⟨belongs,by
      simpa only [Bool.not_eq_true',Bool.eq_false_iff] using isNew⟩⟩
    let z := Classical.choose (leaf_index_exists P B inside unused a.property)
    let hz := Classical.choose (Classical.choose_spec (leaf_index_exists P B inside unused a.property))
    have same : z=x := pend_unique_end P em hz xp
      (Classical.choose_spec (Classical.choose_spec (leaf_index_exists P B inside unused a.property))).1 ep
    refine ⟨a,atCopy_injective P ?_⟩
    rw [leafIndex,identify_site]
    exact (congrArg (fun z => (⟨i,z⟩ : Site F)) same).trans h

theorem pending_names :
    ((newOcc P).map (finalName P B inside unused)).Perm (B.spent.map Subtype.val) := by
  let A := (newOcc P).attach
  have raw : (newOcc P).Nodup := (Leaf.occurrences_unique F).filter _
  have Adef : (A.map Subtype.val).Nodup := by change _; rw [List.attach_map_subtype_val]; exact raw
  have and := List.Pairwise.of_map Subtype.val
    (fun _ _ ne e => ne (congrArg Subtype.val e)) Adef
  let ids := A.map (leafIndex P B inside unused)
  have ID : ids.Nodup := List.pairwise_map.mpr (and.imp (fun ne e => ne (leafIndex_inj P B inside unused e)))
  have all : ids.Perm (List.finRange (tape P).length) :=
    (List.perm_ext_iff_of_nodup ID (List.nodup_finRange _)).mpr (by
      intro i
      constructor
      · intro _; exact List.mem_finRange _
      · intro _
        obtain ⟨o,h⟩ := leafIndex_surj P B inside unused i
        exact List.mem_map.mpr ⟨o,List.mem_attach ..,h⟩)
  have ret := all.map (fun i => (B.physical i).val)
  change ((A.map (leafIndex P B inside unused)).map (fun i => (B.physical i).val)).Perm _ at ret
  rw [List.map_map] at ret
  change (A.map (fun o => (B.physical (leafIndex P B inside unused o)).val)).Perm _ at ret
  rw [show (fun o => (B.physical (leafIndex P B inside unused o)).val)=
    (fun o => finalName P B inside unused o.val) from funext (fun o => (leafIndex_name P B inside unused o).symm),
] at ret
  have le : A.map (fun o => finalName P B inside unused o.val)=(newOcc P).map (finalName P B inside unused) := by
    change A.map (finalName P B inside unused ∘ Subtype.val)=_
    rw [←List.map_map]
    change ((newOcc P).attach.map Subtype.val).map _=_
    rw [List.attach_map_subtype_val]
  rw [le] at ret
  simpa only [BipartiteCopies.LeafBill.spent,List.map_map,Function.comp_def] using ret

/-- Canonical full tree edge ledger: every old edge is unchanged
and every additional payment is attached to exactly its own leaf. -/
theorem exact_graft_names :
    ((Leaf.occurrences F).map (finalName P B inside unused)).Perm
      (oldNames P++B.spent.map Subtype.val) := by
  have partition : (oldOcc P++newOcc P).Perm (Leaf.occurrences F) :=
    List.filter_append_perm _ _
  have eq := partition.map (finalName P B inside unused)
  rw [List.map_append] at eq
  have stay : (oldOcc P).map (finalName P B inside unused)=oldNames P := by
    apply List.map_congr_left
    intro o m
    exact finalName_old P B inside unused (List.mem_filter.mp m).2
  rw [stay] at eq
  exact eq.symm.trans ((List.Perm.refl (oldNames P)).append (pending_names P B inside unused))

end BHPT.SmallCore.MultiLeaf
