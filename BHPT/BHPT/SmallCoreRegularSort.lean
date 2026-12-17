module
public import BHPT.SmallCoreStream

@[expose] public section

/-! Sort only labels, never anonymous trees or sizes. Repeated
isomorphic guests retain distinct original identities. -/
namespace BHPT.SmallCore.Regular

variable {g : Nat}

def sortLabels (F : Family g) : List (Fin g) :=
  (List.finRange g).mergeSort (fun i j => decide ((F j).size≤(F i).size))

theorem sort_labels_perm (F : Family g) : (sortLabels F).Perm (List.finRange g) :=
  List.mergeSort_perm _ _

theorem sort_labels_length (F : Family g) : (sortLabels F).length=g :=
  (sort_labels_perm F).length_eq.trans List.length_finRange

theorem sort_labels_nodup (F : Family g) : (sortLabels F).Nodup :=
  (sort_labels_perm F).nodup_iff.mpr (List.nodup_finRange _)

def sortOrigin (F : Family g) (i : Fin g) : Fin g :=
  (sortLabels F).get (Fin.cast (sort_labels_length F).symm i)

def sort_family (F : Family g) : Family g := fun i => F (sortOrigin F i)

theorem sort_origin_injective (F : Family g) {i j : Fin g} (h : sortOrigin F i=sortOrigin F j) :
    i=j := by
  apply Fin.ext
  exact (sort_labels_nodup F).eq_of_getElem_eq (by
    simpa only [sort_labels_length] using i.isLt) (by
    simpa only [sort_labels_length] using j.isLt) h

theorem sort_origin_surjective (F : Family g) (i : Fin g) : ∃ j,sortOrigin F j=i := by
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp ((sort_labels_perm F).mem_iff.mpr (List.mem_finRange i))
  exact ⟨Fin.cast (sort_labels_length F) k,hk⟩

theorem sort_family_ordered (F : Family g) (i j : Fin g) (le : i.val≤j.val) :
    (sort_family F j).size≤(sort_family F i).size := by
  by_cases eq : i=j
  · subst j
    omega
  let cmp (i j : Fin g) := decide ((F j).size≤(F i).size)
  have pw := List.pairwise_mergeSort (le:=cmp)
    (fun a b c ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true bc) (of_decide_eq_true ab)))
    (fun a b => by
      change (decide ((F b).size≤(F a).size)||decide ((F a).size≤(F b).size))=true
      rcases Nat.le_total (F b).size (F a).size with t|t <;> simp [t])
    (List.finRange g)
  have iL : i.val<(sortLabels F).length := by rw [sort_labels_length]; exact i.isLt
  have jL : j.val<(sortLabels F).length := by rw [sort_labels_length]; exact j.isLt
  have strict : i.val<j.val := by
    have ne : i.val≠j.val := fun h => eq (Fin.ext h)
    omega
  exact of_decide_eq_true (pw.rel_getElem_of_lt iL jL strict)

theorem sort_origin_list (F : Family g) : (List.finRange g).map (sortOrigin F)=sortLabels F := by
  apply List.ext_getElem
  · rw [List.length_map,List.length_finRange,sort_labels_length]
  · intro i h k
    simp only [List.getElem_map,List.getElem_finRange,sortOrigin,List.get_eq_getElem,Fin.val_cast]

/-- All arbitrary guest data retain the same multiplicities. In
particular, boolean giant flags or pile predicates never need relabeling
by comparison of anonymous tree values. -/
theorem sort_payload_perm (F : Family g) (payload : Fin g→α) :
    ((List.finRange g).map (fun i => payload (sortOrigin F i))).Perm ((List.finRange g).map payload) := by
  change (List.map (payload ∘ sortOrigin F) (List.finRange g)).Perm _
  rw [← List.map_map,sort_origin_list]
  exact (sort_labels_perm F).map payload

theorem sort_flag_perm (F : Family g) (flag : Fin g→Bool) :
    (((List.finRange g).filter (fun i => flag (sortOrigin F i))).map (sortOrigin F)).Perm
      ((List.finRange g).filter flag) := by
  change (((List.finRange g).filter (flag ∘ sortOrigin F)).map (sortOrigin F)).Perm _
  rw [← List.filter_map,sort_origin_list]
  exact (sort_labels_perm F).filter flag

theorem sort_total_edges (F : Family g) : totalEdges (sort_family F)=totalEdges F := by
  simpa only [totalEdges,Series,List.finRange,List.map_ofFn,Function.comp_def,sort_family] using
    (sort_payload_perm F (fun i => (F i).size)).sum_nat

noncomputable def sortSlot (F : Family g) (i : Fin g) : Fin g :=
  Classical.choose (sort_origin_surjective F i)

theorem sort_origin_slot (F : Family g) (i : Fin g) : sortOrigin F (sortSlot F i)=i :=
  Classical.choose_spec (sort_origin_surjective F i)

theorem sort_slot_origin (F : Family g) (j : Fin g) : sortSlot F (sortOrigin F j)=j :=
  sort_origin_injective F (sort_origin_slot F (sortOrigin F j))

private noncomputable def sortEmbed (F : Family g) (i : Fin g) :
    Edge.Embedding (F i).order ((sort_family F) (sortSlot F i)).order :=
  GuestEmbedding.changeCodomain (congrArg F (sort_origin_slot F i).symm)
    (GuestEmbedding.ident (F i).order)

/-- Restrict a packing of the sorted guest family to the original
indices. The embedded tree is literally the same tree. -/
noncomputable def sort_refinement (F : Family g) : Refinement F (sort_family F) where
  target := sortSlot F
  embed := sortEmbed F
  edgeInside i e h := by
    unfold sortEmbed
    apply (GuestEmbedding.changed_mem _ _ _).mpr
    simpa only [GuestEmbedding.map_ident] using h
  separate := by
    rintro ⟨i,e⟩ ⟨j,f⟩ _ _ eq
    have h := congrArg (sortOrigin F) (congrArg Sigma.fst eq)
    simp only [sort_origin_slot] at h
    subst j
    have same := Leaf.map_edge_inj (sortEmbed F i) (eq_of_heq (Sigma.mk.inj eq).2)
    exact congrArg (fun edge => (⟨i,edge⟩ : Leaf.Occurrence F)) same

private theorem transport_edge_complete {U V : Tree} (h : U=V)
    (e : Edge V.order) (mem : e∈V.graph.edges) :
    ∃ d∈U.graph.edges, Edge.map (GuestEmbedding.changeCodomain h (GuestEmbedding.ident U.order)) d=e := by
  cases h
  exact ⟨e,mem,GuestEmbedding.map_ident e⟩

theorem sort_refinement_occurrence_surj (F : Family g) (o : Leaf.Occurrence (sort_family F))
    (om : o∈Leaf.occurrences (sort_family F)) :
    ∃ u∈Leaf.occurrences F,(sort_refinement F).occurrence u=o := by
  obtain ⟨j,e⟩ := o
  let i := sortOrigin F j
  have ij : sortSlot F i=j := sort_slot_origin F j
  have em : e∈(sort_family F j).graph.edges := Leaf.occurs_iff.mp om
  have cell (k : Fin g) (hk : sortSlot F i=k)
      (e : Edge (sort_family F k).order) (em : e∈(sort_family F k).graph.edges) :
      ∃ u∈Leaf.occurrences F,(sort_refinement F).occurrence u=⟨k,e⟩ := by
    subst k
    obtain ⟨d,dm,eq⟩ := transport_edge_complete (congrArg F (sort_origin_slot F i).symm) e em
    refine ⟨⟨i,d⟩,Leaf.occurs_iff.mpr dm,?_⟩
    change (⟨sortSlot F i,Edge.map (sortEmbed F i) d⟩ : Leaf.Occurrence (sort_family F)) =
      ⟨sortSlot F i,e⟩
    exact congrArg (Sigma.mk (sortSlot F i)) eq
  exact cell j ij e em

end BHPT.SmallCore.Regular
