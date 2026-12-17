module
public import BHPT.AtomOldSlotBank

@[expose] public section

/-! The actual old-source bank has no admitted ghost edge. The
list of pin payments is literally the allocation's payment list,
and every original old-old edge has its matching source receipt. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K} (A : D.Scaffold v)
variable {Z : List (Fin v)} {r : Nat} (O : ActualHubAllocation A.hub (A.actualPinPool Z r))

private theorem mapped_sorted {k v : Nat} (L : Fin k→Fin v) {x y : Fin k} (ne : x≠y) :
    Orientation.name (L (Edge.ofDistinct x y ne).low,L (Edge.ofDistinct x y ne).high)=
      Orientation.name (L x,L y) := by
  unfold Edge.ofDistinct
  by_cases c : x.val<y.val
  · rw [dite_eq_left c]
    rfl
  · rw [dite_eq_right c]
    exact Orientation.name_swap (L x,L y)

theorem pin_source_hub (h : A.HostHub) (j : Fin h.val.pins) :
    A.hubOf (A.pin_of_mem h j)=A.originalHub h :=
  Subtype.ext (by apply Sigma.ext rfl; rfl)

theorem pin_index_exact (h : A.HostHub) (j : Fin h.val.pins) :
    (A.pinIndex (A.pin_of_mem h j)).val=j.val := by
  let b := A.originalHub h
  have hpos : b.val.2∈(D b.val.1).hubs := D.heavy_first_mem.mp b.property
  let L := (D b.val.1).pins b.val.2
  let e : h.val.pins=L.length := (congrArg (fun h : A.HostHub => h.val.pins) (A.original_hub_host h)).symm.trans
    (A.hostHub_pins b)
  let q := Fin.cast e j
  have nd : L.Nodup := A.pins_nd hpos
  change L.idxOf (L.get q)=j.val
  exact nd.idxOf_getElem _ q.isLt

private theorem pin_alloc_align {h k : A.HostHub} (id : h=k)
    (j : Fin h.val.pins) (l : Fin k.val.pins) (idx : j.val=l.val) :
    O.assigned h j=O.assigned k l := by
  subst k
  exact congrArg (O.assigned h) (Fin.ext idx)

theorem pin_of_label (h : A.HostHub) (j : Fin h.val.pins) :
    A.oldLabel O (A.originalHub h).val.1 (A.pinOf h j)=(O.assigned h j).tip := by
  have m := A.pin_of_mem h j
  rw [A.label_pin O m]
  have id : A.hostHub (A.hubOf m)=h := by
    rw [A.pin_source_hub h j,A.original_hub_host]
  exact congrArg PinName.tip (A.pin_alloc_align O id _ _ (A.pin_index_exact h j))

theorem old_hub_label (h : A.HostHub) :
    A.oldLabel O (A.originalHub h).val.1 (A.originalHub h).val.2=h.val.site := by
  have inH : (A.originalHub h).val.2∈(D (A.originalHub h).val.1).hubs :=
    D.heavy_first_mem.mp (A.originalHub h).property
  rw [A.label_keeps_scaffold O ((A.valid _).hubsInside inH)]
  exact (A.hostHub_image (A.originalHub h)).symm.trans
    (congrArg (fun k : A.HostHub => k.val.site) (A.original_hub_host h))

noncomputable def pinSource (h : A.HostHub) (j : Fin h.val.pins) : Leaf.Occurrence F :=
  ⟨(A.originalHub h).val.1,Edge.ofDistinct (A.originalHub h).val.2 (A.pinOf h j)
    (Graph.adj_ne (((A.valid _).pinsExact _ _).mp (A.pin_of_mem h j)).2.2)⟩

theorem pin_source_old (h : A.HostHub) (j : Fin h.val.pins) :
    (A.pinSource h j).2.low∈(D (A.pinSource h j).1).old ∧
    (A.pinSource h j).2.high∈(D (A.pinSource h j).1).old := by
  have hub : (A.originalHub h).val.2∈(D (A.originalHub h).val.1).old :=
    List.mem_append_left _ ((A.valid _).hubsInside (D.heavy_first_mem.mp (A.originalHub h).property))
  have pinned := A.pin_is_old (A.pin_of_mem h j)
  let ne := Graph.adj_ne (((A.valid _).pinsExact _ _).mp (A.pin_of_mem h j)).2.2
  change (Edge.ofDistinct _ _ ne).low∈(D (A.originalHub h).val.1).old ∧
    (Edge.ofDistinct _ _ ne).high∈(D (A.originalHub h).val.1).old
  unfold Edge.ofDistinct
  split
  · exact ⟨hub,pinned⟩
  · exact ⟨pinned,hub⟩

theorem pin_source_name (h : A.HostHub) (j : Fin h.val.pins) :
    (O.assigned h j).edge.val=AtomDecomposition.name (A.oldLabel O) (A.pinSource h j) := by
  let u := A.originalHub h
  let b := A.pinOf h j
  let ne := Graph.adj_ne (((A.valid _).pinsExact _ _).mp (A.pin_of_mem h j)).2.2
  change _=Orientation.name (A.oldLabel O u.val.1 (Edge.ofDistinct u.val.2 b ne).low,
    A.oldLabel O u.val.1 (Edge.ofDistinct u.val.2 b ne).high)
  rw [mapped_sorted,A.pin_of_label O h j,A.old_hub_label O h,←O.host h j]
  exact Leaf.name_ofDistinct _

noncomputable def pinBook : List (Leaf.Occurrence F×Edge v) :=
  A.hub.attach.flatMap fun h => (List.finRange h.val.pins).map
    (fun j => (A.pinSource h j,(O.assigned h j).edge))

theorem pin_book_pay : (A.pinBook O).map Prod.snd=O.physicalEdges := by
  simp [pinBook,ActualHubAllocation.physicalEdges,List.map_flatMap,List.map_map,Function.comp_def]

theorem same_guest_original_name (i : Fin g) (e f : Edge (F i).order)
    (el : e.low∈(D i).old) (eh : e.high∈(D i).old) (fl : f.low∈(D i).old) (fh : f.high∈(D i).old)
    (eq : AtomDecomposition.name (A.oldLabel O) ⟨i,e⟩=AtomDecomposition.name (A.oldLabel O) ⟨i,f⟩) :
    e=f := by
  rcases Leaf.sorted_name_inj eq with ⟨l,h⟩|⟨l,h⟩
  · exact Subtype.ext (Prod.ext (A.old_label_inj O i el fl l) (A.old_label_inj O i eh fh h))
  · have a := A.old_label_inj O i el fh l
    have b := A.old_label_inj O i eh fl h
    have p := e.property
    have q := f.property
    change e.low.val<e.high.val at p
    change f.low.val<f.high.val at q
    rw [a,b] at p
    exact False.elim (Nat.lt_asymm q p)

/-- An old edge at a pin is paid by the hub's actual fiber
allocation, including when the source endpoint order is reversed. -/
theorem pin_edge_covers {i : Fin g} {p h} (m : p∈(D i).pins h) :
    ∃ e,(⟨i,Edge.ofDistinct h p (Graph.adj_ne (((A.valid i).pinsExact _ _).mp m).2.2)⟩,e)∈A.pinBook O ∧
      e.val=Orientation.name (A.oldLabel O i h,A.oldLabel O i p) := by
  let q := A.hostHub (A.hubOf m)
  let j := A.pinIndex m
  let e := (O.assigned q j).edge
  let o := A.pinSource q j
  have m₀ : (o,e)∈A.pinBook O :=
    List.mem_flatMap.mpr ⟨q,List.mem_attach _ _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
  have n := A.pin_source_name O q j
  have hSk : h∈(D i).skeleton := (A.valid i).hubsInside (((A.valid i).pinsExact _ _).mp m).1
  have im : e.val=Orientation.name (A.oldLabel O i h,A.oldLabel O i p) := by
    have hh : (O.assigned q j).host=A.label i h :=
      (O.host q j).trans (A.hostHub_image (A.hubOf m))
    rw [A.label_keeps_scaffold O hSk,A.label_pin O m,←hh]
    exact Leaf.name_ofDistinct _
  let ne : h≠p := Graph.adj_ne (((A.valid i).pinsExact _ _).mp m).2.2
  let z := Edge.ofDistinct h p ne
  have nameZ : AtomDecomposition.name (A.oldLabel O) ⟨i,z⟩=e.val :=
    (mapped_sorted (A.oldLabel O i) ne).trans im.symm
  have oldZ : z.low∈(D i).old ∧ z.high∈(D i).old := by
    have mh := List.mem_append_left ((D i).hubs.flatMap (D i).pins) hSk
    unfold z Edge.ofDistinct
    split
    · exact ⟨mh,A.pin_is_old m⟩
    · exact ⟨A.pin_is_old m,mh⟩
  have id : o.1=i := by
    change (A.originalHub (A.hostHub (A.hubOf m))).val.1=i
    rw [A.host_hub_original]
    rfl
  have same : o=⟨i,z⟩ := by
    have olds : o.2.low∈(D o.1).old ∧ o.2.high∈(D o.1).old :=
      A.pin_source_old q j
    have nt : AtomDecomposition.name (A.oldLabel O) o=AtomDecomposition.name (A.oldLabel O) ⟨i,z⟩ :=
      n.symm.trans nameZ.symm
    generalize hh : o=o' at olds nt id ⊢
    cases o' with
    | mk i' f =>
      change i'=i at id
      subst i'
      exact congrArg (Sigma.mk i) (A.same_guest_original_name O i f z olds.1 olds.2 oldZ.1 oldZ.2 nt)
  exact ⟨e,same ▸ m₀,im⟩

noncomputable def oldBook : List (Leaf.Occurrence F×Edge v) := A.skeletonBook++A.pinBook O

theorem old_book_pay : (A.oldBook O).map Prod.snd=A.oldEdges O := by
  rw [oldBook,List.map_append,A.pin_book_pay]
  rfl

theorem old_edge_cover (o : Leaf.Occurrence F) (m : o∈Leaf.occurrences F)
    (lo : o.2.low∈(D o.1).old) (hi : o.2.high∈(D o.1).old) :
    ∃ e,(o,e)∈A.oldBook O ∧ e.val=AtomDecomposition.name (A.oldLabel O) o := by
  obtain ⟨i,e⟩ := o
  have adj : (F i).graph.Adj e.low e.high := ⟨e,Leaf.occurs_iff.mp m,.inl ⟨rfl,rfl⟩⟩
  by_cases L : e.low∈(D i).skeleton
  · by_cases H : e.high∈(D i).skeleton
    · obtain ⟨p,pm,n⟩ := A.skeleton_covers ⟨m,L,H⟩
      exact ⟨p,List.mem_append_left _ pm,by
        unfold AtomDecomposition.name at n ⊢
        rwa [A.label_keeps_scaffold O L,A.label_keeps_scaffold O H]⟩
    · obtain ⟨h,hp⟩ := A.old_is_pin hi H
      have eh := (A.valid i).pinsPendant h e.high hp e.low lo ((F i).graph.adj_symm adj)
      obtain ⟨p,pm,n⟩ := A.pin_edge_covers O hp
      have pz : Edge.ofDistinct h e.high (Graph.adj_ne (((A.valid i).pinsExact _ _).mp hp).2.2)=e := by
        apply Subtype.ext
        rw [Leaf.name_ofDistinct,←eh,←Leaf.name_ofDistinct e.low_ne_high,Edge.canonical_low_high]
      refine ⟨p,List.mem_append_right _ (by rwa [pz] at pm),?_⟩
      unfold AtomDecomposition.name
      rwa [eh]
  · obtain ⟨h,hp⟩ := A.old_is_pin lo L
    have eh := (A.valid i).pinsPendant h e.low hp e.high hi adj
    obtain ⟨p,pm,n⟩ := A.pin_edge_covers O hp
    have pz : Edge.ofDistinct h e.low (Graph.adj_ne (((A.valid i).pinsExact _ _).mp hp).2.2)=e := by
      apply Subtype.ext
      rw [Leaf.name_ofDistinct,←eh,←Leaf.name_ofDistinct e.low_ne_high.symm,Edge.canonical_high_low]
    refine ⟨p,List.mem_append_right _ (by rwa [pz] at pm),?_⟩
    unfold AtomDecomposition.name
    rw [eh]
    exact n.trans (Orientation.name_swap (A.oldLabel O i e.low,A.oldLabel O i h))

noncomputable def initial_anchors (radius pair cap : Nat) (charges : List (Fin v)) :
    FamilyAnchorState.NativeAnchorState D v (A.oldSlots O) (A.oldEdges O) :=
  FamilyAnchorState.start_paid D A.hub radius pair cap charges (A.oldSlots O) (A.oldEdges O)
    (A.oldLabel O) (fun i _ mx _ my => A.old_label_inj O i mx my) (A.old_slot_cover O)
    (A.old_slots_nd O) (A.old_edges_nd O) (A.oldBook O) (A.old_book_pay O) (A.old_edge_cover O)

end BHPT.AtomPrep.AtomDecomposition.Scaffold
