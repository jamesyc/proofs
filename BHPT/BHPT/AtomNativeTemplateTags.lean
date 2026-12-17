module
public import BHPT.AtomRosterAsymptotic
public import BHPT.AtomCandidateEnumeration
public import BHPT.AtomResourceFibres

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g c : Nat}

def physicalPort (e : Edge v) : NativePort v g :=
  .inl (indexIn (Edge.complete v) e (Edge.mem_complete e))

def guestSlotPort (i : Fin g) (y : Fin v) : NativePort v g :=
  .inr (indexIn (slotTable g v) (i,y) (slot_in_table i y))

theorem physical_port_literal (e : Edge v) : literalPort (physicalPort (g := g) e)=.inl e :=
  congrArg Sum.inl (index_lookup _ e (Edge.mem_complete e))

theorem guest_slot_literal (i : Fin g) (y : Fin v) : literalPort (guestSlotPort i y)=.inr (i,y) :=
  congrArg Sum.inr (index_lookup _ (i,y) (slot_in_table i y))

theorem tuple_realization_embedding {S : AtomTemplate v g} {T : List (Fin v)} {R : AtomRealization S}
    (len : T.length=S.free) (q : tupleRealization S T=some R) :
    R.embedding.toFun=tuplePlacement S T len := by
  classical
  unfold tupleRealization at q
  rw [dite_eq_left len] at q
  dsimp only at q
  split at q
  · split at q
    · obtain rfl := Option.some.inj q
      rfl
    · simp at q
  · simp at q

def actualSlotTag (S : AtomTemplate v g) (v0 : 0<v) (x : Fin S.free) : VariableTagSite v g where
  coord := x.val
  port T := guestSlotPort S.guest (T[x.val]?.getD ⟨0,v0⟩)

theorem actual_slot_tag_reflect (S : AtomTemplate v g) (v0 : 0<v) (x : Fin S.free)
    {T : List (Fin v)} (len : T.length=S.free) :
    ∃ y : Fin v,T[x.val]?=some y ∧
      (Sum.inl y : Name v g)=(atomPair (literalPort ((actualSlotTag S v0 x).port T))).2 := by
  let y := T[x.val]'(len.symm ▸ x.isLt)
  have eq : T[x.val]?=some y := List.getElem?_eq_getElem _
  refine ⟨y,eq,?_⟩
  simp [actualSlotTag,eq,guest_slot_literal,atomPair]

def actualFreeEdgeRole (S : AtomTemplate v g) (E : {e : Edge (S.free+S.fixed) // e∈S.graph.edges})
    (F : S.freeIncident) : Fin S.free :=
  if L : E.val.low.val<S.free then ⟨E.val.low.val,L⟩
  else ⟨E.val.high.val,(F E.val E.property).resolve_left L⟩

theorem actual_free_edge_role (S : AtomTemplate v g) (E : {e : Edge (S.free+S.fixed) // e∈S.graph.edges})
    (F : S.freeIncident) :
    Fin.castAdd S.fixed (actualFreeEdgeRole S E F)=E.val.low ∨
    Fin.castAdd S.fixed (actualFreeEdgeRole S E F)=E.val.high := by
  unfold actualFreeEdgeRole
  split
  · exact .inl (Fin.ext rfl)
  · exact .inr (Fin.ext rfl)

noncomputable def actualEdgeTag (S : AtomTemplate v g) (v0 : 0<v)
    (E : {e : Edge (S.free+S.fixed) // e∈S.graph.edges}) (F : S.freeIncident) :
    VariableTagSite v g where
  coord := (actualFreeEdgeRole S E F).val
  port T := match tupleRealization S T with
    | none => guestSlotPort S.guest ⟨0,v0⟩
    | some R => physicalPort (Edge.map R.embedding E.val)

theorem actual_edge_tag_reflect (S : AtomTemplate v g) (v0 : 0<v)
    (E : {e : Edge (S.free+S.fixed) // e∈S.graph.edges}) (F : S.freeIncident)
    {T : List (Fin v)} {R : AtomRealization S} (len : T.length=S.free) (q : tupleRealization S T=some R) :
    let t := actualEdgeTag S v0 E F
    ∃ y : Fin v,T[t.coord]?=some y ∧
      ((Sum.inl y : Name v g)=(atomPair (literalPort (t.port T))).1 ∨
      (Sum.inl y : Name v g)=(atomPair (literalPort (t.port T))).2) := by
  let x := actualFreeEdgeRole S E F
  let y := T[x.val]'(len.symm ▸ x.isLt)
  let t := actualEdgeTag S v0 E F
  have ts : t.coord=x.val := rfl
  have tp : t.port T=physicalPort (Edge.map R.embedding E.val) := by simp [t,actualEdgeTag,q]
  have e : R.embedding.toFun (Fin.castAdd S.fixed x)=y := by
    rw [tuple_realization_embedding len q,tuple_placement_on_slot]
  refine ⟨y,ts.symm ▸ List.getElem?_eq_getElem _,?_⟩
  rw [tp,physical_port_literal,←e]
  rcases actual_free_edge_role S E F with h|h
  · rw [h]
    simp only [atomPair]
    unfold Edge.map Edge.ofDistinct
    split
    · exact .inl rfl
    · exact .inr rfl
  · rw [h]
    simp only [atomPair]
    unfold Edge.map Edge.ofDistinct
    split
    · exact .inr rfl
    · exact .inl rfl

noncomputable def nativeAtomTagPlan (S : AtomTemplate v g) (v0 : 0<v) (F : S.freeIncident)
    (slotColor : Fin S.free→Fin c) (edgeColor : Edge (S.free+S.fixed)→Fin c) :
    List (VariableTagSite v g×Fin c) :=
  (List.finRange S.free).map (fun x => (actualSlotTag S v0 x,slotColor x)) ++
    S.graph.edges.attach.map (fun e => (actualEdgeTag S v0 e F,edgeColor e.val))

theorem native_atom_tag_has_coord (S : AtomTemplate v g) (v0 : 0<v) (F : S.freeIncident)
    (slotColor : Fin S.free→Fin c) (edgeColor : Edge (S.free+S.fixed)→Fin c)
    (tag : VariableTagSite v g×Fin c) (m : tag∈nativeAtomTagPlan S v0 F slotColor edgeColor) :
    tag.1.coord<S.free := by
  rcases List.mem_append.mp m with r|r
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp r
    exact x.isLt
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp r
    exact (actualFreeEdgeRole S e F).isLt

theorem native_atom_tag_reflects (S : AtomTemplate v g) (v0 : 0<v) (F : S.freeIncident)
    (slotColor : Fin S.free→Fin c) (edgeColor : Edge (S.free+S.fixed)→Fin c)
    {T : List (Fin v)} {R : AtomRealization S} (len : T.length=S.free) (ok : tupleRealization S T=some R)
    (tag : VariableTagSite v g×Fin c) (m : tag∈nativeAtomTagPlan S v0 F slotColor edgeColor) :
    ∃ y : Fin v,T[tag.1.coord]?=some y ∧
      ((Sum.inl y : Name v g)=(atomPair (literalPort (tag.1.port T))).1 ∨
        (Sum.inl y : Name v g)=(atomPair (literalPort (tag.1.port T))).2) := by
  rcases List.mem_append.mp m with r|r
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp r
    obtain ⟨y,q,e⟩ := actual_slot_tag_reflect S v0 x len
    exact ⟨y,q,.inr e⟩
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp r
    exact actual_edge_tag_reflect S v0 e F len ok

/-- A literal ordinary-atom template supplies the native slot and
physical-edge reads. Only strengthening its legal-label mask and
assigning the palette tags remain choices for the caller. -/
noncomputable def nativeAtomForecast (S : AtomTemplate v g) (v0 : 0<v) (free0 : 0<S.free) (F : S.freeIncident)
    (slotColor : Fin S.free→Fin c) (edgeColor : Edge (S.free+S.fixed)→Fin c)
    (mask : List (Fin v)→Bool) (weight : List (Fin v)→Rat) (cap : Rat)
    (cap0 : 0≤cap) (bound : ∀ T,Box (weight T) cap) : AtomTupleForecast v g c where
  free := S.free
  freePos := free0
  tags := nativeAtomTagPlan S v0 F slotColor edgeColor
  legal T := (tupleRealization S T).isSome && mask T
  weight := weight
  range := cap
  range0 := cap0
  weightBound := bound
  tagIndex := native_atom_tag_has_coord S v0 F slotColor edgeColor
  tagLabel := by
    intro T t m tag tagM
    simp only [Bool.and_eq_true] at m
    obtain ⟨d,_⟩ := m
    cases q : tupleRealization S T with
    | none => simp [q] at d
    | some R => exact native_atom_tag_reflects S v0 F slotColor edgeColor (label_tuple_length t) q tag tagM

/-- On an actual legal realization, the generated read ports are
exactly its guest slots and physical edges, in the existing proof's
native ordering. No extra artificial tag mentions a fixed anchor slot. -/
theorem native_atom_tags_exact (S : AtomTemplate v g) (v0 : 0<v) (F : S.freeIncident)
    (slotColor : Fin S.free→Fin c) (edgeColor : Edge (S.free+S.fixed)→Fin c)
    {T : List (Fin v)} {R : AtomRealization S} (len : T.length=S.free)
    (ok : tupleRealization S T=some R) :
    ((nativeAtomTagPlan S v0 F slotColor edgeColor).map (fun t => t.1.port T))=
      R.slots.map (guestSlotPort S.guest) ++ R.edges.map physicalPort := by
  simp only [nativeAtomTagPlan,AtomRealization.slots,AtomRealization.edges,List.map_append,List.map_map,
    Function.comp_def]
  congr 1
  · apply List.map_congr_left
    intro x _
    have p : R.embedding.toFun (Fin.castAdd S.fixed x)=T[x.val]'(len.symm ▸ x.isLt) := by
      rw [tuple_realization_embedding len ok,tuple_placement_on_slot]
    have g : T[x.val]?=some (R.embedding.toFun (Fin.castAdd S.fixed x)) := by
      rw [p]
      exact List.getElem?_eq_getElem _
    simp [actualSlotTag,g]
  · have ea : (fun e : {e : Edge (S.free+S.fixed) // e∈S.graph.edges} =>
        (actualEdgeTag S v0 e F).port T)=(fun e => physicalPort (Edge.map R.embedding e.val)) := by
      funext e
      simp [actualEdgeTag,ok]
    rw [ea]
    have t := congrArg (List.map (fun e => physicalPort (g := g) (Edge.map R.embedding e)))
      (List.attach_map_subtype_val S.graph.edges)
    simpa only [List.map_map,Function.comp_def] using t

theorem native_atom_ports_distinct (S : AtomTemplate v g) (R : AtomRealization S) :
    (R.slots.map (guestSlotPort S.guest) ++ R.edges.map (physicalPort (g := g))).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply List.pairwise_map.mpr
    apply R.slots_distinct.imp
    intro x y ne eq
    have d := congrArg literalPort eq
    rw [guest_slot_literal,guest_slot_literal] at d
    exact ne (Prod.mk.inj (Sum.inr.inj d)).2
  · apply List.pairwise_map.mpr
    apply R.edges_distinct.imp
    intro x y ne eq
    have d := congrArg literalPort eq
    rw [physical_port_literal,physical_port_literal] at d
    exact ne (Sum.inl.inj d)
  · intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hb
    exact Sum.inr_ne_inl eq

theorem native_atom_tags_distinct (S : AtomTemplate v g) (v0 : 0<v) (F : S.freeIncident)
    (slotColor : Fin S.free→Fin c) (edgeColor : Edge (S.free+S.fixed)→Fin c)
    {T : List (Fin v)} {R : AtomRealization S} (len : T.length=S.free)
    (ok : tupleRealization S T=some R) :
    ((nativeAtomTagPlan S v0 F slotColor edgeColor).map (fun t => t.1.port T)).Nodup := by
  rw [native_atom_tags_exact S v0 F slotColor edgeColor len ok]
  exact native_atom_ports_distinct S R

end BHPT.AtomPrep.PinMerge
