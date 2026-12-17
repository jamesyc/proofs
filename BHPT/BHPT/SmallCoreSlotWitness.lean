module
public import BHPT.SmallCoreSlotCover
public import BHPT.SmallCoreAnchorMass
public import BHPT.SmallCoreForestTail

@[expose] public section

/-! Convert measured forest contact exposure into an actual bound on
missing entries of the slot-to-physical-row compatibility relation. -/
namespace BHPT.SmallCore
namespace SlotJoin

noncomputable def badAt {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) (a : Fin w) (x : Fin v) : Bool := by
  classical
  exact decide (¬H.Adj a (f.image x))

theorem badAt_spec {G : Graph v} {H : Graph w} {old : List (Fin v)}
    {f : PartialEmbedding G H old} {a : Fin w} {x : Fin v} :
    badAt f a x=true ↔ ¬H.Adj a (f.image x) := by
  classical
  simp [badAt]

noncomputable def contacts (T : Tree) (L : List (Edge T.order))
    (x : Fin T.order) : List (Fin T.order) := by
  classical
  exact (vertices L).filter (fun y => decide (T.graph.Adj x y))

theorem mem_contacts {T : Tree} {L : List (Edge T.order)} {x y : Fin T.order} :
    y∈contacts T L x ↔ y∈vertices L ∧ T.graph.Adj x y := by
  classical
  simp [contacts]

noncomputable def contactWitnesses (T : Tree) (L : List (Edge T.order)) (forest : List (Fin T.order))
    (hit : Fin T.order→Bool) : List (Fin T.order × Fin T.order) :=
  forest.flatMap (fun x => if hit x then (contacts T L x).map (Prod.mk x) else [])

noncomputable def badContactMass (T : Tree) (L : List (Edge T.order)) (forest : List (Fin T.order))
    (hit : Fin T.order→Bool) : Nat :=
  mass forest (fun x => if hit x then contactCount T (vertices L) x else 0)

theorem contactWitnesses_length (T : Tree) (L : List (Edge T.order))
    (forest : List (Fin T.order)) (hit : Fin T.order→Bool) :
    (contactWitnesses T L forest hit).length=badContactMass T L forest hit := by
  induction forest with
  | nil => rfl
  | cons x X ih =>
    change ((if hit x then List.map (Prod.mk x) (contacts T L x) else [])++
      contactWitnesses T L X hit).length =
      (if hit x then contactCount T (vertices L) x else 0)+badContactMass T L X hit
    rw [List.length_append,ih]
    cases hit x <;> simp [contacts,contactCount]

theorem contact_in_witnesses {T : Tree} {L : List (Edge T.order)}
    {forest : List (Fin T.order)} {hit : Fin T.order→Bool} {x y : Fin T.order}
    (hx : x∈forest) (bad : hit x=true) (hy : y∈vertices L) (edge : T.graph.Adj x y) :
    (x,y)∈contactWitnesses T L forest hit := by
  refine List.mem_flatMap.mpr ⟨x,hx,?_⟩
  rw [ite_eq_left bad]
  exact List.mem_map.mpr ⟨y,mem_contacts.mpr ⟨hy,edge⟩,rfl⟩

noncomputable def slotFailures {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) (L : List (Edge v)) (g : Edge w) : List (Edge v) := by
  classical
  exact L.filter (fun e => decide (¬Compatible f e g))

theorem slotFailures_spec {G : Graph v} {H : Graph w} {old : List (Fin v)}
    {f : PartialEmbedding G H old} {L : List (Edge v)} {g : Edge w} {e : Edge v} :
    e∈slotFailures f L g ↔ e∈L ∧ ¬Compatible f e g := by
  classical
  simp [slotFailures]

/-- All incompatible slots for this one physical row edge are charged
to *actual* original low-forest contacts with one of its endpoints.
Distinct source slots cannot select the same contact witness. -/
theorem failures_le_contact_mass (T : Tree) {H : Graph w} {old : List (Fin T.order)}
    (f : PartialEmbedding T.graph H old) {D : Nat} {L : List (Edge T.order)}
    (slots : InducedSlots T D L) (forest : List (Fin T.order)) (g : Edge w) (available : g∈H.edges)
    (onlyForest : ∀ x∈old, ∀ a, endpoint g a → ¬H.Adj a (f.image x) → x∈forest) :
    (slotFailures f L g).length≤
      badContactMass T L forest (badAt f g.low)+badContactMass T L forest (badAt f g.high) := by
  classical
  let Bad := slotFailures f L g
  let lo := contactWitnesses T L forest (badAt f g.low)
  let hi := contactWitnesses T L forest (badAt f g.high)
  let coded := (lo.map (Prod.mk false))++(hi.map (Prod.mk true))
  have caseWitness (e : {e : Edge T.order // e∈Bad}) :
      ∃ p∈coded, endpoint e.val p.2.2 := by
    have original := slotFailures_spec.mp e.property
    by_cases early : ∃ x∈old,T.graph.Adj e.val.low x ∧ ¬H.Adj g.low (f.image x)
    · obtain ⟨x,hx,miss,hostMiss⟩ := early
      have inForest := onlyForest x hx g.low (.inl rfl) hostMiss
      have endpointIn : e.val.low∈vertices L := mem_vertices.mpr ⟨e.val,original.1,.inl rfl⟩
      have inLo : (x,e.val.low)∈lo :=
        contact_in_witnesses inForest (badAt_spec.mpr hostMiss) endpointIn (T.graph.adj_symm miss)
      exact ⟨(false,x,e.val.low),List.mem_append_left _ (List.mem_map.mpr ⟨_,inLo,rfl⟩),.inl rfl⟩
    · have later : ∃ x∈old,T.graph.Adj e.val.high x ∧ ¬H.Adj g.high (f.image x) := by
        apply Classical.byContradiction
        intro no
        apply original.2
        refine ⟨available,?_,?_⟩
        · intro x hx adj
          exact Classical.byContradiction (fun h => early ⟨x,hx,adj,h⟩)
        · intro x hx adj
          exact Classical.byContradiction (fun h => no ⟨x,hx,adj,h⟩)
      obtain ⟨x,hx,miss,hostMiss⟩ := later
      have inForest := onlyForest x hx g.high (.inr rfl) hostMiss
      have endpointIn : e.val.high∈vertices L := mem_vertices.mpr ⟨e.val,original.1,.inr rfl⟩
      have inHi : (x,e.val.high)∈hi :=
        contact_in_witnesses inForest (badAt_spec.mpr hostMiss) endpointIn (T.graph.adj_symm miss)
      exact ⟨(true,x,e.val.high),List.mem_append_right _ (List.mem_map.mpr ⟨_,inHi,rfl⟩),.inr rfl⟩
  let pick (e : {e : Edge T.order // e∈Bad}) := Classical.choose (caseWitness e)
  have distinctBad : Bad.Nodup := slots.distinct.filter _
  have mapND : (Bad.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have sourceND : Bad.attach.Nodup :=
    List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) mapND
  have injective {e g' : {e : Edge T.order // e∈Bad}} (eq : pick e=pick g') : e=g' := by
    have he := (Classical.choose_spec (caseWitness e)).2
    have hg := (Classical.choose_spec (caseWitness g')).2
    change endpoint e.val (pick e).2.2 at he
    change endpoint g'.val (pick g').2.2 at hg
    rw [eq] at he
    exact Subtype.ext (slot_unique slots (slotFailures_spec.mp e.property).1
      (slotFailures_spec.mp g'.property).1 he hg)
  have imagesND : (Bad.attach.map pick).Nodup :=
    List.pairwise_map.mpr (sourceND.imp (fun ne h => ne (injective h)))
  have subset : Bad.attach.map pick⊆coded := by
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact (Classical.choose_spec (caseWitness e)).1
  have le := imagesND.length_le_of_subset subset
  change (Bad.attach.map pick).length ≤ (lo.map (Prod.mk false)++hi.map (Prod.mk true)).length at le
  simp only [List.length_map,List.length_attach,List.length_append] at le
  change Bad.length≤lo.length+hi.length at le
  simpa only [lo,hi,contactWitnesses_length,Bad] using le

/-- The witness mass is the actual weighted-hit value of the revealed
original forest images against an earlier unavailable-neighbor list. -/
theorem contact_mass_of_trace (T : Tree) (L : List (Edge T.order))
    (forest : List (Fin T.order)) (image : Fin T.order→Fin w) (targets : List (Fin w))
    (hit : Fin T.order→Bool) (same : ∀ x∈forest, hit x=true ↔ image x∈targets) :
    badContactMass T L forest hit =
      ForestRun.weightedHits targets (forest.map (contactCount T (vertices L))) (forest.map image) := by
  induction forest with
  | nil => rfl
  | cons x X ih =>
    have tail := ih (fun y hy => same y (List.mem_cons_of_mem _ hy))
    have here := same x List.mem_cons_self
    change (if hit x then contactCount T (vertices L) x else 0)+
      badContactMass T L X hit = (if image x∈targets then contactCount T (vertices L) x else 0)+
      ForestRun.weightedHits targets (X.map (contactCount T (vertices L))) (X.map image)
    simp only [tail,here]

end SlotJoin
end BHPT.SmallCore
