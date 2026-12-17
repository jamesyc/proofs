module
public import BHPT.SmallCoreSlotWitness

@[expose] public section

/-! Left-side degree bound: a fixed abstract slot can miss only the
physical rows witnessed by already exposed incident forest vertices. -/
namespace BHPT.SmallCore
namespace SlotJoin

noncomputable def rowFailures {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) (R : List (Edge w)) (e : Edge v) : List (Edge w) := by
  classical
  exact R.filter (fun g => decide (¬Compatible f e g))

theorem rowFailures_spec {G : Graph v} {H : Graph w} {old : List (Fin v)}
    {f : PartialEmbedding G H old} {R : List (Edge w)} {g : Edge w} {e : Edge v} :
    g∈rowFailures f R e ↔ g∈R ∧ ¬Compatible f e g := by
  classical
  simp [rowFailures]

noncomputable def targets {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) (R : List (Edge w)) (x : Fin v) : List (Fin w) :=
  (vertices R).filter fun y => badAt f y x

theorem mem_targets {G : Graph v} {H : Graph w} {old : List (Fin v)}
    {f : PartialEmbedding G H old} {R : List (Edge w)} {x : Fin v} {y : Fin w} :
    y∈targets f R x ↔ y∈vertices R ∧ ¬H.Adj y (f.image x) := by
  rw [targets,List.mem_filter,badAt_spec]

noncomputable def sourceContacts {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) (R : List (Edge w)) (forest : List (Fin v)) (u : Fin v) :
    List (Fin v × Fin w) := by
  classical
  exact (forest.filter (fun x => decide (G.Adj u x))).flatMap
    (fun x => (targets f R x).map (Prod.mk x))

theorem sourceContacts_bound {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) (R : List (Edge w)) (forest : List (Fin v)) (u : Fin v)
    (fn : forest.Nodup) (D : Nat) (localCap : ∀ x∈forest,(targets f R x).length≤D) :
    (sourceContacts f R forest u).length≤G.degree u*D := by
  classical
  let S := forest.filter (fun x => decide (G.Adj u x))
  have sn : S.Nodup := fn.filter _
  have deg : S.length≤G.degree u := adjacent_label_count G u S sn
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have n := DegreeLedger.sum_map_le S (fun x => (targets f R x).length) (fun _ => D)
    (fun x h => localCap x (List.mem_filter.mp h).1)
  rw [DegreeLedger.sum_map_const] at n
  have l : (sourceContacts f R forest u).length=(S.map (fun x => (targets f R x).length)).sum := by
    simp [sourceContacts,S,List.length_flatMap]
  rw [l,Nat.mul_comm (G.degree u) D]
  exact Nat.le_trans n (Nat.mul_le_mul_left _ deg)

theorem sourceContacts_mem {G : Graph v} {H : Graph w} {old : List (Fin v)}
    {f : PartialEmbedding G H old} {R : List (Edge w)} {forest : List (Fin v)} {u x : Fin v}
    {y : Fin w} (hx : x∈forest) (adj : G.Adj u x) (hy : y∈targets f R x) :
    (x,y)∈sourceContacts f R forest u := by
  classical
  exact List.mem_flatMap.mpr
    ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true adj⟩,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

/-- Match each incompatible physical edge to one real previously
unavailable endpoint. A physical matching prevents witness collisions.
The right side only uses exact original source degrees. -/
theorem rows_le_original_degree {G : Graph v} {H : Graph w} {old : List (Fin v)}
    (f : PartialEmbedding G H old) (R : List (Edge w)) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin v)) (fn : forest.Nodup)
    (onlyForest : ∀ x∈old, ∀ a∈vertices R, ¬H.Adj a (f.image x) → x∈forest)
    (D : Nat) (localCap : ∀ x∈forest,(targets f R x).length≤D) (e : Edge v) :
    (rowFailures f R e).length≤(G.degree e.low+G.degree e.high)*D := by
  classical
  let Bad := rowFailures f R e
  let lo := sourceContacts f R forest e.low
  let hi := sourceContacts f R forest e.high
  let coded := (lo.map (Prod.mk false))++(hi.map (Prod.mk true))
  have witness (g : {g : Edge w // g∈Bad}) : ∃ p∈coded, endpoint g.val p.2.2 := by
    have src := rowFailures_spec.mp g.property
    by_cases ll : ∃ x∈old,G.Adj e.low x ∧ ¬H.Adj g.val.low (f.image x)
    · obtain ⟨x,hx,need,blocked⟩ := ll
      have target : g.val.low∈vertices R := mem_vertices.mpr ⟨g.val,src.1,.inl rfl⟩
      have inLo : (x,g.val.low)∈lo :=
        sourceContacts_mem (onlyForest x hx _ target blocked) need (mem_targets.mpr ⟨target,blocked⟩)
      exact ⟨(false,x,g.val.low),List.mem_append_left _ (List.mem_map.mpr ⟨_,inLo,rfl⟩),.inl rfl⟩
    · have hh : ∃ x∈old,G.Adj e.high x ∧ ¬H.Adj g.val.high (f.image x) := by
        apply Classical.byContradiction
        intro no
        apply src.2
        refine ⟨available src.1,?_,?_⟩
        · intro x hx adj
          exact Classical.byContradiction (fun bad => ll ⟨x,hx,adj,bad⟩)
        · intro x hx adj
          exact Classical.byContradiction (fun bad => no ⟨x,hx,adj,bad⟩)
      obtain ⟨x,hx,need,blocked⟩ := hh
      have target : g.val.high∈vertices R := mem_vertices.mpr ⟨g.val,src.1,.inr rfl⟩
      have inHi : (x,g.val.high)∈hi :=
        sourceContacts_mem (onlyForest x hx _ target blocked) need (mem_targets.mpr ⟨target,blocked⟩)
      exact ⟨(true,x,g.val.high),List.mem_append_right _ (List.mem_map.mpr ⟨_,inHi,rfl⟩),.inr rfl⟩
  let pick (g : {g : Edge w // g∈Bad}) := Classical.choose (witness g)
  have badND : Bad.Nodup := rn.filter _
  have mapND : (Bad.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have sourceND : Bad.attach.Nodup :=
    List.Pairwise.of_map Subtype.val (fun _ _ ne eq => ne (congrArg Subtype.val eq)) mapND
  have injective {a b : {g : Edge w // g∈Bad}} (eq : pick a=pick b) : a=b := by
    have ea := (Classical.choose_spec (witness a)).2
    have eb := (Classical.choose_spec (witness b)).2
    change endpoint a.val (pick a).2.2 at ea
    change endpoint b.val (pick b).2.2 at eb
    rw [eq] at ea
    exact Subtype.ext (matching a.val (rowFailures_spec.mp a.property).1
      b.val (rowFailures_spec.mp b.property).1 (pick b).2.2 ea eb)
  have imagesND : (Bad.attach.map pick).Nodup :=
    List.pairwise_map.mpr (sourceND.imp (fun ne h => ne (injective h)))
  have subset : Bad.attach.map pick⊆coded := by
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    exact (Classical.choose_spec (witness e)).1
  have le := imagesND.length_le_of_subset subset
  change (Bad.attach.map pick).length ≤ (lo.map (Prod.mk false)++hi.map (Prod.mk true)).length at le
  simp only [List.length_map,List.length_attach,List.length_append] at le
  rw [Nat.add_mul]
  exact Nat.le_trans le (Nat.add_le_add
    (sourceContacts_bound f R forest e.low fn D localCap)
    (sourceContacts_bound f R forest e.high fn D localCap))

theorem rows_le_slot_degree (T : Tree) {H : Graph w} {old : List (Fin T.order)}
    (f : PartialEmbedding T.graph H old) (R : List (Edge w)) (rn : R.Nodup)
    (matching : physicalMatching R) (available : R⊆H.edges)
    (forest : List (Fin T.order)) (fn : forest.Nodup)
    (onlyForest : ∀ x∈old, ∀ a∈vertices R, ¬H.Adj a (f.image x) → x∈forest)
    (D K : Nat) (localCap : ∀ x∈forest,(targets f R x).length≤D)
    {L : List (Edge T.order)} (slots : InducedSlots T K L) {e : Edge T.order} (he : e∈L) :
    (rowFailures f R e).length≤(2*K)*D := by
  have degree := (slot_edges_orig T slots he).2
  have both := Nat.add_le_add degree.1 degree.2
  have bound := rows_le_original_degree f R rn matching available forest fn onlyForest D localCap e
  exact Nat.le_trans bound (Nat.mul_le_mul_right D (by omega))

end SlotJoin
end BHPT.SmallCore
