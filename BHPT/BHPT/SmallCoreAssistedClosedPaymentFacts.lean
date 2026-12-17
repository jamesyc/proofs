module
public import BHPT.SmallCoreAssistedTestPartition

@[expose] public section

namespace BHPT.SmallCore.Assisted

theorem debited_clique_adj {Q : List (Fin w)} {D : List (Edge w)} {x y : Fin w}
    (hx : x∈Q) (hy : y∈Q) :
    (debitForest (cliqueZone Q) D).Adj x y ↔
      (debitForest (Edge.graphComplete w) D).Adj x y := by
  constructor
  · rintro ⟨e,hm,h⟩
    have a := mem_debitForest.mp hm
    exact ⟨e,mem_debitForest.mpr ⟨Edge.mem_complete e,a.2⟩,h⟩
  · rintro ⟨e,hm,h | h⟩
    · have hQ : e∈(cliqueZone Q).edges :=
        (Graph.mem_induce _ _ _).mpr ⟨Edge.mem_complete e,h.1.symm ▸ hx,h.2.symm ▸ hy⟩
      exact ⟨e,mem_debitForest.mpr ⟨hQ,(mem_debitForest.mp hm).2⟩,.inl h⟩
    · have hQ : e∈(cliqueZone Q).edges :=
        (Graph.mem_induce _ _ _).mpr ⟨Edge.mem_complete e,h.2.symm ▸ hy,h.1.symm ▸ hx⟩
      exact ⟨e,mem_debitForest.mpr ⟨hQ,(mem_debitForest.mp hm).2⟩,.inr h⟩

theorem now_available {past : DirectedSystem w} (nl : noLoops past)
    {Q : List (Fin w)} {x y : Fin w} (hx : x∈Q) (hy : y∈Q)
    (neq : x≠y) (new : ¬incidentTo past x y) :
    (debitForest (cliqueZone Q) (orientedDebit past nl)).Adj x y := by
  apply (debited_clique_adj hx hy).mpr
  let e := Edge.ofDistinct x y neq
  have m : e∈(debitForest (Edge.graphComplete w) (orientedDebit past nl)).edges := by
    refine mem_debitForest.mpr ⟨Edge.mem_complete _,fun h => new ((incident_debit_name nl).mp ?_)⟩
    exact List.mem_map.mpr ⟨e,h,Leaf.name_ofDistinct _⟩
  exact edge_from_both _ m (ofDistinct_incident neq) (by
    change endpoint (Edge.ofDistinct x y neq) y
    have he : other x e=y := other_ofDistinct neq
    exact (congrArg (endpoint e) he).mp (other_is_endpoint x e)) neq

namespace ClosedSource
open DiffuseOwner
variable {T : Tree} {q K n b : Nat} (U : ClosedSource T q K n b)

theorem free_core_tips (u : Fin T.order) :
    freeTips T (finalLive U.fixed U.steps) u=withheldLeaves T.graph u := by
  unfold freeTips
  apply List.filter_eq_self.mpr
  intro y hy
  have hd := (withheld_degree _ _ _ hy).1
  change (!decide (y∈finalLive U.fixed U.steps))=true
  by_cases z : y∈finalLive U.fixed U.steps
  · have hi := (T.mem_coreLabels y).mp ((U.core_live y).mp z)
    omega
  · simp [z]

theorem center_or_donor (u : Fin T.order) (hu : u∈finalLive U.fixed U.steps) :
    u=U.g₀ ∨ u=U.g₁ ∨ u∈U.centers ∨ u∈donorSites U.steps := by
  rw [finalLive,List.map_reverse,List.mem_append,List.mem_reverse] at hu
  rcases hu with hu|hu
  · rcases (roster_split U.steps u).mp hu with h|h
    · exact .inr (.inr (.inl (U.steps_center_list.mem_iff.mp h)))
    · exact .inr (.inr (.inr h))
  · rcases List.mem_cons.mp hu with e|e
    · exact .inl e
    · exact .inr (.inl (List.eq_of_mem_singleton e))

theorem center_bundle_live : (U.g₀::U.g₁::U.centers)⊆finalLive U.fixed U.steps :=
  fun u hu => (U.core_live u).mpr (U.core hu)

theorem occupied_literal {A : Graph w} (f : PartialEmbedding T.graph A (finalLive U.fixed U.steps))
    {Q W : List (Fin w)} (g₀ : f.image U.g₀∈Q) (g₁ : f.image U.g₁∈Q)
    (hq : ∀ u∈U.centers,f.image u∈Q)
    (hw : ∀ u∈donorSites U.steps,f.image u∈W)
    (apart : ∀ x∈W,x∉Q) (x : Fin w) :
    x∈(finalLive U.fixed U.steps).map f.image ∧ x∈Q ↔
      x∈(U.g₀::U.g₁::U.centers).map f.image := by
  constructor
  · rintro ⟨m,ql⟩
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp m
    apply List.mem_map.mpr
    have h := U.center_or_donor u um
    rcases h with h|h
    · exact ⟨u,List.mem_cons.mpr (.inl h),rfl⟩
    · rcases h with h|h
      · exact ⟨u,List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl h)),rfl⟩
      · rcases h with h|h
        · exact ⟨u,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h),rfl⟩
        · exact False.elim (apart _ (hw u h) ql)
  · intro hm
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp hm
    refine ⟨List.mem_map.mpr ⟨u,U.center_bundle_live um,rfl⟩,?_⟩
    rcases List.mem_cons.mp um with e|h
    · exact e.symm ▸ g₀
    · rcases List.mem_cons.mp h with e|h
      · exact e.symm ▸ g₁
      · exact hq u h

/-- The whole native core payment never spends an edge of the
assisted star panel; both of its endpoints in Q would correspond
to two independent original source sites. -/
theorem paid_core_outside {A : Graph w} (f : PartialEmbedding T.graph A (finalLive U.fixed U.steps))
    {Q W : List (Fin w)} (g₀ : f.image U.g₀∈Q) (g₁ : f.image U.g₁∈Q)
    (hq : ∀ u∈U.centers,f.image u∈Q) (hw : ∀ u∈donorSites U.steps,f.image u∈W)
    (apart : ∀ x∈W,x∉Q) :
    ∀ e∈f.payment (fun _ => true),e∉(cliqueZone Q).edges := by
  intro e he intr
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp he
  have h := (Graph.mem_induce _ _ _).mp intr
  have u := (PartialEmbedding.mem_ownedSource.mp s.property)
  have live₀ : f.image s.val.low∈(finalLive U.fixed U.steps).map f.image := List.mem_map.mpr ⟨s.val.low,u.2.1,rfl⟩
  have live₁ : f.image s.val.high∈(finalLive U.fixed U.steps).map f.image := List.mem_map.mpr ⟨s.val.high,u.2.2.1,rfl⟩
  have m : f.image s.val.low∈Q ∧ f.image s.val.high∈Q := by
    rcases f.transport_ends s with ⟨l,r⟩|⟨l,r⟩
    · exact ⟨l ▸ h.2.1,r ▸ h.2.2⟩
    · exact ⟨l ▸ h.2.2,r ▸ h.2.1⟩
  have v₀ := (U.occupied_literal f g₀ g₁ hq hw apart _).mp ⟨live₀,m.1⟩
  have v₁ := (U.occupied_literal f g₀ g₁ hq hw apart _).mp ⟨live₁,m.2⟩
  obtain ⟨z₀,src₀,eq₀⟩ := List.mem_map.mp v₀
  obtain ⟨z₁,src₁,eq₁⟩ := List.mem_map.mp v₁
  have k₀ := f.injectiveOn (U.center_bundle_live src₀) u.2.1 eq₀
  have k₁ := f.injectiveOn (U.center_bundle_live src₁) u.2.2.1 eq₁
  exact U.independent _ (k₀ ▸ src₀) _ (k₁ ▸ src₁) ⟨s.val,u.1,.inl ⟨rfl,rfl⟩⟩

end ClosedSource
end BHPT.SmallCore.Assisted
