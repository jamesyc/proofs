module
public import BHPT.SmallCorePartnerCharge
public import BHPT.SmallCoreOwnerLeafStock
public import BHPT.SmallCoreRegularInput

@[expose] public section

namespace BHPT.SmallCore.Regular
open DiffuseOwner


namespace Partner

variable (T : Tree)

theorem maximal : ∃ r,∀ u,tipCount T u≤tipCount T r := by
  let S := (List.finRange T.order).map (tipCount T)
  have h : S≠[] := by
    have hit : tipCount T ⟨0,T.nonempty⟩ ∈ S := List.mem_map_of_mem (List.mem_finRange _)
    exact fun eq => List.not_mem_nil (eq ▸ hit)
  cases eq : S.max? with
  | none => exact False.elim (h (List.max?_eq_none_iff.mp eq))
  | some a =>
    obtain ⟨m,cap⟩ := List.max?_eq_some_iff.mp eq
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp m
    exact ⟨r,fun u => cap _ (List.mem_map_of_mem (List.mem_finRange u))⟩

noncomputable def pivot := Classical.choose (maximal T)
theorem dominant (u : Fin T.order) : tipCount T u≤tipCount T (pivot T) :=
  Classical.choose_spec (maximal T) u

noncomputable def rest :=
  T.coreLabels.filter (fun u => decide (u≠pivot T))

noncomputable def sites :=
  pivot T::orderedForest T (pivot T) (rest T)

theorem rest_nd : (rest T).Nodup := ((List.nodup_finRange _).filter _).filter _
theorem apart : pivot T∉rest T := by simp [rest]

theorem shape (x : Fin T.order) :
    x∈sites T ↔ x=pivot T ∨ x∈T.coreLabels := by
  rw [sites,List.mem_cons,(orderedForest_perm T _ _).mem_iff]
  simp [rest]; grind

theorem includes : T.coreLabels⊆sites T := fun _ h => (shape _ _).mpr (.inr h)
theorem plant : pivot T∈sites T := List.mem_cons_self
theorem small : (rest T).length≤T.coreCount := List.length_filter_le _ _
theorem width : (sites T).length≤T.coreCount+1 := by
  rw [sites,List.length_cons,(orderedForest_perm T _ _).length_eq]
  exact Nat.add_le_add_right (small T) _
theorem unique : (sites T).Nodup :=
  List.nodup_cons.mpr ⟨fun h => apart T ((orderedForest_perm _ _ _).mem_iff.mp h),
      (orderedForest_perm _ _ _).nodup_iff.mpr (rest_nd T)⟩

theorem root_intact {u : Fin T.order} (m : u∈withheldLeaves T.graph (pivot T)) :
    u∉sites T := by
  obtain ⟨one,adj⟩ := tip_membership.mp m
  intro s
  rcases (shape T _).mp s with e|h
  · exact T.graph.adj_ne adj e.symm
  · have := (Tree.mem_coreLabels T _).mp h
    omega

end Partner
end BHPT.SmallCore.Regular
