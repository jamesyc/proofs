module
public import BHPT.SmallCoreAssistedPeel
public import BHPT.SmallCoreOwnerLeafStock

@[expose] public section

namespace BHPT.SmallCore.Assisted
open DiffuseOwner BlockEligibility

private theorem belowCore_no_tip (T : Tree) (large : 2≤T.size) {u : Fin T.order}
    (off : u∉T.coreLabels) : tipCount T u=0 := by
  obtain ⟨r,hr⟩ := core_root T large
  change (withheldLeaves T.graph u).length=0
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v vm
  have adj := (withheld_degree _ _ _ vm).2
  have deg := (withheld_degree _ _ _ vm).1
  have notCore : v∉T.coreLabels := by
    rw [Tree.mem_coreLabels]
    omega
  obtain ⟨parent,pm,_,unique⟩ := tree_leaf_toward_live T _ r hr
    (fun z h => (T.mem_coreLabels z).mpr h) v notCore
  exact off ((unique u (T.graph.adj_symm adj)).symm ▸ pm)

theorem secondary_at_most_half (T : Tree) (large : 2≤T.size)
    (root : Fin T.order) (largest : ∀ u,tipCount T u≤tipCount T root)
    {v : Fin T.order} (other : v≠root) : 2*tipCount T v≤T.size := by
  by_cases empty : tipCount T v=0
  · simp [empty]
  have vm : v∈T.coreLabels := Classical.byContradiction (fun h => empty (belowCore_no_tip T large h))
  have rm : root∈T.coreLabels := Classical.byContradiction (fun h => by
    have rate := largest v
    rw [belowCore_no_tip T large h] at rate
    omega)
  let A := T.coreLabels.filter (fun u => decide (u=v ∨ u=root))
  have nd : A.Nodup := ((List.nodup_finRange _).filter _).filter _
  have nd' : ([v,root] : List (Fin T.order)).Nodup := by simp [other]
  have cmp : A.Perm [v,root] := by
    refine (List.perm_ext_iff_of_nodup nd nd').mpr ?_
    intro u
    simp only [A,List.mem_filter,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · exact And.right
    · intro h
      exact ⟨h.elim (fun e => e.symm ▸ vm) (fun e => e.symm ▸ rm),h⟩
  have ma := (cmp.map (tipCount T)).sum_nat
  change mass A (tipCount T)=tipCount T v+tipCount T root+0 at ma
  have lo : mass A (tipCount T)≤mass T.coreLabels (tipCount T) := by
    change ((T.coreLabels.filter (fun u => decide (u=v ∨ u=root))).map (tipCount T)).sum≤_
    rw [DegreeLedger.sum_filter_as_weight]
    exact DegreeLedger.sum_map_le _ _ _ (fun _ _ => by split <;> omega)
  have all := tip_partition T large
  have max := largest v
  omega

end BHPT.SmallCore.Assisted
