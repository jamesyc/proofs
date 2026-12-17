module
public import BHPT.ChainPartition
public import BHPT.DegreeLedger

@[expose] public section

namespace BHPT

namespace Graph

variable {v : Nat}

def touches (Q : List (Fin v)) (e : Edge v) : Bool :=
  decide (e.low∈Q ∨ e.high∈Q)

theorem touched_edges_le (G : Graph v) (Q : List (Fin v)) :
    (G.edges.filter (touches Q)).length ≤ (Q.map G.degree).sum := by
  let charges := (Q.map (fun x => G.edges.filter (incident x))).flatten
  have he : G.edges.filter (touches Q) ⊆ charges := by
    intro e hem
    have h := List.mem_filter.mp hem
    have ht : e.low∈Q ∨ e.high∈Q := by simpa [touches] using h.2
    rcases ht with ht | ht
    · exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨e.low,ht,rfl⟩,by simp [incident,h.1]⟩
    · exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨e.high,ht,rfl⟩,by simp [incident,h.1]⟩
  have unique : (G.edges.filter (touches Q)).Nodup := G.nodup.filter _
  have h := unique.length_le_of_subset he
  change (G.edges.filter (touches Q)).length ≤ (Q.map (fun x => (G.edges.filter (incident x)).length)).sum
  simpa only [charges,List.length_flatten,List.map_map,Function.comp_def] using h

theorem count_after_omit (G : Graph v) (L Q : List (Fin v))
    (inside : ∀ e ∈ G.edges, e.low∈L ∧ e.high∈L) :
    (G.induce (outside L Q)).edges.length + (G.edges.filter (touches Q)).length =
      G.edges.length := by
  have h : (G.induce (outside L Q)).edges =
      G.edges.filter (fun e => !touches Q e) := by
    change G.edges.filter (fun e => decide (e.low∈outside L Q ∧ e.high∈outside L Q)) = _
    apply List.filter_congr
    intro e he
    have hi := inside e he
    by_cases ha : e.low∈Q <;> by_cases hb : e.high∈Q <;>
      simp [touches,mem_outside,hi.1,hi.2,ha,hb]
  rw [h,Nat.add_comm]
  exact length_filter_split _ _

end Graph

namespace DegreeLedger

theorem sum_filter_as_weight (L : List α) (p : α → Bool) (f : α → Nat) :
    ((L.filter p).map f).sum = (L.map fun a => if p a then f a else 0).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : p a <;> simp [h,ih]

end DegreeLedger

namespace Tree

private def coreEntry (T : Tree) (x : Fin T.order) : DegreeLedger.Entry :=
  (T.coreGraph.degree x,T.graph.leafParent x)

private def coreData (T : Tree) : List DegreeLedger.Entry := T.coreLabels.map T.coreEntry

def removedCore (T : Tree) : List (Fin T.order) :=
  T.coreLabels.filter fun x => DegreeLedger.removed (T.coreEntry x)

def remainingCore (T : Tree) : List (Fin T.order) :=
  Graph.outside T.coreLabels T.removedCore

private theorem remove_count_cases (T : Tree) :
    DegreeLedger.count T.coreData DegreeLedger.removed = T.removedCore.length := by
  rw [DegreeLedger.count_eq_length_filter]
  simp only [coreData,removedCore,List.filter_map,List.length_map,Function.comp_def]

private theorem parent_count_cases (T : Tree) :
    DegreeLedger.count T.coreData Prod.snd ≤ T.leafParents := by
  rw [DegreeLedger.count_eq_length_filter]
  simp only [coreData, coreEntry, List.filter_map,List.length_map,Function.comp_def]
  unfold leafParents coreLabels
  exact (List.Sublist.filter _ List.filter_sublist).length_le

private theorem removed_degree_sum (T : Tree)
    (nonzero : ∀ a ∈ T.coreData, 1 ≤ a.1) :
    (T.removedCore.map T.coreGraph.degree).sum =
      (T.coreData.map DegreeLedger.charge).sum + T.removedCore.length := by
  calc
    _ = (T.coreData.map (fun a => if DegreeLedger.removed a then a.1 else 0)).sum := by
      rw [removedCore,DegreeLedger.sum_filter_as_weight,coreData,List.map_map]
      rfl
    _ = _ := by rw [DegreeLedger.cut_degree_identity _ nonzero, T.remove_count_cases]

private theorem core_degree_pos (T : Tree) (size : 2 ≤ T.coreCount)
    {x : Fin T.order} (hx : x ∈ T.coreLabels) :
    1 ≤ T.coreGraph.degree x := by
  have hlen : 0 < (T.coreLabels.erase x).length := by
    rw [List.length_erase_of_mem hx]
    change 0 < T.coreCount-1
    omega
  obtain ⟨y,hy⟩ := List.length_pos_iff_exists_mem.mp hlen
  have lDup : T.coreLabels.Nodup := (List.nodup_finRange _).filter _
  have hne : y ≠ x := fun eq => lDup.not_mem_erase (eq ▸ hy)
  obtain ⟨p⟩ := T.core_connected hx (List.mem_of_mem_erase hy)
  cases ht : p.tail with
  | nil =>
    have e : x=y := by simpa [ht] using p.endpoint
    exact False.elim (hne e.symm)
  | cons z zs =>
    have w := p.isWalk
    rw [ht] at w
    exact T.coreGraph.degree_pos_of_adj w.1

theorem remaining_original_degree_two (T : Tree) {x : Fin T.order}
    (h : x ∈ T.remainingCore) : T.graph.degree x = 2 := by
  have hh := Graph.mem_outside.mp h
  have notRemoved : DegreeLedger.removed (T.coreEntry x) = false := by
    cases hr : DegreeLedger.removed (T.coreEntry x)
    · rfl
    · exact False.elim (hh.2 (List.mem_filter.mpr ⟨hh.1,hr⟩))
  have hu : T.graph.leafParent x = false := by
    cases hp : T.graph.leafParent x
    · rfl
    · simp [DegreeLedger.removed,coreEntry,hp] at notRemoved
  have hd : ¬3 ≤ T.coreGraph.degree x := by
    intro e
    simp [DegreeLedger.removed,DegreeLedger.branch,coreEntry,e,hu] at notRemoved
  have same := T.original_degree_of_unmarked_core hh.1 hu
  have lower := (T.mem_coreLabels x).mp hh.1
  omega

/-- The structural cover used in the manuscript's 36p+18b bound.
Finding the chains is proved, not an extra hypothesis on the guests. -/
theorem actual_core_cover (T : Tree) (large : 2 ≤ T.coreCount) :
    Nonempty (CoreChainCover T) := by
  let H := T.coreGraph
  let L := T.coreLabels
  let Q := T.removedCore
  let R := T.remainingCore
  have lDup : L.Nodup := (List.nodup_finRange _).filter _
  have qDup : Q.Nodup := lDup.filter _
  have qSub : Q ⊆ L := fun {_} h => (List.mem_filter.mp h).1
  have rDup : R.Nodup := lDup.filter _
  have inside (e) (he : e∈H.edges) : e.low∈L ∧ e.high∈L :=
    ((T.graph.mem_induce L e).mp he).2
  have ld : 0 < L.length := by change 0 < T.coreCount; omega
  obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp ld
  have ce := T.core_edge_count hr
  have nz (a : DegreeLedger.Entry) (ha : a∈T.coreData) : 1 ≤ a.1 := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact T.core_degree_pos large hx
  have mark (a : DegreeLedger.Entry) (ha : a∈T.coreData) (hl : a.1=1) : a.2 = true := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact T.core_leaf_marked hx hl
  have hs : (T.coreData.map Prod.fst).sum = 2*(T.coreData.length-1) := by
    simp only [coreData,List.map_map,List.length_map,Function.comp_def,coreEntry]
    have hs := H.degree_sum L lDup inside
    have hc : H.edges.length+1 = L.length := ce
    have eql : 2*H.edges.length = 2*(L.length-1) := by omega
    exact hs.trans eql
  have largeData : 2 ≤ T.coreData.length := by simpa [coreData, coreCount, coreLabels] using large
  obtain ⟨hc,hz⟩ := DegreeLedger.tree_core_bounds T.coreData largeData nz mark T.parent_count_cases hs
  rw [T.remove_count_cases] at hc
  have degR (x : Fin T.order) (hx : x∈R) : (H.induce R).degree x ≤ 2 := by
    have a := H.degree_induce_le R x
    have b := T.graph.degree_induce_le L x
    have c := T.remaining_original_degree_two hx
    exact Nat.le_trans a (Nat.le_trans b (Nat.le_of_eq c))
  obtain ⟨P⟩ := H.partition_max_degree_two T.core_acyclic R rDup degR
  have vl : Q.length+R.length = L.length := Graph.count_split_vertices lDup qDup qSub
  have el : (H.induce R).edges.length + (H.edges.filter (Graph.touches Q)).length = H.edges.length :=
    H.count_after_omit L Q inside
  have cost := H.touched_edges_le Q
  have eqCost : (Q.map H.degree).sum = (T.coreData.map DegreeLedger.charge).sum + Q.length :=
    T.removed_degree_sum nz
  have cn := P.edgeCount
  have hChainBound : P.chains.length ≤ 2*T.leafParents := by
    change H.edges.length+1 = L.length at ce
    omega
  have sameLen : P.chains.flatten.length = R.length :=
    (List.perm_ext_iff_of_nodup P.noRepeat rDup).mpr P.allVertices |>.length_eq
  refine ⟨⟨Q.length,P.chains,?_,hc,hChainBound,P.noRepeat,?_,?_⟩⟩
  · rw [sameLen,vl]
    exact Nat.le_refl _
  · intro C hC i hi
    exact ((T.graph.adj_induce L).mp (P.along C hC i hi)).1
  · intro x hx
    exact T.remaining_original_degree_two ((P.allVertices x).mp hx)

/-- The original finite-tree structural stock required by the C/S/P
split, with all counts and actual disjoint path witnesses. -/
theorem vertex_stock : VertexStockLemma := by
  intro T
  by_cases h : 2 ≤ T.coreCount
  · obtain ⟨C⟩ := T.actual_core_cover h
    exact C.toStock
  · refine ⟨BarePacking.empty T,?_⟩
    unfold coreExcess
    omega

end Tree
end BHPT
