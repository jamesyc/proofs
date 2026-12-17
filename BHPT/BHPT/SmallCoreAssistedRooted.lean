module
public import BHPT.SmallCoreAssistedSourceCharge
public import BHPT.SmallCoreAssistedInterleaveStock

@[expose] public section

namespace BHPT.SmallCore.Assisted

variable {T : Tree}

def donorSites (L : List (CoreMove v)) : List (Fin v) :=
  (L.filter (fun z => !z.2)).map Prod.fst

theorem roster_split (L : List (CoreMove v)) (u : Fin v) :
    u∈L.map Prod.fst ↔ u∈sampled L ∨ u∈donorSites L := by
  constructor
  · intro hm
    obtain ⟨r,rm,re⟩ := List.mem_map.mp hm
    cases b : r.2
    · exact .inr (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨rm,by simp [b]⟩,re⟩)
    · exact .inl (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨rm,b⟩,re⟩)
  · intro h
    rcases h with h|h <;> obtain ⟨r,rm,re⟩ := List.mem_map.mp h <;>
      exact List.mem_map.mpr ⟨r,(List.mem_filter.mp rm).1,re⟩

theorem sampled_append (A B : List (CoreMove v)) :
    sampled (A++B)=sampled A++sampled B := by simp [sampled,List.filter_append]

theorem donor_append (A B : List (CoreMove v)) :
    donorSites (A++B)=donorSites A++donorSites B := by simp [donorSites,List.filter_append]

theorem prev_nbr_single (T : Tree) (root x : Fin T.order) (D : List (Fin T.order))
    (nd : D.Nodup) (order : ∀ y∈D,T.graph.depth root y≤T.graph.depth root x) :
    (visibleNeighbors (T:=T) (old:=D) x).length≤1 := by
  classical
  let N := visibleNeighbors (T:=T) (old:=D) x
  by_cases e : N=[]
  · simp [N,e]
  · obtain ⟨u,um⟩ := List.exists_mem_of_ne_nil N e
    have nn : N.Nodup := nd.filter _
    have sub : N⊆[u] := by
      intro v vm
      have a := visible_neighbors_iff.mp um
      have b := visible_neighbors_iff.mp vm
      exact List.mem_singleton.mpr
        (earlier_neighbor_unique T root b.2 a.2 (order v b.1) (order u a.1))
    exact nn.length_le_of_subset sub

theorem visible_neighbors_append (T : Tree) (x : Fin T.order) (A B : List (Fin T.order)) :
    visibleNeighbors (T:=T) (old:=A++B) x =
      visibleNeighbors (T:=T) (old:=A) x++visibleNeighbors (T:=T) (old:=B) x := by
  classical simp [visibleNeighbors,List.filter_append]

theorem image_occ_core {A : Graph w} {fixed : List (Fin T.order)} {done : List (CoreMove T.order)}
    (P : PartialEmbedding T.graph A (done.map Prod.fst++fixed)) (Q W : List (Fin w))
    (dis : ∀ x∈W,x∉Q) (donor : ∀ u∈donorSites done,P.image u∈W)
    (center : ∀ u∈sampled done,P.image u∈Q) :
    (centerOccupied P Q).length≤(sampled done).length+fixed.length := by
  classical
  let F := (done.map Prod.fst).filter (fun z => decide (P.image z∈Q))
  have eq : F=sampled done := by
    unfold F sampled
    rw [List.filter_map]
    apply congrArg (List.map Prod.fst)
    apply List.filter_congr
    intro a am
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Function.comp_def]
    cases tag : a.2
    · have m : a.1∈donorSites done := List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨am,by simp [tag]⟩,rfl⟩
      exact ⟨fun h => False.elim (dis _ (donor _ m) h),by simp⟩
    · have m : a.1∈sampled done := List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨am,tag⟩,rfl⟩
      exact ⟨fun _ => rfl,fun _ => center _ m⟩
  unfold centerOccupied
  rw [List.map_append,List.filter_append,List.length_append,List.filter_map]
  change (F.map P.image).length+_≤_
  rw [List.length_map,eq]
  have bound := List.length_filter_le (fun z => decide (z∈Q)) (fixed.map P.image)
  rw [List.length_map] at bound
  omega

end BHPT.SmallCore.Assisted
