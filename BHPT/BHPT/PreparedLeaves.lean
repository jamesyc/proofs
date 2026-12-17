module
public import BHPT.LeafPacking
public import BHPT.Traversal

@[expose] public section

namespace BHPT.Graph

theorem only_neighbor (G : Graph v) {x y z : Fin v}
    (one : G.degree x=1) (h : G.Adj x y) (k : G.Adj x z) : y=z := by
  classical
  apply Classical.byContradiction
  intro ne
  let e := Edge.ofDistinct x y (adj_ne h)
  let f := Edge.ofDistinct x z (adj_ne k)
  have ef : e≠f := Edge.distinct_from_one_endpoint _ _ ne
  have em : e∈G.edges.filter (incident x) := by
    refine List.mem_filter.mpr ⟨mem_edge_of_adj _ h,?_⟩
    unfold e Edge.ofDistinct
    split <;> simp [incident,Edge.low,Edge.high]
  have fm : f∈G.edges.filter (incident x) := by
    refine List.mem_filter.mpr ⟨mem_edge_of_adj _ k,?_⟩
    unfold f Edge.ofDistinct
    split <;> simp [incident,Edge.low,Edge.high]
  have two := List.Nodup.length_le_of_subset (l₁ := [e,f])
    (l₂ := G.edges.filter (incident x)) (by simp [ef]) (fun {a} ha => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact em
      · exact fm)
  change 2 ≤ G.degree x at two
  omega

end BHPT.Graph

namespace BHPT.Leaf

open Binary
variable {m n w : Nat} {F : Family m}

theorem requests_nodup (P : Frames F w) : (requests P).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro i _
    apply nodup_key_of_injective_on _ _ ((List.nodup_finRange _).filter _)
    intro x y hx hy he
    have xh : (P i).active x=false := by simpa using (List.mem_filter.mp hx).2
    have yh : (P i).active y=false := by simpa using (List.mem_filter.mp hy).2
    exact (P i).parentInj xh yh ((P i).pinInj
      ((P i).parentActive x xh) ((P i).parentActive y yh) (congrArg Prod.fst he))
  · exact (List.nodup_finRange m).imp (fun {i j} ne x hx y hy eq => by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.snd eq))

/-- The preparation can be verified on actual guest degrees and edges.
There is no abstract leaf-existence premise for the terminal rejoin. -/
theorem leaf_edges_of_degrees (P : Frames F w)
    (one : ∀ i x, (P i).active x=false → (F i).graph.degree x=1)
    (chosen : ∀ i x, (P i).active x=false → (F i).graph.Adj x ((P i).parent x)) :
    LeafEdges P := by
  intro i x y hx he
  exact (F i).graph.only_neighbor (one i x hx) he (chosen i x hx)

theorem finish_partial (P : Frames F (hostOrder n)) {A : List (Directed (hostOrder n))}
    {allow reserve : Fin m × Fin (hostOrder n) → Bool}
    (B : PartialPayment (requests P) A allow reserve)
    (ok : Compatible P allow) (leafEdges : LeafEdges P)
    (oldDistinct : (oldNames P).Nodup) (restDistinct : (A.map Orientation.name).Nodup)
    (disjoint : ∀ e∈oldNames P, e ∉ A.map Orientation.name)
    (H U : Nat) (pos : 0<U)
    (ht : ∀ x, load B.requestRest Prod.fst x ≤ H)
    (hg : ∀ i, load B.requestRest Prod.snd i ≤ H)
    (hx : ∀ x, load B.arcRest Prod.snd x ≤ H)
    (many : ∀ t : Ticket (hostOrder n) m, t.request∈B.requestRest → t.edge∈B.arcRest →
        3*H+2*U+2*(2*B.requestRest.length/U) <
          (switchWitnesses B.paid allow reserve t).length) :
    Nonempty (Packing n F) := by
  obtain ⟨C⟩ := B.complete H U pos ht hg hx many
  exact finish_packing P C ok leafEdges oldDistinct restDistinct disjoint

end BHPT.Leaf
