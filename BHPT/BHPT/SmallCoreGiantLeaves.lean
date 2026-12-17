module
public import BHPT.SmallCoreAnchor

@[expose] public section

/-! Giant pivots withhold their original degree-one spokes. Each
nonleaf neighbor can instead be charged a different original
nonpivot edge, so the charges never compete with the withheld leaves. -/
namespace BHPT.SmallCore

variable {v : Nat}

def spokes (G : Graph v) (r : Fin v) : List (Edge v) := G.edges.filter (Graph.incident r)

theorem mem_spokes (G : Graph v) (r : Fin v) (e : Edge v) :
    e∈spokes G r ↔ e∈G.edges ∧ endpoint e r := by simp [spokes,Graph.incident,endpoint]

theorem edge_from_both (G : Graph v) {e : Edge v} (he : e∈G.edges)
    {x y : Fin v} (hx : endpoint e x) (hy : endpoint e y) (ne : x≠y) :
    G.Adj x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (ne rfl)
  · exact ⟨e,he,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨e,he,.inr ⟨rfl,rfl⟩⟩
  · exact False.elim (ne rfl)

theorem spoke_other_neighbor (G : Graph v) (r : Fin v) {e : Edge v}
    (he : e∈spokes G r) : G.Adj r (other r e) := by
  have h := (mem_spokes G r e).mp he
  exact edge_from_both G h.1 h.2 (other_is_endpoint r e) (other_ne r e h.2)

theorem same_other_of_spokes (G : Graph v) (r : Fin v) {e f : Edge v}
    (he : e∈spokes G r) (hf : f∈spokes G r) (eq : other r e=other r f) : e=f := by
  have eh := (mem_spokes G r e).mp he
  have fh := (mem_spokes G r f).mp hf
  calc
    e = Edge.ofDistinct r (other r e) (other_ne r e eh.2) := (other_recovers r e eh.2).symm
    _ = Edge.ofDistinct r (other r f) (other_ne r f fh.2) := by congr 1
    _ = f := other_recovers r f fh.2

def leafSpokes (G : Graph v) (r : Fin v) : List (Edge v) :=
  (spokes G r).filter (fun e => decide (G.degree (other r e)=1))

def nonleafSpokes (G : Graph v) (r : Fin v) : List (Edge v) :=
  (spokes G r).filter (fun e => !decide (G.degree (other r e)=1))

def withheldLeaves (G : Graph v) (r : Fin v) : List (Fin v) :=
  (leafSpokes G r).map (other r)

theorem withheld_distinct (G : Graph v) (r : Fin v) : (withheldLeaves G r).Nodup := by
  apply List.pairwise_map.mpr
  have nd : (leafSpokes G r).Nodup := (G.nodup.filter _).filter _
  exact nd.imp_of_mem (fun he hf ne eq => ne (same_other_of_spokes G r
    (List.mem_filter.mp he).1 (List.mem_filter.mp hf).1 eq))

theorem withheld_degree (G : Graph v) (r x : Fin v) (h : x ∈ withheldLeaves G r) :
    G.degree x=1 ∧ G.Adj r x := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  obtain ⟨orig,leaf⟩ := List.mem_filter.mp he
  exact ⟨of_decide_eq_true leaf,spoke_other_neighbor G r orig⟩

theorem withheld_only_parent (G : Graph v) (r x y : Fin v) (hx : x∈withheldLeaves G r)
    (edge : G.Adj x y) : y=r := by
  have h := withheld_degree G r x hx
  by_cases eq : y=r
  · exact eq
  · have two := G.degree_two_of_distinct_neighbors edge (G.adj_symm h.2) eq
    omega

private theorem alternate_edge (G : Graph v) (r : Fin v) {e : Edge v}
    (he : e∈nonleafSpokes G r) :
    ∃ f∈G.edges, endpoint f (other r e) ∧ ¬endpoint f r := by
  obtain ⟨orig,notLeaf⟩ := List.mem_filter.mp he
  have hit := spoke_other_neighbor G r orig
  let y := other r e
  have positive : 0<G.degree y := G.degree_pos_of_adj (G.adj_symm hit)
  have ne : G.degree y≠1 := by simpa using notLeaf
  have big : 2≤G.degree y := by omega
  let L := G.edges.filter (Graph.incident y)
  apply Classical.byContradiction
  intro none
  have sub : L⊆[e] := by
    intro f hf
    have j := (mem_spokes G y f).mp hf
    have root : endpoint f r := Classical.byContradiction
      (fun no => none ⟨f,j.1,j.2,no⟩)
    have hfR := (mem_spokes G r f).mpr ⟨j.1,root⟩
    have otherEq : y=other r f := ((endpoint_left_or_other root).mp j.2).resolve_left
      (other_ne _ _ ((mem_spokes G r e).mp orig).2).symm
    have eF := same_other_of_spokes G r orig hfR otherEq
    simp [eF]
  have le := List.Nodup.length_le_of_subset (G.nodup.filter _) sub
  change L.length≤1 at le
  change 2≤L.length at big
  omega

/-- In the original tree, the extra edge used by two different
nonleaf neighbors could coincide only by forming a triangle with
the common pivot. -/
theorem nonleaf_spokes_charge (T : Tree) (r : Fin T.order) :
    (nonleafSpokes T.graph r).length ≤
      (T.graph.edges.filter fun e => !Graph.incident r e).length := by
  classical
  let L := nonleafSpokes T.graph r
  have avail (x : {e // e∈L}) := alternate_edge T.graph r x.property
  let charge (e : {e // e∈L}) := Classical.choose (avail e)
  have h (e : {e // e∈L}) : charge e∈T.graph.edges ∧
      endpoint (charge e) (other r e.val) ∧ ¬endpoint (charge e) r :=
    Classical.choose_spec (avail e)
  have one (e : {e // e∈L}) : T.graph.depth r (other r e.val)=1 := by
    have edge := spoke_other_neighbor T.graph r (List.mem_filter.mp e.property).1
    exact Graph.depth_eq T.acyclic (Graph.Path.single edge)
  have inj {e f : {e // e∈L}} (eq : charge e=charge f) : e=f := by
    have attr := h e
    have btr := h f
    have orig_e := (List.mem_filter.mp e.property).1
    have orig_f := (List.mem_filter.mp f.property).1
    apply Subtype.ext
    apply same_other_of_spokes T.graph r orig_e orig_f
    apply Classical.byContradiction
    intro ne
    have wall := edge_from_both T.graph attr.1 attr.2.1 (eq.symm ▸ btr.2.1) ne
    have step := adjacent_depth_direction T r wall
    have oe := one e
    have of' := one f
    omega
  have nd : L.Nodup := (T.graph.nodup.filter _).filter _
  have amap : (L.attach.map Subtype.val).Nodup := by rwa [List.attach_map_subtype_val]
  have att := List.Pairwise.of_map Subtype.val
    (fun _ _ ne eq => ne (congrArg Subtype.val eq)) amap
  have collected : (L.attach.map charge).Nodup :=
    List.pairwise_map.mpr (att.imp (fun ne eq => ne (inj eq)))
  have sub : L.attach.map charge ⊆ T.graph.edges.filter (fun e => !Graph.incident r e) := by
    intro e he
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
    have xh := h x
    exact List.mem_filter.mpr ⟨xh.1,by simpa [Graph.incident,endpoint] using xh.2.2⟩
  simpa only [List.length_map,List.length_attach,L] using collected.length_le_of_subset sub

/-- A pivot has at least 2*degree-size actual degree-one leaves. -/
theorem giant_leaf_supply (T : Tree) (r : Fin T.order) :
    2*T.graph.degree r ≤ T.size+(withheldLeaves T.graph r).length := by
  have split : (leafSpokes T.graph r).length+(nonleafSpokes T.graph r).length =
      T.graph.degree r := Graph.length_filter_split _ _
  have cap := nonleaf_spokes_charge T r
  have all : T.graph.degree r+(T.graph.edges.filter fun e => !Graph.incident r e).length =
      T.size := Graph.length_filter_split _ _
  unfold withheldLeaves
  rw [List.length_map]
  omega

/-- The actual remaining off-pivot vertices are fewer than two spare
budgets. This is the placement slack in Aggregate-core §4. -/
theorem giant_forest_order (T : Tree) (n spare : Nat) (fit : T.size≤n)
    (ss : spare≤n) {r : Fin T.order} (giant : GiantPivot T n spare r) :
    T.order-1-(withheldLeaves T.graph r).length < 2*spare := by
  have h := giant_leaf_supply T r
  have degree : T.graph.degree r≤T.size := List.filter_sublist.length_le
  have ord : T.order-1=T.size := by
    have eq := T.order_eq_size_add_one
    omega
  rw [ord]
  unfold GiantPivot at giant
  omega

end BHPT.SmallCore
