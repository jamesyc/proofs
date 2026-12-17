module
public import BHPT.AtomDecompCrop
public import BHPT.GraphPruneLeaves

@[expose] public section

namespace BHPT.AtomPrep.Decomp

variable {T : Tree} {K : Nat} {p x y z : Fin T.order}

theorem lonely (d : T.graph.degree x=1) (a : T.graph.Adj x y) (b : T.graph.Adj x z) :
    y=z := by
  apply Classical.byContradiction
  intro ne
  have h := degree_two_of_neighbors T.graph a b ne
  omega

namespace Plan
variable (D : Plan T K)

def Usable (p x : Fin T.order) : Prop :=
  p∉D.topology.skeleton ∧ x∉D.topology.skeleton ++ D.topology.newOrder ∧
  T.graph.Adj p x ∧ T.graph.degree x=1

noncomputable def supply := vertices (fun p => ∃ x, D.Usable p x)

theorem usable_free (h : D.Usable p x) : x∉D.topology.anchors := by
  rcases h with ⟨po,xo,e,d⟩
  intro a
  rcases List.mem_append.mp a with old|new
  · rcases List.mem_append.mp old with s|f
    · exact xo (List.mem_append_left _ s)
    obtain ⟨q,hq,qx⟩ := List.mem_flatMap.mp f
    have eq := lonely d (T.graph.adj_symm e)
      (T.graph.adj_symm ((D.sound.pinsExact _ _).mp qx).2.2)
    exact po (eq.symm ▸ D.sound.hubsInside hq)
  · exact xo (List.mem_append_right _ new)

theorem usable_live (h : D.Usable p x) : T.graph.degree p≠1 := by
  rcases h with ⟨po,xo,e,d⟩
  intro b
  have hroot : D.root ∈ D.topology.skeleton := D.R.skel_of_seed _ _ (List.mem_cons_self ..)
  obtain ⟨path⟩ := T.connected p D.root
  have w := path.isWalk
  have t := path.endpoint
  have n := path.distinct
  cases u : path.tail with
  | nil =>
    rw [u] at t
    exact po ((show D.root=p from (Option.some.inj t).symm) ▸ hroot)
  | cons q L =>
    rw [u] at w t n
    have eq := lonely b e w.1
    subst q
    cases L with
    | nil =>
      exact xo (List.mem_append_left _ ((show D.root=x from (Option.some.inj t).symm) ▸ hroot))
    | cons z L =>
      have eq := lonely d (T.graph.adj_symm e) w.2.1
      exact (List.nodup_cons.mp n).1 (eq.symm ▸ (by simp : z∈x::z::L))

theorem stock : T.leafParents ≤ D.supply.length +
    2*D.topology.skeleton.length + D.topology.newOrder.length := by
  let all := (List.finRange T.order).filter T.graph.leafParent
  let bad := all.filter (fun p => decide (p∉D.topology.skeleton ∧ p∉D.supply))
  have d : all.Nodup := (List.nodup_finRange _).filter _
  have cb : bad.length ≤ (D.topology.skeleton ++ D.topology.newOrder).length := by
    refine inject_bound (L := bad) (d.filter _) _ (fun p x =>
      T.graph.Adj p x ∧ T.graph.degree x=1) ?_ ?_
    · intro p hp
      obtain ⟨pa,m⟩ := List.mem_filter.mp hp
      obtain ⟨po,out⟩ := of_decide_eq_true m
      obtain ⟨x,e,q⟩ := (T.graph.leafParent_iff p).mp (List.mem_filter.mp pa).2
      refine ⟨x,?_,e,q⟩
      exact Classical.byContradiction fun hx => out (mem_vertices.mpr ⟨x,po,hx,e,q⟩)
    · intro p _ q _ x _ a b
      exact lonely a.2 (T.graph.adj_symm a.1) (T.graph.adj_symm b.1)
  have cc : T.leafParents ≤ (D.supply ++ D.topology.skeleton ++ bad).length := by
    apply d.length_le_of_subset
    intro p hp
    by_cases h : p∈D.supply
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    by_cases k : p∈D.topology.skeleton
    · exact List.mem_append_left _ (List.mem_append_right _ k)
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨hp,decide_eq_true ⟨k,h⟩⟩)
  simp only [List.length_append] at cb cc
  omega

noncomputable def tip (p : Fin T.order) := if h : p∈D.supply then
  Classical.choose (show ∃ x,D.Usable p x from mem_vertices.mp h) else p

theorem tip_good {p} (m : p∈D.supply) : D.Usable p (D.tip p) := by
  rw [tip,dite_eq_left m]
  exact Classical.choose_spec (show ∃ x,D.Usable p x from mem_vertices.mp m)

noncomputable def tipParent (x : Fin T.order) : Fin T.order := by
  classical exact if h : ∃p,D.Usable p x then Classical.choose h else x

theorem tipParent_eq {p x} (h : D.Usable p x) : D.tipParent x=p := by
  have ex : ∃p,D.Usable p x := ⟨p,h⟩
  simp only [tipParent,dite_eq_left ex]
  exact lonely h.2.2.2 (T.graph.adj_symm (Classical.choose_spec ex).2.2.1)
    (T.graph.adj_symm h.2.2.1)

noncomputable def harvest {P : List (Fin T.order)} (ndp : P.Nodup) (sub : P⊆D.supply) :
    LeafCut D.topology where
  source := D.sound
  uncut := rfl
  leaves := P.map D.tip
  parent := D.tipParent
  distinct := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ ndp
    intro p q a b ne eq
    exact ne ((D.tipParent_eq (D.tip_good (sub a))).symm.trans
      ((congrArg D.tipParent eq).trans (D.tipParent_eq (D.tip_good (sub b)))))
  ordinary := by
    intro x hx
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hx
    exact D.usable_free (D.tip_good (sub m))
  active := by
    intro x hx hy
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,n,eq⟩ := List.mem_map.mp hy
    have b := D.tip_good (sub m)
    rw [D.tipParent_eq b] at eq
    exact D.usable_live b (eq ▸ (D.tip_good (sub n)).2.2.2)
  edge := by
    intro x hx
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hx
    have b := D.tip_good (sub m)
    rw [D.tipParent_eq b]
    exact T.graph.adj_symm b.2.2.1
  only := by
    intro x hx y e
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hx
    have b := D.tip_good (sub m)
    rw [D.tipParent_eq b]
    exact lonely b.2.2.2 e (T.graph.adj_symm b.2.2.1)
  unique := by
    intro x hx y hy e
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp hx
    obtain ⟨q,n,rfl⟩ := List.mem_map.mp hy
    rw [D.tipParent_eq (D.tip_good (sub m)),D.tipParent_eq (D.tip_good (sub n))] at e
    exact congrArg _ e

theorem exact_harvest (c : Nat) (h : c ≤ D.supply.length) :
    ∃ C : LeafCut D.topology,C.leaves.length=c := by
  refine ⟨D.harvest ((show D.supply.Nodup from nd _).take (i:=c)) (List.take_subset _ _),?_⟩
  simp [harvest,List.length_take,Nat.min_eq_left h]

end Plan
end BHPT.AtomPrep.Decomp
