module
public import BHPT.AtomDecompPieces
public import BHPT.GraphPruneLeaves

@[expose] public section

namespace BHPT.AtomPrep.Decomp

variable {n : Nat} {G : Graph n} {x y z : Fin n}

theorem push_right (a : Nonempty (G.Path x y)) (b : G.Adj y z) : Nonempty (G.Path x z) := by
  obtain ⟨p⟩ := a
  by_cases h : z∈x::p.tail
  · exact p.take_to h
  · exact ⟨p.extend b h⟩

theorem push_left (a : Nonempty (G.Path x y)) (b : G.Adj z x) : Nonempty (G.Path z y) := by
  obtain ⟨p⟩ := a
  by_cases h : z∈x::p.tail
  · obtain ⟨A,B,e⟩ := List.append_of_mem h
    exact ⟨p.suffix A B e⟩
  · exact ⟨p.prepend b h⟩

variable {T : Tree} (r : Fin T.order)

noncomputable abbrev routes (T : Tree) (r : Fin T.order) := graphRoutes T.graph r T.acyclic

theorem link_iff {x y : Fin T.order} : (routes T r).Link x y ↔ T.graph.Adj x y := by
  constructor
  · rintro (a|b)
    · exact route_child_adj _ r T.acyclic (Classical.choice (T.connected r x))
        (Classical.choice (T.connected r y)) a
    · exact T.graph.adj_symm (route_child_adj _ r T.acyclic (Classical.choice (T.connected r y))
        (Classical.choice (T.connected r x)) b)
  · exact graph_link_of_adj _ r _ _ T.acyclic (T.connected _ _) (T.connected _ _)

theorem all_below (x : Fin T.order) : (routes T r).Under r x := by
  change r∈graphRoute T.graph r x
  rw [graph_route_eq _ _ _ T.acyclic (Classical.choice (T.connected _ _))]
  exact List.mem_cons_self ..

theorem piece_connected {A : List (Fin T.order)} {u x y : Fin T.order}
    (x₀ : (routes T r).Band A u x) (y₀ : (routes T r).Band A u y) :
    Nonempty ((T.graph.induce ((routes T r).piece A u)).Path x y) := by
  let R := routes T r
  let G := T.graph.induce (R.piece A u)
  have step (x y : Fin T.order) (hx : R.Band A u x) (hy : R.Band A u y) (c : R.Child x y) :
      G.Adj x y :=
    (T.graph.adj_induce _).mpr ⟨(link_iff r).mp (.inl c),mem_vertices.mpr hx,mem_vertices.mpr hy⟩
  have xu := R.band_induction (fun a => Nonempty (G.Path a u)) ⟨Graph.Path.nil _⟩
    (fun a b m n c h => push_left h (G.adj_symm (step a b m n c))) x₀
  exact R.band_induction (fun b => Nonempty (G.Path x b)) xu
    (fun a b m n c h => push_right h (step a b m n c)) y₀

theorem attach_nd {α : Type} {L : List α} (d : L.Nodup) : L.attach.Nodup := by
  have m : (L.attach.map Subtype.val).Nodup := by simpa using d
  exact (List.pairwise_map.mp m).imp (fun e eq => e (congrArg Subtype.val eq))

/-- All data here have already been obtained before placing labels. -/
structure Blocks (T : Tree) (r : Fin T.order) (K : Nat) (A : List (Fin T.order)) where
  closed : (routes T r).HullClosed A
  root : r∈A
  pruning : (routes T r).Pruning (List.finRange T.order) K
  marked : pruning.marks ⊆ A

namespace Blocks
variable {r : Fin T.order} {K : Nat} {A : List (Fin T.order)}
variable (B : Blocks T r K A)

noncomputable def job {u : Fin T.order} (a : (routes T r).Crown A u) : OriginalAtom T K where
  free := (routes T r).piece A u
  fixed := (routes T r).face A u
  freeDistinct := nd _
  fixedDistinct := nd _
  fresh _ h g := (routes T r).band_out (mem_vertices.mp h) (mem_vertices.mp g).1
  positive := List.length_pos_of_mem (mem_vertices.mpr ((routes T r).band_self a.1))
  small := (routes T r).piece_size B.pruning List.mem_finRange B.marked a
  boundary := (routes T r).boundaries_small B.closed a
  connected _ hx _ hy := piece_connected r (mem_vertices.mp hx) (mem_vertices.mp hy)
  contact := by
    intro p hp
    obtain ⟨_,x,hx,e⟩ := mem_vertices.mp hp
    exact ⟨x,mem_vertices.mpr hx,T.graph.adj_symm ((link_iff r).mp e)⟩
  single p hp _ hx _ hy h g := (routes T r).boundary_single (mem_vertices.mp hx) (mem_vertices.mp hy)
      (mem_vertices.mp hp).1 ((link_iff r).mpr h) ((link_iff r).mpr g)

noncomputable def jobs : List (OriginalAtom T K) :=
  ((routes T r).crowns A).attach.map (fun u => B.job (mem_vertices.mp u.property))

theorem job_mem {u} (c : (routes T r).Crown A u) : B.job c ∈ B.jobs :=
  List.mem_map.mpr ⟨⟨u,mem_vertices.mpr c⟩,List.mem_attach _ _,rfl⟩

theorem mem_jobs {Q : OriginalAtom T K} (h : Q∈B.jobs) :
    ∃ u,∃ c : (routes T r).Crown A u, B.job c=Q := by
  obtain ⟨⟨u,m⟩,_,e⟩ := List.mem_map.mp h
  exact ⟨u,mem_vertices.mp m,e⟩

theorem unique {u v x} (c : (routes T r).Crown A u) (d : (routes T r).Crown A v)
    (a : x∈(B.job c).free) (b : x∈(B.job d).free) : u=v :=
  (routes T r).band_unique c d (mem_vertices.mp a) (mem_vertices.mp b)

theorem jobs_distinct : B.jobs.Nodup := by
  unfold jobs
  apply List.pairwise_map.mpr
  refine (attach_nd (show ((routes T r).crowns A).Nodup from nd _)).imp ?_
  intro u v ne eq
  have c : (routes T r).Crown A u.val := mem_vertices.mp u.property
  have d : (routes T r).Crown A v.val := mem_vertices.mp v.property
  have m : u.val∈(B.job c).free := mem_vertices.mpr ((routes T r).band_self c.1)
  have eq' : B.job c=B.job d := eq
  exact ne (Subtype.ext (B.unique c d m (eq' ▸ m)))

theorem jobs_unique (Q : OriginalAtom T K) (a : Q∈B.jobs)
    (P : OriginalAtom T K) (b : P∈B.jobs) (x) (hx : x∈Q.free) (hy : x∈P.free) : Q=P := by
  obtain ⟨u,c,rfl⟩ := B.mem_jobs a
  obtain ⟨v,d,rfl⟩ := B.mem_jobs b
  have e := B.unique c d hx hy
  subst v
  rfl

theorem jobs_cover (x) : (∃ Q∈B.jobs,x∈Q.free) ↔ x∉A := by
  constructor
  · rintro ⟨Q,a,h⟩
    obtain ⟨u,c,rfl⟩ := B.mem_jobs a
    exact (routes T r).band_out (mem_vertices.mp h)
  · intro e
    obtain ⟨u,c,m⟩ := (routes T r).band_exists B.root (all_below r x) e
    exact ⟨B.job c,B.job_mem c,mem_vertices.mpr m⟩

theorem jobs_face {Q : OriginalAtom T K} (a : Q∈B.jobs) : Q.fixed ⊆ A := by
  obtain ⟨u,c,rfl⟩ := B.mem_jobs a
  exact fun _ h => (mem_vertices.mp h).1

theorem jobs_edges {Q : OriginalAtom T K} (a : Q∈B.jobs) {x y}
    (m : x∈Q.free) (e : T.graph.Adj x y) : y∈Q.free ∨ y∈Q.fixed := by
  obtain ⟨u,c,rfl⟩ := B.mem_jobs a
  by_cases b : y∈A
  · exact .inr (mem_vertices.mpr ⟨b,x,mem_vertices.mp m,(link_iff r).mpr e⟩)
  · exact .inl (mem_vertices.mpr ((routes T r).band_same c (mem_vertices.mp m) ((link_iff r).mpr e) b))

end Blocks
end BHPT.AtomPrep.Decomp
