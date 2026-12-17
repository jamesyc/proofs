module
public import BHPT.AtomDecompFamily

@[expose] public section

/-! Cropping inside real ordinary components. A path is not a fake
leaf: its exposed endpoints stay in the bulk and its internal vertices
are removed, not assigned dummy terminal parents. The incoming schedule
of the uncut topology is immutable; an unused bridge may be overcharged. -/
namespace BHPT.AtomPrep
open Decomp
variable {T : Tree} {K : Nat}

structure Erasure (D : AnchorTopology T K) where
  root : Fin T.order
  source : D.Sound
  rooted : root∈D.anchors
  uncut : D.terminal=[]
  out : Fin T.order → Prop
  safe : ∀ x,out x → x∉D.anchors

namespace Erasure
variable {D : AnchorTopology T K} (B : Erasure D)

noncomputable abbrev R := routes T B.root
noncomputable def blocked := D.anchors ++ vertices B.out

theorem root_mem : B.root∈B.blocked := List.mem_append_left _ B.rooted

theorem ordinary {x} : x∉B.blocked ↔ x∉D.anchors ∧ ¬B.out x := by
  simp [blocked,mem_vertices]

theorem original {x} (hx : x∉B.blocked) : ∃ A∈D.atoms,x∈A.free :=
  (B.source.freeCover _).mpr ⟨(B.ordinary.mp hx).1,by rw [B.uncut];simp⟩

theorem ancestor {u} (c : B.R.Crown B.blocked u) :
    ∃ A∈D.atoms, B.R.piece B.blocked u ⊆ A.free ∧
      ∀ p∈D.anchors, (B.R.Boundary B.blocked u p) → p∈A.fixed := by
  obtain ⟨A,h,m⟩ := B.original c.1
  have inside : B.R.piece B.blocked u ⊆ A.free := by
    intro x hx
    refine B.R.band_induction (A:=B.blocked) (fun z => z∈A.free) m ?_ (mem_vertices.mp hx)
    intro a b _ hb e h₁
    exact (B.source.freeEdges _ h _ h₁ _ ((link_iff B.root).mp (.inl e))
      (by rw [B.uncut];simp)).resolve_right fun w =>
        (B.ordinary.mp (B.R.band_out hb)).1 (B.source.boundaryRole _ h _ w)
  refine ⟨A,h,inside,?_⟩
  rintro p hp ⟨_,x,hx,e⟩
  exact (B.source.freeEdges _ h _ (inside (mem_vertices.mpr hx)) _ ((link_iff B.root).mp e)
    (by rw [B.uncut];simp)).resolve_left fun w => ((B.source.freeCover p).mp ⟨A,h,w⟩).1 hp

noncomputable def rim (u : Fin T.order) :=
  vertices (fun p => p∈D.anchors ∧ B.R.Boundary B.blocked u p)

theorem inherits {u} (c : B.R.Crown B.blocked u) :
    ∃ A∈D.atoms,B.R.piece B.blocked u ⊆ A.free ∧ B.rim u ⊆ A.fixed := by
  obtain ⟨A,h,m,f⟩ := B.ancestor c
  exact ⟨A,h,m,fun _ hp => f _ (mem_vertices.mp hp).1 (mem_vertices.mp hp).2⟩

noncomputable def job {u : Fin T.order} (c : B.R.Crown B.blocked u) : OriginalAtom T K where
  free := B.R.piece B.blocked u
  fixed := B.rim u
  freeDistinct := nd _
  fixedDistinct := nd _
  fresh := by
    intro x hx w
    exact (B.ordinary.mp (B.R.band_out (mem_vertices.mp hx))).1 (mem_vertices.mp w).1
  positive := List.length_pos_of_mem (mem_vertices.mpr (B.R.band_self c.1))
  small := by
    obtain ⟨A,_,m,_⟩ := B.inherits c
    exact Nat.le_trans ((show (B.R.piece B.blocked u).Nodup from nd _).length_le_of_subset m) A.small
  boundary := by
    obtain ⟨A,_,_,f⟩ := B.inherits c
    exact Nat.le_trans ((show (B.rim u).Nodup from nd _).length_le_of_subset f) A.boundary
  connected _ hx _ hy := piece_connected B.root (mem_vertices.mp hx) (mem_vertices.mp hy)
  contact := by
    intro p hp
    obtain ⟨_,_,x,hx,e⟩ := mem_vertices.mp hp
    exact ⟨x,mem_vertices.mpr hx,T.graph.adj_symm ((link_iff B.root).mp e)⟩
  single _ hp _ hx _ hy e f := B.R.boundary_single (mem_vertices.mp hx)
    (mem_vertices.mp hy) (mem_vertices.mp hp).2.1 ((link_iff B.root).mpr e) ((link_iff B.root).mpr f)

noncomputable def jobs : List (OriginalAtom T K) :=
  (B.R.crowns B.blocked).attach.map (fun u => B.job (mem_vertices.mp u.property))

theorem job_mem {u} (c : B.R.Crown B.blocked u) : B.job c ∈ B.jobs :=
  List.mem_map.mpr ⟨⟨u,mem_vertices.mpr c⟩,List.mem_attach _ _,rfl⟩

theorem mem_jobs {Q : OriginalAtom T K} (h : Q∈B.jobs) :
    ∃ u,∃ c : B.R.Crown B.blocked u, B.job c=Q := by
  obtain ⟨⟨u,m⟩,_,e⟩ := List.mem_map.mp h
  exact ⟨u,mem_vertices.mp m,e⟩

theorem unique {u v x} (c : B.R.Crown B.blocked u) (d : B.R.Crown B.blocked v)
    (a : x∈(B.job c).free) (b : x∈(B.job d).free) : u=v :=
  B.R.band_unique c d (mem_vertices.mp a) (mem_vertices.mp b)

theorem jobs_distinct : B.jobs.Nodup := by
  unfold jobs
  apply List.pairwise_map.mpr
  refine (attach_nd (show (B.R.crowns B.blocked).Nodup from nd _)).imp ?_
  intro u v ne eq
  have c : B.R.Crown B.blocked u.val := mem_vertices.mp u.property
  have d : B.R.Crown B.blocked v.val := mem_vertices.mp v.property
  have m : u.val∈(B.job c).free := mem_vertices.mpr (B.R.band_self c.1)
  have eq' : B.job c=B.job d := eq
  exact ne (Subtype.ext (B.unique c d m (eq' ▸ m)))

theorem jobs_unique (Q : OriginalAtom T K) (a : Q∈B.jobs)
    (P : OriginalAtom T K) (b : P∈B.jobs) (x) (hx : x∈Q.free) (hy : x∈P.free) : Q=P := by
  obtain ⟨u,c,rfl⟩ := B.mem_jobs a
  obtain ⟨v,d,rfl⟩ := B.mem_jobs b
  have e := B.unique c d hx hy
  subst v
  rfl

theorem jobs_cover (x) : (∃ Q∈B.jobs,x∈Q.free) ↔ x∉B.blocked := by
  constructor
  · rintro ⟨Q,a,h⟩
    obtain ⟨u,c,rfl⟩ := B.mem_jobs a
    exact B.R.band_out (mem_vertices.mp h)
  · intro e
    obtain ⟨u,c,m⟩ := B.R.band_exists B.root_mem (all_below B.root x) e
    exact ⟨B.job c,B.job_mem c,mem_vertices.mpr m⟩

theorem refinement {Q : OriginalAtom T K} (m : Q∈B.jobs) :
    ∃ A∈D.atoms,Q.free ⊆ A.free ∧ Q.fixed ⊆ A.fixed := by
  obtain ⟨u,c,rfl⟩ := B.mem_jobs m
  exact B.inherits c

theorem live {Q : OriginalAtom T K} (m : Q∈B.jobs) {x} (h : x∈Q.free) :
    x∉D.anchors ∧ ¬B.out x := B.ordinary.mp ((B.jobs_cover _).mp ⟨_,m,h⟩)

theorem fixed {Q : OriginalAtom T K} (m : Q∈B.jobs) {p} (a : p∈Q.fixed) :
    p∈D.anchors := by
  obtain ⟨A,h,_,s⟩ := B.refinement m
  exact B.source.boundaryRole _ h _ (s a)

theorem step {Q : OriginalAtom T K} (m : Q∈B.jobs) {x} (h : x∈Q.free)
    {y} (e : T.graph.Adj x y) (alive : ¬B.out y) : y∈Q.free ∨ y∈Q.fixed := by
  obtain ⟨u,c,rfl⟩ := B.mem_jobs m
  by_cases k : y∈D.anchors
  · exact .inr (mem_vertices.mpr ⟨k,List.mem_append_left _ k,x,mem_vertices.mp h,
      (link_iff B.root).mpr e⟩)
  · exact .inl (mem_vertices.mpr (B.R.band_same c (mem_vertices.mp h)
      ((link_iff B.root).mpr e) (B.ordinary.mpr ⟨k,alive⟩)))

theorem free_step {Q : OriginalAtom T K} (m : Q∈B.jobs) {x} (h : x∈Q.free)
    {y} (e : T.graph.Adj x y) (alive : y∉D.anchors ∧ ¬B.out y) : y∈Q.free :=
  (B.step m h e alive.2).resolve_right (fun b => alive.1 (B.fixed m b))

/-- Although one original component may split into many jobs, no
boundary incidence can be cloned by deleting ordinary vertices. -/
theorem refine_unique {A Q P : OriginalAtom T K} (m : Q∈B.jobs) (n : P∈B.jobs)
    (q : Q.free ⊆ A.free) (p : P.free ⊆ A.free)
    {x} (ax : x∈A.fixed) (qx : x∈Q.fixed) (px : x∈P.fixed) : Q=P := by
  obtain ⟨a,ma,ea⟩ := Q.contact _ qx
  obtain ⟨b,mb,eb⟩ := P.contact _ px
  have e := A.single _ ax _ (q ma) _ (p mb) ea eb
  exact B.jobs_unique _ m _ n _ ma (e.symm ▸ mb)

noncomputable def result : AnchorTopology T K :=
  {D with atoms:=B.jobs, terminal:=vertices B.out}

theorem free_cover (x) : (∃ A∈B.result.atoms,x∈A.free) ↔
    x∉B.result.anchors ∧ x∉B.result.terminal := by
  change (∃ A∈B.jobs,x∈A.free) ↔ x∉D.anchors ∧ x∉vertices B.out
  rw [B.jobs_cover, B.ordinary,mem_vertices]

end Erasure
end BHPT.AtomPrep
