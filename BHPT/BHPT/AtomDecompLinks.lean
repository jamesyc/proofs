module
public import BHPT.AtomDecompSkeleton
public import BHPT.AtomDecompPieces

@[expose] public section

namespace BHPT.AtomPrep.ForestRoutes
open Decomp
variable {n : Nat} (R : ForestRoutes (Fin n))
variable {A : List (Fin n)} {x y z u p : Fin n}

theorem previous (h : R.Above x y) : ∃ z,R.Under x z ∧ R.Child z y := by
  classical
  let L := (R.route y).filter (fun w => decide (R.Under x w ∧ w≠y))
  have a : x∈L := List.mem_filter.mpr ⟨h.1,decide_eq_true ⟨R.refl _,h.2⟩⟩
  obtain ⟨z,hz,deep⟩ := max_on_nonempty L (fun z => (R.route z).length)
    (fun e => by rw [e] at a; cases a)
  obtain ⟨zy,t⟩ := List.mem_filter.mp hz
  obtain ⟨xz,ne⟩ := of_decide_eq_true t
  obtain ⟨v,c,d⟩ := R.first_child zy ne.symm
  by_cases e : v=y
  · exact ⟨z,xz,e ▸ c⟩
  · have le := deep v (List.mem_filter.mpr
      ⟨d,decide_eq_true ⟨R.trans xz (R.child_above c).1,e⟩⟩)
    exact False.elim (Nat.not_le.mpr (R.lt_depth (R.child_above c)) le)

theorem below_piece (s : R.Next A p y) (e : ¬R.Child p y) :
    ∃ u, R.Crown A u ∧ R.Boundary A u p ∧ R.Boundary A u y := by
  obtain ⟨z,pz,c⟩ := R.previous s.2.2.1
  have px : R.Above p z := ⟨pz, fun h => e (h.symm ▸ c)⟩
  obtain ⟨u,d,b⟩ := R.first_child px.1 px.2.symm
  have a : R.Band A u z := by
    refine ⟨b,?_⟩
    intro w uw wz wa
    exact s.2.2.2 w wa (R.above_trans (R.child_above d) uw) (R.trans_above wz (R.child_above c))
  have n := a.2 _ (R.refl _) b
  exact ⟨u,⟨n,p,s.1,d⟩,⟨s.1,u,R.band_self n,.inr d⟩,s.2.1,z,a,.inl c⟩

/-- A corridor between two boundaries is an actual suppressed link. -/
def Span (A : List (Fin n)) (x y : Fin n) :=
  x≠y ∧ ∃ u, R.Crown A u ∧ R.Boundary A u x ∧ R.Boundary A u y

theorem span_iff (cl : R.HullClosed A) :
    R.Span A x y ↔ (R.Next A x y ∧ ¬R.Child x y) ∨ (R.Next A y x ∧ ¬R.Child y x) := by
  constructor
  · rintro ⟨ne,u,⟨_,p,a,c⟩,b,d⟩
    rcases R.boundaries a c b with xp|⟨nx,ux,fx⟩ <;>
      rcases R.boundaries a c d with yp|⟨ny,uy,fy⟩
    · exact False.elim (ne (xp.trans yp.symm))
    · subst x; exact .inl ⟨ny,fy⟩
    · subst y; exact .inr ⟨nx,fx⟩
    · exact False.elim (ne (R.next_right cl nx ny (R.child_above c) ux uy))
  · rintro (⟨n,e⟩|⟨n,e⟩)
    · exact ⟨n.2.2.1.2,R.below_piece n e⟩
    · obtain ⟨u,c,b,d⟩ := R.below_piece n e
      exact ⟨n.2.2.1.2.symm,u,c,d,b⟩

theorem no_adj_span (cl : R.HullClosed A) (a : R.Link x y) (b : R.Span A x y) : False := by
  rcases (R.span_iff cl).mp b with ⟨p,e⟩|⟨p,e⟩ <;> rcases a with a|a
  · exact e a
  · exact p.2.2.1.2 (R.antisymm p.2.2.1.1 (R.child_above a).1)
  · exact p.2.2.1.2 (R.antisymm p.2.2.1.1 (R.child_above a).1)
  · exact e a

variable (H : List (Fin n)) (r : Fin n) (M : List (Fin n))

theorem old_direct (k : R.Next (R.anchor H r M) x y) (yo : y∈R.installed H r) :
    R.Child x y := by
  obtain ⟨z,xz,c⟩ := R.previous k.2.2.1
  by_cases eq : x=z
  · exact eq.symm ▸ c
  · exact False.elim (k.2.2.2 z (R.above_old_in H r M c yo) ⟨xz,eq⟩ (R.child_above c))

theorem old_no_span (a : x∈R.installed H r) (b : y∈R.installed H r) :
    ¬R.Span (R.anchor H r M) x y := by
  intro s
  rcases (R.span_iff (R.anchor_closed H r M)).mp s with ⟨k,e⟩|⟨k,e⟩
  · exact e (R.old_direct H r M k b)
  · exact e (R.old_direct H r M k a)

def byDepth (x y : Fin n) := decide ((R.route x).length ≤ (R.route y).length)

noncomputable def order := (R.extra H r M).mergeSort R.byDepth

@[simp] theorem order_mem : x ∈ R.order H r M ↔ x∈R.extra H r M :=
  List.mem_mergeSort

theorem order_nodup : (R.order H r M).Nodup :=
  (List.mergeSort_perm _ _).symm.nodup (nd _)

theorem anchor_nd (d : H.Nodup) :
    (R.installed H r ++ R.order H r M).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨R.installed_distinct H r d,R.order_nodup _ _ _,?_⟩
  intro x hx y hy e
  exact (mem_vertices.mp ((R.order_mem _ _ _).mp hy)).2 (e ▸ hx)

theorem order_anchor : x∈R.installed H r ++ R.order H r M ↔ x∈R.anchor H r M := by
  simp only [anchor,List.mem_append,order_mem]

theorem order_out (h : x∈R.order H r M) : x∉R.installed H r :=
  (mem_vertices.mp ((R.order_mem _ _ _).mp h)).2

theorem order_in (h : x∈R.order H r M) : x∈R.anchor H r M :=
  List.mem_append_right _ ((R.order_mem _ _ _).mp h)

def Before (x y : Fin n) : Prop :=
  x∈R.installed H r ∨ (x∈R.order H r M ∧ (R.order H r M).idxOf x < (R.order H r M).idxOf y)

theorem before_depth (a : x∈R.order H r M) (b : y∈R.order H r M)
    (e : (R.order H r M).idxOf x < (R.order H r M).idxOf y) :
    (R.route x).length ≤ (R.route y).length := by
  have pw := List.pairwise_mergeSort (le := R.byDepth)
    (fun _ _ _ u v => decide_eq_true (Nat.le_trans (of_decide_eq_true u) (of_decide_eq_true v)))
    (fun x y => by simp [byDepth]; omega) (R.extra H r M)
  have step := List.pairwise_iff_getElem.mp pw _ _ (List.idxOf_lt_length_iff.mpr a)
    (List.idxOf_lt_length_iff.mpr b) e
  rw [List.getElem_idxOf,List.getElem_idxOf] at step
  exact of_decide_eq_true step

noncomputable def directs (x : Fin n) :=
  vertices (fun y => x∈R.order H r M ∧ R.Before H r M y x ∧ R.Link y x)

noncomputable def bridges (x : Fin n) :=
  vertices (fun y => x∈R.order H r M ∧ R.Before H r M y x ∧ R.Span (R.anchor H r M) y x)

noncomputable def prior (x : Fin n) := R.directs H r M x ++ R.bridges H r M x

theorem prior_nd (x) : (R.prior H r M x).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nd _,nd _,?_⟩
  intro p hp q hq e
  subst q
  exact R.no_adj_span (R.anchor_closed H r M) (mem_vertices.mp hp).2.2 (mem_vertices.mp hq).2.2

theorem prior_cases (h : y∈R.prior H r M x) :
    x∈R.order H r M ∧
    (R.Next (R.anchor H r M) y x ∨ (y∈R.installed H r ∧ R.Child x y)) := by
  have both : x∈R.order H r M ∧ R.Before H r M y x ∧
      (R.Link y x ∨ R.Span (R.anchor H r M) y x) := by
    rcases List.mem_append.mp h with a|b
    · obtain ⟨m,n,e⟩ := mem_vertices.mp a
      exact ⟨m,n,.inl e⟩
    · obtain ⟨m,n,e⟩ := mem_vertices.mp b
      exact ⟨m,n,.inr e⟩
  obtain ⟨xo,be,e⟩ := both
  have ya : y∈R.anchor H r M :=
    be.elim (fun a => R.installed_anchor H r M a) (fun b => R.order_in H r M b.1)
  have xa := R.order_in H r M xo
  have links : R.Next (R.anchor H r M) y x ∨ R.Next (R.anchor H r M) x y := by
    rcases e with (c|c)|s
    · exact .inl (R.next_child ya xa c)
    · exact .inr (R.next_child xa ya c)
    · exact ((R.span_iff (R.anchor_closed H r M)).mp s).imp And.left And.left
  refine ⟨xo,links.imp_right ?_⟩
  intro k
  rcases be with a|⟨m,l⟩
  · exact ⟨a,R.old_direct H r M k a⟩
  · exact False.elim (Nat.not_le.mpr (R.lt_depth k.2.2.1) (R.before_depth H r M m xo l))

theorem new_not_hub (a : x∈R.order H r M) : x∉H :=
  fun h => R.order_out H r M a (R.skel_installed H r (R.skel_of_hub H r h))

theorem old_children_eq (xo : x∈R.order H r M) (hy : y∈R.installed H r)
    (hz : z∈R.installed H r) (cy : R.Child x y) (cz : R.Child x z) : y=z := by
  have no := R.new_not_hub H r M xo
  have a := R.skel_below H r (R.old_child H r hy cy no)
  have b := R.skel_below H r (R.old_child H r hz cz no)
  by_cases eq : y=z
  · exact eq
  · exact False.elim (R.order_out H r M xo (R.skel_installed H r
      (mem_vertices.mpr (.inl ((R.mem_close _).mpr (.inr ⟨y,z,cy,cz,eq,a,b⟩))))))

theorem prior_bound (x) : (R.prior H r M x).length≤2 := by
  apply length_two (R.prior_nd H r M x) (fun y => R.Next (R.anchor H r M) y x)
  · intro _ _ _ _ a b; exact R.next_left a b
  · intro y hy z hz a b
    have w := R.prior_cases H r M hy
    obtain ⟨m,c⟩ := w.2.resolve_left a
    obtain ⟨s,d⟩ := (R.prior_cases H r M hz).2.resolve_left b
    exact R.old_children_eq H r M w.1 m s c d

theorem meeting_child (two : 2≤(R.prior H r M x).length) :
    x∈R.order H r M ∧ ∃ y∈R.installed H r,R.Child x y := by
  apply Classical.byContradiction
  intro bad
  have h := length_one (R.prior_nd H r M x) (by
    intro y hy z hz
    obtain ⟨yo,a⟩ := R.prior_cases H r M hy
    obtain ⟨zo,b⟩ := R.prior_cases H r M hz
    exact R.next_left (a.resolve_right (fun g => bad ⟨yo,y,g⟩))
      (b.resolve_right (fun g => bad ⟨zo,z,g⟩)))
  omega

theorem old_predecessor_not_hub (a : y∈R.prior H r M x) : y∉H := by
  intro yh
  obtain ⟨xo,k|⟨_,c⟩⟩ := R.prior_cases H r M a
  · obtain ⟨z,d,m⟩ := R.first_child k.2.2.1.1 k.2.2.1.2.symm
    have old := R.hub_link H r yh (.inl d)
    by_cases e : z=x
    · exact R.order_out H r M xo (e ▸ old)
    · exact k.2.2.2 z (R.installed_anchor H r M old) (R.child_above d) ⟨m,e⟩
  · exact R.order_out H r M xo (R.hub_link H r yh (.inr c))

theorem meeting_sides (two : 2≤(R.prior H r M x).length) (h : y∈R.prior H r M x)
    (yo : y∈R.installed H r) : y∈R.skel H r ∧ y∉H := by
  obtain ⟨xo,z,zo,c⟩ := R.meeting_child H r M two
  have no := R.new_not_hub H r M xo
  refine ⟨?_,R.old_predecessor_not_hub H r M h⟩
  rcases (R.prior_cases H r M h).2 with k|⟨_,d⟩
  · obtain ⟨u,hu,zu⟩ := R.skel_below H r (R.old_child H r zo c no)
    exact R.old_below H r yo ⟨u,hu,R.trans k.2.2.1.1 (R.parent_of_child c zu)⟩
  · exact R.old_child H r yo d no

theorem meeting_budget :
    ((R.order H r M).filter fun x => decide (2≤(R.prior H r M x).length)).length ≤
      (R.skel H r).length := by
  apply inject_bound ((R.order_nodup H r M).filter _) _ R.Child
  · intro x hx
    obtain ⟨xo,z,zo,c⟩ := R.meeting_child H r M (of_decide_eq_true (List.mem_filter.mp hx).2)
    exact ⟨z,R.old_child H r zo c (R.new_not_hub H r M xo),c⟩
  · intro _ _ _ _ _ _ c d
    exact R.parent_unique c d

end BHPT.AtomPrep.ForestRoutes
