module
public import BHPT.AtomDecompFclose

@[expose] public section

/-! The connecting hull may be seeded with extra named vertices without
turning them into hubs. The additional sites need not be distinct: for
example both parity tips in one star have the same parent. -/

namespace BHPT.AtomPrep.ForestRoutes
open Decomp

variable {n : Nat} (R : ForestRoutes (Fin n))
variable (H E : List (Fin n)) (r : Fin n) {x y z : Fin n}

theorem seed_hub (h : x∈H) : x∈R.skel (E++H) r :=
  R.skel_of_hub (E++H) r (List.mem_append_right _ h)

noncomputable def seed_tips (h : Fin n) :=
  vertices (fun p => h∈H ∧ R.Child h p ∧ ¬R.Below (r::(E++H)) p)

noncomputable def seed_installed := R.skel (E++H) r ++ H.flatMap (R.seed_tips H E r)

theorem seed_mem_installed : x∈R.seed_installed H E r ↔ x∈R.skel (E++H) r ∨ ∃ h∈H,x∈R.seed_tips H E r h := by
  simp only [seed_installed,List.mem_append,List.mem_flatMap]

theorem seed_skel_installed (s : x∈R.skel (E++H) r) : x∈R.seed_installed H E r :=
  List.mem_append_left _ s

theorem seed_tip_installed (s : y∈R.seed_tips H E r x) : y∈R.seed_installed H E r :=
  (R.seed_mem_installed H E r).mpr (.inr ⟨x,(mem_vertices.mp s).1,s⟩)

theorem seed_installed_distinct (d : H.Nodup) : (R.seed_installed H E r).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nd _,charge d _ (fun _ _ => nd _) (fun _ _ _ _ _ hx hy =>
    R.parent_unique (mem_vertices.mp hx).2.1 (mem_vertices.mp hy).2.1),?_⟩
  intro a ha b hb e
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hb
  exact (mem_vertices.mp h).2.2 (R.skel_below (E++H) r (e ▸ ha))

theorem seed_tips_iff :
    y∈R.seed_tips H E r x ↔ x∈H ∧ y∉R.skel (E++H) r ∧ R.Link x y := by
  constructor
  · intro p
    obtain ⟨a,b,c⟩ := mem_vertices.mp p
    exact ⟨a,fun s => c (R.skel_below (E++H) r s),Or.inl b⟩
  · rintro ⟨h,s,c|c⟩
    · exact mem_vertices.mpr ⟨h,c,fun b => s (mem_vertices.mpr (.inr (.inr
        (mem_vertices.mpr ⟨⟨x,List.mem_append_right _ h,c⟩,b⟩))))⟩
    · exact False.elim (s (mem_vertices.mpr (.inr (.inl (mem_vertices.mpr ⟨x,List.mem_append_right _ h,c⟩)))))

theorem seed_hub_link (h : x∈H) (e : R.Link x y) : y∈R.seed_installed H E r := by
  by_cases s : y∈R.skel (E++H) r
  · exact R.seed_skel_installed H E r s
  · exact R.seed_tip_installed H E r ((R.seed_tips_iff _ _ _).mpr ⟨h,s,e⟩)

theorem seed_old_below (h : x∈R.seed_installed H E r) (b : R.Below (r::(E++H)) x) : x∈R.skel (E++H) r := by
  rcases (R.seed_mem_installed _ _ _).mp h with s|⟨p,_,t⟩
  · exact s
  · exact False.elim ((mem_vertices.mp t).2.2 b)

theorem seed_old_child (h : y∈R.seed_installed H E r) (c : R.Child x y) (u : x∉H) :
    y∈R.skel (E++H) r := by
  rcases (R.seed_mem_installed _ _ _).mp h with s|⟨p,hp,t⟩
  · exact s
  · exact False.elim (u ((R.parent_unique (mem_vertices.mp t).2.1 c) ▸ hp))

theorem seed_tip_pendant (t : y∈R.seed_tips H E r x) (a : z∈R.seed_installed H E r)
    (e : R.Link y z) : z=x := by
  obtain ⟨_,c,b⟩ := mem_vertices.mp t
  rcases e with e|e
  · have h : y∉H := fun h => b ⟨y,List.mem_cons_of_mem _ (List.mem_append_right _ h),R.refl _⟩
    obtain ⟨q,m,k⟩ := R.skel_below (E++H) r (R.seed_old_child H E r a e h)
    exact False.elim (b ⟨q,m,R.parent_of_child e k⟩)
  · exact R.parent_unique e c

noncomputable def seed_extra (M : List (Fin n)) :=
  vertices (fun x => x∈R.close (R.baseMarks (E++H) r M) ∧ x∉R.seed_installed H E r)

noncomputable def seed_anchor (M : List (Fin n)) := R.seed_installed H E r ++ R.seed_extra H E r M

variable (M : List (Fin n))

theorem seed_extra_bound :
    (R.seed_extra H E r M).length ≤ 16*((E++H).length+1)+2*M.length := by
  have sub : R.seed_extra H E r M ⊆ R.close (R.baseMarks (E++H) r M) :=
    fun _ hp => (mem_vertices.mp hp).1
  have c := Nat.le_trans ((show (R.seed_extra H E r M).Nodup from nd _).length_le_of_subset sub)
    (R.close_bound _)
  simp only [baseMarks,List.length_append] at c
  have a := R.skel_bound (E++H) r
  have b := R.parents_bound (R.skel (E++H) r)
  omega

theorem seed_installed_anchor : R.seed_installed H E r ⊆ R.seed_anchor H E r M :=
  fun _ h => List.mem_append_left _ h

theorem seed_core_anchor : R.close (R.baseMarks (E++H) r M) ⊆ R.seed_anchor H E r M := by
  intro x h
  by_cases a : x∈R.seed_installed H E r
  · exact R.seed_installed_anchor H E r M a
  · exact List.mem_append_right _ (mem_vertices.mpr ⟨h,a⟩ : x∈R.seed_extra H E r M)

theorem seed_base_anchor : R.baseMarks (E++H) r M ⊆ R.seed_anchor H E r M :=
  List.Subset.trans (R.inside_close _) (R.seed_core_anchor H E r M)

theorem seed_marked_anchor : M ⊆ R.seed_anchor H E r M :=
  fun _ h => R.seed_base_anchor H E r M (List.mem_append_right _ h)

theorem seed_root_anchor : r∈R.seed_anchor H E r M :=
  R.seed_installed_anchor H E r M (R.seed_skel_installed H E r (R.skel_of_seed (E++H) r (List.mem_cons_self ..)))

theorem seed_above_old_in (c : R.Child x y) (yo : y∈R.seed_installed H E r) : x∈R.seed_anchor H E r M := by
  rcases (R.seed_mem_installed H E r).mp yo with s|⟨p,hp,t⟩
  · exact R.seed_base_anchor H E r M (List.mem_append_left _
      (List.mem_append_right _ (mem_vertices.mpr ⟨y,s,c⟩ : x∈R.parents (R.skel (E++H) r))))
  · exact R.seed_installed_anchor H E r M (R.seed_skel_installed H E r (R.seed_hub H E r
      ((R.parent_unique (mem_vertices.mp t).2.1 c) ▸ hp)))

theorem seed_below_anchor (c : R.Child x y) (h : x∉H)
    (b : R.Below (R.seed_anchor H E r M) y) : R.Below (R.baseMarks (E++H) r M) y := by
  obtain ⟨z,hz,yz⟩ := b
  rcases List.mem_append.mp hz with hz|hz
  · rcases (R.seed_mem_installed _ _ _).mp hz with s|⟨p,hp,t⟩
    · exact ⟨z,List.mem_append_left _ (List.mem_append_left _ s),yz⟩
    by_cases e : y=z
    · subst z
      exact False.elim (h ((R.parent_unique (mem_vertices.mp t).2.1 c) ▸ hp))
    · have yp := R.child_step (mem_vertices.mp t).2.1 ⟨yz,e⟩
      exact ⟨p,List.mem_append_left _ (List.mem_append_left _ (R.seed_hub H E r hp)),yp⟩
  · exact R.below_of_close _ ⟨z,(mem_vertices.mp hz).1,yz⟩

theorem seed_anchor_closed : R.HullClosed (R.seed_anchor H E r M) := by
  rintro x ⟨u,v,c,d,e,a,b⟩
  by_cases h : x∈H
  · exact R.seed_installed_anchor H E r M (R.seed_skel_installed H E r (R.seed_hub H E r h))
  · exact R.seed_core_anchor H E r M ((R.mem_close _).mpr (.inr
      ⟨u,v,c,d,e,R.seed_below_anchor H E r M c h a,R.seed_below_anchor H E r M d h b⟩))

theorem seed_old_direct (k : R.Next (R.seed_anchor H E r M) x y) (yo : y∈R.seed_installed H E r) :
    R.Child x y := by
  obtain ⟨z,xz,c⟩ := R.previous k.2.2.1
  by_cases eq : x=z
  · exact eq.symm ▸ c
  · exact False.elim (k.2.2.2 z (R.seed_above_old_in H E r M c yo) ⟨xz,eq⟩ (R.child_above c))

theorem seed_old_no_span (a : x∈R.seed_installed H E r) (b : y∈R.seed_installed H E r) :
    ¬R.Span (R.seed_anchor H E r M) x y := by
  intro s
  rcases (R.span_iff (R.seed_anchor_closed H E r M)).mp s with ⟨k,e⟩|⟨k,e⟩
  · exact e (R.seed_old_direct H E r M k b)
  · exact e (R.seed_old_direct H E r M k a)


noncomputable def seed_order := (R.seed_extra H E r M).mergeSort R.byDepth

@[simp] theorem seed_order_mem : x ∈ R.seed_order H E r M ↔ x∈R.seed_extra H E r M :=
  List.mem_mergeSort

theorem seed_order_nodup : (R.seed_order H E r M).Nodup :=
  (List.mergeSort_perm _ _).symm.nodup (nd _)

theorem seed_anchor_nd (d : H.Nodup) :
    (R.seed_installed H E r ++ R.seed_order H E r M).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨R.seed_installed_distinct H E r d,R.seed_order_nodup _ _ _ _,?_⟩
  intro x hx y hy e
  exact (mem_vertices.mp ((R.seed_order_mem _ _ _ _).mp hy)).2 (e ▸ hx)

theorem seed_order_anchor : x∈R.seed_installed H E r ++ R.seed_order H E r M ↔ x∈R.seed_anchor H E r M := by
  simp only [seed_anchor,List.mem_append,seed_order_mem]

theorem seed_order_out (h : x∈R.seed_order H E r M) : x∉R.seed_installed H E r :=
  (mem_vertices.mp ((R.seed_order_mem _ _ _ _).mp h)).2

theorem seed_order_in (h : x∈R.seed_order H E r M) : x∈R.seed_anchor H E r M :=
  List.mem_append_right _ ((R.seed_order_mem _ _ _ _).mp h)

def SeedPrior (x y : Fin n) : Prop :=
  x∈R.seed_installed H E r ∨ (x∈R.seed_order H E r M ∧ (R.seed_order H E r M).idxOf x < (R.seed_order H E r M).idxOf y)

theorem seed_before_depth (a : x∈R.seed_order H E r M) (b : y∈R.seed_order H E r M)
    (e : (R.seed_order H E r M).idxOf x < (R.seed_order H E r M).idxOf y) :
    (R.route x).length ≤ (R.route y).length := by
  have pw := List.pairwise_mergeSort (le := R.byDepth)
    (fun _ _ _ u v => decide_eq_true (Nat.le_trans (of_decide_eq_true u) (of_decide_eq_true v)))
    (fun x y => by simp [byDepth]; omega) (R.seed_extra H E r M)
  have step := List.pairwise_iff_getElem.mp pw _ _ (List.idxOf_lt_length_iff.mpr a)
    (List.idxOf_lt_length_iff.mpr b) e
  rw [List.getElem_idxOf,List.getElem_idxOf] at step
  exact of_decide_eq_true step

noncomputable def seed_directs (x : Fin n) :=
  vertices (fun y => x∈R.seed_order H E r M ∧ R.SeedPrior H E r M y x ∧ R.Link y x)

noncomputable def seed_bridges (x : Fin n) :=
  vertices (fun y => x∈R.seed_order H E r M ∧ R.SeedPrior H E r M y x ∧ R.Span (R.seed_anchor H E r M) y x)

noncomputable def seed_prior (x : Fin n) := R.seed_directs H E r M x ++ R.seed_bridges H E r M x

theorem seed_prior_nd (x) : (R.seed_prior H E r M x).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nd _,nd _,?_⟩
  intro p hp q hq e
  subst q
  exact R.no_adj_span (R.seed_anchor_closed H E r M) (mem_vertices.mp hp).2.2 (mem_vertices.mp hq).2.2

theorem seed_prior_cases (h : y∈R.seed_prior H E r M x) :
    x∈R.seed_order H E r M ∧
    (R.Next (R.seed_anchor H E r M) y x ∨ (y∈R.seed_installed H E r ∧ R.Child x y)) := by
  have both : x∈R.seed_order H E r M ∧ R.SeedPrior H E r M y x ∧
      (R.Link y x ∨ R.Span (R.seed_anchor H E r M) y x) := by
    rcases List.mem_append.mp h with a|b
    · obtain ⟨m,n,e⟩ := mem_vertices.mp a
      exact ⟨m,n,.inl e⟩
    · obtain ⟨m,n,e⟩ := mem_vertices.mp b
      exact ⟨m,n,.inr e⟩
  obtain ⟨xo,be,e⟩ := both
  have ya : y∈R.seed_anchor H E r M :=
    be.elim (fun a => R.seed_installed_anchor H E r M a) (fun b => R.seed_order_in H E r M b.1)
  have xa := R.seed_order_in H E r M xo
  have links : R.Next (R.seed_anchor H E r M) y x ∨ R.Next (R.seed_anchor H E r M) x y := by
    rcases e with (c|c)|s
    · exact .inl (R.next_child ya xa c)
    · exact .inr (R.next_child xa ya c)
    · exact ((R.span_iff (R.seed_anchor_closed H E r M)).mp s).imp And.left And.left
  refine ⟨xo,links.imp_right ?_⟩
  intro k
  rcases be with a|⟨m,l⟩
  · exact ⟨a,R.seed_old_direct H E r M k a⟩
  · exact False.elim (Nat.not_le.mpr (R.lt_depth k.2.2.1) (R.seed_before_depth H E r M m xo l))

theorem seed_new_not_hub (a : x∈R.seed_order H E r M) : x∉H :=
  fun h => R.seed_order_out H E r M a (R.seed_skel_installed H E r (R.seed_hub H E r h))

theorem seed_old_children_eq (xo : x∈R.seed_order H E r M) (hy : y∈R.seed_installed H E r)
    (hz : z∈R.seed_installed H E r) (cy : R.Child x y) (cz : R.Child x z) : y=z := by
  have no := R.seed_new_not_hub H E r M xo
  have a := R.skel_below (E++H) r (R.seed_old_child H E r hy cy no)
  have b := R.skel_below (E++H) r (R.seed_old_child H E r hz cz no)
  by_cases eq : y=z
  · exact eq
  · exact False.elim (R.seed_order_out H E r M xo (R.seed_skel_installed H E r
      (mem_vertices.mpr (.inl ((R.mem_close _).mpr (.inr ⟨y,z,cy,cz,eq,a,b⟩))))))

theorem seed_prior_bound (x) : (R.seed_prior H E r M x).length≤2 := by
  apply length_two (R.seed_prior_nd H E r M x) (fun y => R.Next (R.seed_anchor H E r M) y x)
  · intro _ _ _ _ a b; exact R.next_left a b
  · intro y hy z hz a b
    have w := R.seed_prior_cases H E r M hy
    obtain ⟨m,c⟩ := w.2.resolve_left a
    obtain ⟨s,d⟩ := (R.seed_prior_cases H E r M hz).2.resolve_left b
    exact R.seed_old_children_eq H E r M w.1 m s c d

theorem seed_meeting_child (two : 2≤(R.seed_prior H E r M x).length) :
    x∈R.seed_order H E r M ∧ ∃ y∈R.seed_installed H E r,R.Child x y := by
  apply Classical.byContradiction
  intro bad
  have h := length_one (R.seed_prior_nd H E r M x) (by
    intro y hy z hz
    obtain ⟨yo,a⟩ := R.seed_prior_cases H E r M hy
    obtain ⟨zo,b⟩ := R.seed_prior_cases H E r M hz
    exact R.next_left (a.resolve_right (fun g => bad ⟨yo,y,g⟩))
      (b.resolve_right (fun g => bad ⟨zo,z,g⟩)))
  omega

theorem seed_old_predecessor_not_hub (a : y∈R.seed_prior H E r M x) : y∉H := by
  intro yh
  obtain ⟨xo,k|⟨_,c⟩⟩ := R.seed_prior_cases H E r M a
  · obtain ⟨z,d,m⟩ := R.first_child k.2.2.1.1 k.2.2.1.2.symm
    have old := R.seed_hub_link H E r yh (.inl d)
    by_cases e : z=x
    · exact R.seed_order_out H E r M xo (e ▸ old)
    · exact k.2.2.2 z (R.seed_installed_anchor H E r M old) (R.child_above d) ⟨m,e⟩
  · exact R.seed_order_out H E r M xo (R.seed_hub_link H E r yh (.inr c))

theorem seed_meeting_sides (two : 2≤(R.seed_prior H E r M x).length) (h : y∈R.seed_prior H E r M x)
    (yo : y∈R.seed_installed H E r) : y∈R.skel (E++H) r ∧ y∉H := by
  obtain ⟨xo,z,zo,c⟩ := R.seed_meeting_child H E r M two
  have no := R.seed_new_not_hub H E r M xo
  refine ⟨?_,R.seed_old_predecessor_not_hub H E r M h⟩
  rcases (R.seed_prior_cases H E r M h).2 with k|⟨_,d⟩
  · obtain ⟨u,hu,zu⟩ := R.skel_below (E++H) r (R.seed_old_child H E r zo c no)
    exact R.seed_old_below H E r yo ⟨u,hu,R.trans k.2.2.1.1 (R.parent_of_child c zu)⟩
  · exact R.seed_old_child H E r yo d no

theorem seed_meeting_budget :
    ((R.seed_order H E r M).filter fun x => decide (2≤(R.seed_prior H E r M x).length)).length ≤
      (R.skel (E++H) r).length := by
  apply inject_bound ((R.seed_order_nodup H E r M).filter _) _ R.Child
  · intro x hx
    obtain ⟨xo,z,zo,c⟩ := R.seed_meeting_child H E r M (of_decide_eq_true (List.mem_filter.mp hx).2)
    exact ⟨z,R.seed_old_child H E r zo c (R.seed_new_not_hub H E r M xo),c⟩
  · intro _ _ _ _ _ _ c d
    exact R.parent_unique c d

end BHPT.AtomPrep.ForestRoutes
