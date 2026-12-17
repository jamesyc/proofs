module
public import BHPT.AtomDecompCount

@[expose] public section

namespace BHPT.AtomPrep.ForestRoutes
open Decomp

variable {n : Nat} (R : ForestRoutes (Fin n))
variable (H : List (Fin n)) (r : Fin n) {x y z : Fin n}

noncomputable def parents := vertices (fun x => ∃ y∈H,R.Child x y)

theorem parents_bound : (R.parents H).length ≤ H.length :=
  inject_bound (nd _) H R.Child (fun _ h => mem_vertices.mp h)
    (fun _ _ _ _ _ _ a b => R.parent_unique a b)

/-- First children of selected sites on the routes to other selected
sites. Charge each one to its first marked descendant. -/
noncomputable def forward := vertices (fun x => (∃ h∈H,R.Child h x) ∧ R.Below (r::H) x)

theorem forward_bound : (R.forward H r).length ≤ (r::H).length := by
  let B := r::H
  let C := fun x y => ∃ h, R.Child h x ∧ R.Next B h y ∧ R.Under x y
  apply inject_bound (nd _) B C
  · intro x hx
    obtain ⟨⟨h,hh,ch⟩,b⟩ := mem_vertices.mp hx
    obtain ⟨y,s,u⟩ := R.next_of_below (List.mem_cons_of_mem r hh) ch b
    exact ⟨y,s.2.1,h,ch,s,u⟩
  · rintro x _ y _ z _ ⟨p,c,h,m⟩ ⟨q,d,k,l⟩
    have eq := R.next_left h k
    subst q
    exact R.unique_child c d m l

noncomputable def skel := vertices (fun x =>
  x∈R.close (r::H) ∨ x∈R.parents H ∨ x∈R.forward H r)

theorem skel_bound : (R.skel H r).length ≤ 4*(H.length+1) := by
  have sub : R.skel H r ⊆ R.close (r::H) ++ (R.parents H ++ R.forward H r) := by
    intro x hx
    rw [List.mem_append,List.mem_append]
    exact mem_vertices.mp hx
  have h := (show (R.skel H r).Nodup from nd _).length_le_of_subset sub
  rw [List.length_append,List.length_append] at h
  have a := R.close_bound (r::H)
  have b := R.parents_bound H
  have c := R.forward_bound H r
  simp only [List.length_cons] at a c
  omega

theorem skel_of_seed (s : x∈r::H) : x∈R.skel H r :=
  mem_vertices.mpr (.inl (R.inside_close _ s))

theorem skel_of_hub (h : x∈H) : x∈R.skel H r :=
  R.skel_of_seed H r (List.mem_cons_of_mem _ h)

theorem skel_below (s : x∈R.skel H r) : R.Below (r::H) x := by
  rcases mem_vertices.mp s with a|b|c
  · exact R.below_of_close _ ⟨x,a,R.refl _⟩
  · obtain ⟨y,hy,k⟩ := mem_vertices.mp b
    exact ⟨y,List.mem_cons_of_mem _ hy,(R.child_above k).1⟩
  · exact (mem_vertices.mp c).2

noncomputable def tips (h : Fin n) :=
  vertices (fun p => h∈H ∧ R.Child h p ∧ ¬R.Below (r::H) p)

noncomputable def installed := R.skel H r ++ H.flatMap (R.tips H r)

theorem mem_installed : x∈R.installed H r ↔ x∈R.skel H r ∨ ∃ h∈H,x∈R.tips H r h := by
  simp only [installed,List.mem_append,List.mem_flatMap]

theorem skel_installed (s : x∈R.skel H r) : x∈R.installed H r :=
  List.mem_append_left _ s

theorem tip_installed (s : y∈R.tips H r x) : y∈R.installed H r :=
  (R.mem_installed H r).mpr (.inr ⟨x,(mem_vertices.mp s).1,s⟩)

theorem installed_distinct (d : H.Nodup) : (R.installed H r).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨nd _,charge d _ (fun _ _ => nd _) (fun _ _ _ _ _ hx hy =>
    R.parent_unique (mem_vertices.mp hx).2.1 (mem_vertices.mp hy).2.1),?_⟩
  intro a ha b hb e
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hb
  exact (mem_vertices.mp h).2.2 (R.skel_below H r (e ▸ ha))

theorem tips_iff :
    y∈R.tips H r x ↔ x∈H ∧ y∉R.skel H r ∧ R.Link x y := by
  constructor
  · intro p
    obtain ⟨a,b,c⟩ := mem_vertices.mp p
    exact ⟨a,fun s => c (R.skel_below H r s),Or.inl b⟩
  · rintro ⟨h,s,c|c⟩
    · exact mem_vertices.mpr ⟨h,c,fun b => s (mem_vertices.mpr (.inr (.inr
        (mem_vertices.mpr ⟨⟨x,h,c⟩,b⟩))))⟩
    · exact False.elim (s (mem_vertices.mpr (.inr (.inl (mem_vertices.mpr ⟨x,h,c⟩)))))

theorem hub_link (h : x∈H) (e : R.Link x y) : y∈R.installed H r := by
  by_cases s : y∈R.skel H r
  · exact R.skel_installed H r s
  · exact R.tip_installed H r ((R.tips_iff _ _).mpr ⟨h,s,e⟩)

theorem old_below (h : x∈R.installed H r) (b : R.Below (r::H) x) : x∈R.skel H r := by
  rcases (R.mem_installed _ _).mp h with s|⟨p,_,t⟩
  · exact s
  · exact False.elim ((mem_vertices.mp t).2.2 b)

theorem old_child (h : y∈R.installed H r) (c : R.Child x y) (u : x∉H) :
    y∈R.skel H r := by
  rcases (R.mem_installed _ _).mp h with s|⟨p,hp,t⟩
  · exact s
  · exact False.elim (u ((R.parent_unique (mem_vertices.mp t).2.1 c) ▸ hp))

theorem tip_pendant (t : y∈R.tips H r x) (a : z∈R.installed H r)
    (e : R.Link y z) : z=x := by
  obtain ⟨_,c,b⟩ := mem_vertices.mp t
  rcases e with e|e
  · have h : y∉H := fun h => b ⟨y,List.mem_cons_of_mem _ h,R.refl _⟩
    obtain ⟨q,m,k⟩ := R.skel_below H r (R.old_child H r a e h)
    exact False.elim (b ⟨q,m,R.parent_of_child e k⟩)
  · exact R.parent_unique e c

/-- The full hull is closed at every fork without charging its
potentially many free pins to the number of new sites. -/
noncomputable def baseMarks (M : List (Fin n)) :=
  R.skel H r ++ R.parents (R.skel H r) ++ M

noncomputable def extra (M : List (Fin n)) :=
  vertices (fun x => x∈R.close (R.baseMarks H r M) ∧ x∉R.installed H r)

noncomputable def anchor (M : List (Fin n)) := R.installed H r ++ R.extra H r M

variable (M : List (Fin n))

theorem extra_bound :
    (R.extra H r M).length ≤ 16*(H.length+1)+2*M.length := by
  have sub : R.extra H r M ⊆ R.close (R.baseMarks H r M) :=
    fun _ hp => (mem_vertices.mp hp).1
  have c := Nat.le_trans ((show (R.extra H r M).Nodup from nd _).length_le_of_subset sub)
    (R.close_bound _)
  simp only [baseMarks,List.length_append] at c
  have a := R.skel_bound H r
  have b := R.parents_bound (R.skel H r)
  omega

theorem installed_anchor : R.installed H r ⊆ R.anchor H r M :=
  fun _ h => List.mem_append_left _ h

theorem core_anchor : R.close (R.baseMarks H r M) ⊆ R.anchor H r M := by
  intro x h
  by_cases a : x∈R.installed H r
  · exact R.installed_anchor H r M a
  · exact List.mem_append_right _ (mem_vertices.mpr ⟨h,a⟩ : x∈R.extra H r M)

theorem base_anchor : R.baseMarks H r M ⊆ R.anchor H r M :=
  List.Subset.trans (R.inside_close _) (R.core_anchor H r M)

theorem marked_anchor : M ⊆ R.anchor H r M :=
  fun _ h => R.base_anchor H r M (List.mem_append_right _ h)

theorem root_anchor : r∈R.anchor H r M :=
  R.installed_anchor H r M (R.skel_installed H r (R.skel_of_seed H r (List.mem_cons_self ..)))

theorem above_old_in (c : R.Child x y) (yo : y∈R.installed H r) : x∈R.anchor H r M := by
  rcases (R.mem_installed H r).mp yo with s|⟨p,hp,t⟩
  · exact R.base_anchor H r M (List.mem_append_left _
      (List.mem_append_right _ (mem_vertices.mpr ⟨y,s,c⟩ : x∈R.parents (R.skel H r))))
  · exact R.installed_anchor H r M (R.skel_installed H r (R.skel_of_hub H r
      ((R.parent_unique (mem_vertices.mp t).2.1 c) ▸ hp)))

theorem below_anchor (c : R.Child x y) (h : x∉H)
    (b : R.Below (R.anchor H r M) y) : R.Below (R.baseMarks H r M) y := by
  obtain ⟨z,hz,yz⟩ := b
  rcases List.mem_append.mp hz with hz|hz
  · rcases (R.mem_installed _ _).mp hz with s|⟨p,hp,t⟩
    · exact ⟨z,List.mem_append_left _ (List.mem_append_left _ s),yz⟩
    by_cases e : y=z
    · subst z
      exact False.elim (h ((R.parent_unique (mem_vertices.mp t).2.1 c) ▸ hp))
    · have yp := R.child_step (mem_vertices.mp t).2.1 ⟨yz,e⟩
      exact ⟨p,List.mem_append_left _ (List.mem_append_left _ (R.skel_of_hub H r hp)),yp⟩
  · exact R.below_of_close _ ⟨z,(mem_vertices.mp hz).1,yz⟩

theorem anchor_closed : R.HullClosed (R.anchor H r M) := by
  rintro x ⟨u,v,c,d,e,a,b⟩
  by_cases h : x∈H
  · exact R.installed_anchor H r M (R.skel_installed H r (R.skel_of_hub H r h))
  · exact R.core_anchor H r M ((R.mem_close _).mpr (.inr
      ⟨u,v,c,d,e,R.below_anchor H r M c h a,R.below_anchor H r M d h b⟩))

end BHPT.AtomPrep.ForestRoutes
