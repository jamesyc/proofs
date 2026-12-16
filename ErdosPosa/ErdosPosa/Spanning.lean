module
public import ErdosPosa.Graph

@[expose] public section
namespace ErdosPosa

def keepEdges {V : Type} (G : Graph V) (E : List (V × V)) : Graph V where
  adj x y := G.adj x y ∧ ((x,y) ∈ E ∨ (y,x) ∈ E)
  symm := fun h => ⟨G.symm h.1,h.2.symm⟩
  loopless := fun v h => G.loopless v h.1

theorem Reach.keepMore {V : Type} {G : Graph V} {B : Region V}
    {E F : List (V × V)} {x y : V}
    (hp : Reach (keepEdges G E) B x y) (hsub : E ⊆ F) :
    Reach (keepEdges G F) B x y := by
  induction hp with
  | refl hx => exact .refl hx
  | step _ he hV ih => exact ih.step ⟨he.1, he.2.imp (fun hh => hsub hh) (fun hh => hsub hh)⟩ hV

private theorem reach_leaves {V : Type} {G : Graph V} {B A : Region V} {x y : V}
    (p : Reach G B x y) (hx : A x) (hy : ¬ A y) :
    ∃ u v, A u ∧ B v ∧ ¬A v ∧ G.adj u v := by
  classical
  by_cases h : ∃ u v, A u ∧ B v ∧ ¬A v ∧ G.adj u v
  · exact h
  · exact False.elim (hy (p.preserve hx (fun {_ v} hu hv he => Classical.byContradiction
      (fun hnv => h ⟨_,v,hu,hv,hnv,he⟩))))

/-- For a finite connected region, one can preserve reachability using
at most |region|−1 edges. The list L may contain additional vertices. -/
theorem retain_spanning_edges {V : Type} {G : Graph V} {B : Region V} {root : V}
    (L : List V) (hroot : B root) (hL : ∀ ⦃v⦄, B v → v ∈ L)
    (reach : ∀ ⦃v⦄, B v → Reach G B root v) :
    ∃ E : List (V × V), E.length+1 ≤ L.length ∧
      (∀ ⦃v⦄, B v → Reach (keepEdges G E) B root v) ∧
      (∀ ⦃u v⦄, (u,v) ∈ E → B u ∧ B v ∧ G.adj u v) := by
  classical
  have go (n : Nat) : ∀ (seen : List V) (E : List (V × V)),
      L.length-seen.length = n → seen.Nodup → root ∈ seen →
      (∀ ⦃v⦄, v ∈ seen → B v) → E.length+1 = seen.length →
      (∀ ⦃v⦄, v ∈ seen → Reach (keepEdges G E) B root v) →
      (∀ ⦃u v⦄, (u,v) ∈ E → B u ∧ B v ∧ G.adj u v) →
      ∃ F : List (V × V), F.length+1 ≤ L.length ∧
        (∀ ⦃v⦄, B v → Reach (keepEdges G F) B root v) ∧
        (∀ ⦃u v⦄, (u,v) ∈ F → B u ∧ B v ∧ G.adj u v) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro seen E hn hnd hR hB hlen hreach hE
      by_cases hmiss : ∃ v, B v ∧ v ∉ seen
      · obtain ⟨w,hw,hwm⟩ := hmiss
        obtain ⟨u,v,hu,hv,hout,hadj⟩ := reach_leaves (reach hw) hR hwm
        have hnew : (v::seen).Nodup := List.nodup_cons.mpr ⟨hout,hnd⟩
        have hinside : ∀ ⦃a⦄, a ∈ v::seen → B a := by
          intro a ha
          rcases List.mem_cons.mp ha with he | hm
          · exact he.symm ▸ hv
          · exact hB hm
        have hbound := hnew.length_le_of_subset
          (show v::seen ⊆ L from fun {_} ha => hL (hinside ha))
        refine ih (L.length-(v::seen).length) (by simp only [List.length_cons] at *; omega)
          (v::seen) ((u,v)::E) rfl hnew (List.mem_cons_of_mem _ hR) hinside ?_ ?_ ?_
        · simpa only [List.length_cons,Nat.add_assoc] using congrArg (·+1) hlen
        · intro a ha
          rcases List.mem_cons.mp ha with he | hm
          · subst a
            exact ((hreach hu).keepMore (fun {_} hh => List.mem_cons_of_mem _ hh)).step
              ⟨hadj,Or.inl (List.mem_cons_self ..)⟩ hv
          · exact (hreach hm).keepMore (fun {_} hh => List.mem_cons_of_mem _ hh)
        · intro a b hab
          rcases List.mem_cons.mp hab with he | hm
          · cases he
            exact ⟨hB hu,hv,hadj⟩
          · exact hE hm
      · refine ⟨E,?_,fun {_} hv => hreach (Classical.byContradiction
          (fun hh => hmiss ⟨_,hv,hh⟩)),hE⟩
        rw [hlen]
        exact hnd.length_le_of_subset (fun {_} hv => hL (hB hv))
  exact go (L.length-[root].length) [root] [] rfl (by simp) (by simp)
    (fun {_} hv => by simp_all) rfl
    (fun {v} hv => by have he := List.mem_singleton.mp hv; subst v; exact .refl hroot)
    (fun {_ _} hv => by simp at hv)

end ErdosPosa
