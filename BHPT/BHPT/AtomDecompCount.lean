module
public import BHPT.AtomDecompRoutes
public import BHPT.AtomDecompTypes

@[expose] public section

namespace BHPT.AtomPrep

/-- If both predecessors at a meeting are old then both are
nonhub skeleton labels. Single predecessors may include pins. -/
def AnchorTopology.MeetingOlder {T : Tree} {K : Nat} (D : AnchorTopology T K) : Prop :=
  ∀ a,2≤(D.earlier a).length→∀ p∈D.earlier a,p∈D.old→p∈D.skeleton ∧ p∉D.hubs

namespace Decomp
variable {n : Nat}

noncomputable def vertices (P : Fin n → Prop) : List (Fin n) := by
  classical exact (List.finRange n).filter fun x => decide (P x)

@[simp] theorem mem_vertices {P : Fin n → Prop} {x} : x∈vertices P ↔ P x := by
  classical simp [vertices]

theorem nd (P : Fin n → Prop) : (vertices P).Nodup :=
  (List.nodup_finRange _).filter _

theorem cost {α β : Type} (L : List α) (f : α → List β) (c : Nat)
    (h : ∀ x∈L,c≤(f x).length) : c*L.length ≤ (L.flatMap f).length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.length_cons,Nat.mul_succ,List.flatMap_cons,List.length_append]
    have p := h x (List.mem_cons_self ..)
    have q := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem charge {α β : Type} {L : List α} (d : L.Nodup) (f : α→List β)
    (nd : ∀ x∈L,(f x).Nodup)
    (inj : ∀ x∈L,∀ y∈L,∀ p∈f x,p∈f y→x=y) : (L.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨nd,?_⟩
  exact List.Pairwise.imp_of_mem (fun x y ne a ha b hb e =>
    ne (inj _ x _ y a ha (e.symm ▸ hb))) d

theorem length_one {α : Type} {L : List α} (d : L.Nodup)
    (uniq : ∀ x∈L,∀ y∈L,x=y) : L.length≤1 := by
  cases L with
  | nil => exact Nat.zero_le _
  | cons x L =>
    have sub : x::L ⊆ [x] := fun y hy => List.mem_singleton.mpr (uniq _ hy x (List.mem_cons_self ..))
    exact d.length_le_of_subset sub

theorem length_two {α : Type} {L : List α} (d : L.Nodup) (P : α→Prop)
    (p : ∀ x∈L,∀ y∈L,P x→P y→x=y)
    (q : ∀ x∈L,∀ y∈L,¬P x→¬P y→x=y) : L.length≤2 := by
  classical
  let t := fun x => decide (P x)
  have a := length_one (d.filter t) (fun _ ha _ hb => p _ (List.mem_filter.mp ha).1
    _ (List.mem_filter.mp hb).1 (of_decide_eq_true (List.mem_filter.mp ha).2)
    (of_decide_eq_true (List.mem_filter.mp hb).2))
  have b := length_one (d.filter fun x => !t x) (fun _ ha _ hb => q _ (List.mem_filter.mp ha).1
    _ (List.mem_filter.mp hb).1 (by simpa [t] using (List.mem_filter.mp ha).2)
    (by simpa [t] using (List.mem_filter.mp hb).2))
  have split := ForestRoutes.filter_split_count L t
  omega

theorem inject_bound {α β : Type} {L : List α} (d : L.Nodup)
    (A : List β) (Q : α→β→Prop)
    (ex : ∀ x∈L,∃ y∈A,Q x y)
    (inj : ∀ x∈L,∀ y∈L,∀ p∈A,Q x p→Q y p→x=y) : L.length≤A.length := by
  classical
  cases L with
  | nil => exact Nat.zero_le _
  | cons a B =>
    let C := a::B
    let g := fun (x : α) => if hx : x∈C then Classical.choose (ex x hx)
      else Classical.choose (ex a (List.mem_cons_self ..))
    have spec (x : α) (hx : x∈C) : g x ∈ A ∧ Q x (g x) := by
      simp only [g,dite_eq_left hx]
      exact Classical.choose_spec (ex x hx)
    have uniq : (C.map g).Nodup := List.pairwise_map.mpr
      (List.Pairwise.imp_of_mem (fun {x y} a b ne eq => ne (inj _ a _ b _ (spec x a).1
        (spec x a).2 (eq.symm ▸ (spec y b).2))) d)
    have le := uniq.length_le_of_subset (l₂ := A) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact (spec _ hx).1)
    simpa only [List.length_map,C] using le

end Decomp

namespace ForestRoutes

open Decomp
variable {n : Nat} (R : ForestRoutes (Fin n)) (A : List (Fin n))

noncomputable def forks := vertices (R.Fork A)
noncomputable def close := vertices (fun x => x∈A ∨ R.Fork A x)

theorem mem_close {x} : x∈R.close A ↔ x∈A ∨ R.Fork A x := mem_vertices

theorem inside_close : A ⊆ R.close A := fun _ hx => (R.mem_close _).mpr (.inl hx)

theorem below_of_close {x} (h : R.Below (R.close A) x) : R.Below A x := by
  obtain ⟨p,hp,xp⟩ := h
  rcases (R.mem_close _).mp hp with a|⟨u,_,c,_,_,⟨y,hy,uy⟩,_⟩
  · exact ⟨p,a,xp⟩
  · exact ⟨y,hy,R.trans xp (R.parent_of_child c uy)⟩

theorem closed : R.HullClosed (R.close A) := by
  rintro p ⟨u,v,c,d,n,a,b⟩
  exact (R.mem_close _).mpr (.inr ⟨u,v,c,d,n,R.below_of_close A a,R.below_of_close A b⟩)

theorem fork_charge : 2*(R.forks A).length ≤ (R.close A).length := by
  let B := R.close A
  let L := R.forks A
  let f := fun x => vertices (R.Next B x)
  have uniq : (L.flatMap f).Nodup :=
    charge (nd _) f (fun _ _ => nd _) (fun _ _ _ _ _ hx hy =>
      R.next_left (mem_vertices.mp hx) (mem_vertices.mp hy))
  have sub : L.flatMap f ⊆ B := by
    intro y hy
    obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hy
    exact (show R.Next B x y from mem_vertices.mp h).2.1
  refine Nat.le_trans (cost L f 2 ?_) (uniq.length_le_of_subset sub)
  intro x hx
  have fork : R.Fork A x := mem_vertices.mp hx
  have xb := (R.mem_close A).mpr (Or.inr fork)
  obtain ⟨u,v,c,d,neq,⟨z,az,uz⟩,⟨w,aw,vw⟩⟩ := fork
  obtain ⟨r,mr,ur⟩ := R.next_of_below xb c ⟨z,R.inside_close A az,uz⟩
  obtain ⟨s,ms,vs⟩ := R.next_of_below xb d ⟨w,R.inside_close A aw,vw⟩
  have rs : r≠s := fun h => neq (R.unique_child c d ur (h.symm ▸ vs))
  have pair : [r,s].Nodup := by simp [rs]
  refine pair.length_le_of_subset ?_
  intro t ht
  rcases List.mem_cons.mp ht with e|ht
  · exact e.symm ▸ mem_vertices.mpr mr
  · exact (List.mem_singleton.mp ht).symm ▸ mem_vertices.mpr ms

theorem close_bound : (R.close A).length ≤ 2*A.length := by
  have sub : R.close A ⊆ A ++ R.forks A := by
    intro x hx
    exact List.mem_append.mpr (((R.mem_close _).mp hx).imp_right mem_vertices.mpr)
  have h := (show (R.close A).Nodup from nd _).length_le_of_subset sub
  rw [List.length_append] at h
  have n := R.fork_charge A
  omega

end ForestRoutes
end BHPT.AtomPrep
