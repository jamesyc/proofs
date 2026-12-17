module
public import BHPT.PathChestRun

@[expose] public section

/-! Exact lifting theorem for the paired active index construction.
The index of every resulting run is an actual outstanding task, not a
triangle, orientation or random outcome. -/

namespace BHPT.PathCase

theorem split_pair_list {α β : Type} [DecidableEq β] (E : List α) (f g : α → β) :
    (E.flatMap fun e => [f e,g e]).Perm (E.map f ++ E.map g) := by
  apply List.perm_iff_count.mpr
  intro x
  induction E with
  | nil => simp
  | cons a E ih =>
    simp only [List.flatMap_cons,List.count_append,List.count_cons,List.count_nil,
      List.map_cons] at ih ⊢
    omega

theorem split_three_list {α β : Type} [DecidableEq β] (E : List α) (f g h : α → β) :
    (E.flatMap fun e => [f e,g e,h e]).Perm (E.map f ++ E.map h ++ E.map g) := by
  apply List.perm_iff_count.mpr
  intro x
  induction E with
  | nil => simp
  | cons a E ih =>
    simp only [List.flatMap_cons,List.count_append,List.count_cons,List.count_nil,
      List.map_cons] at ih ⊢
    omega

theorem index_inverse {α β : Type} {A : List α} {B : List β} {key : β → α}
    (unique : A.Nodup) (cover : (B.map key).Perm A) :
    ∃ f : {a // a ∈ A} → β, (∀ a, key (f a) = a.val) ∧
      (∀ a, f a ∈ B) ∧ (A.attach.map f).Perm B := by
  have inv (a : {a // a ∈ A}) : ∃ b ∈ B, key b = a.val :=
    List.mem_map.mp (cover.symm.subset a.property)
  let f := fun a => Classical.choose (inv a)
  have h (a) := Classical.choose_spec (inv a)
  have hn : (B.map key).Nodup := cover.symm.nodup unique
  refine ⟨f, fun a => (h a).2, fun a => (h a).1, ?_⟩
  apply List.perm_ext_iff_of_nodup _ (nodup_of_key hn) |>.mpr
  · intro x
    constructor
    · intro k
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp k
      exact (h a).1
    · intro k
      let a : {a // a ∈ A} := ⟨key x, cover.subset (List.mem_map.mpr ⟨x,k,rfl⟩)⟩
      exact List.mem_map.mpr ⟨a,List.mem_attach _ _,key_injective hn (h a).1 k (h a).2⟩
  · apply nodup_key (nodup_attachment unique)
    intro a _ b _ e
    exact Subtype.ext ((h a).2.symm.trans ((congrArg key e).trans (h b).2))

namespace FStock
variable {n j : Nat} {L : SideLayout n} (F : FStock L j)

abbrev Task := {a // a ∈ F.pending}

def paidSites (a : F.Task) (r : Run F.residual 3) :=
  [(a.val.1,r.site 1),(a.val.1,r.site 2)]

structure PaidRuns where
  part : F.Task → Run F.residual 3
  start : ∀ a, (part a).site 0 = L.left.toFun a.val.2
  finish : ∀ a, (part a).site (Fin.last 3) = L.right.toFun a.val.2
  fresh : ∀ a x, (part a).interior x → x ∉ F.forbidden a.val.1
  active : ∀ a x, (part a).interior x → x ≠ L.special
  unique : (F.pending.attach.flatMap fun a => F.paidSites a (part a)).Nodup
  exact : (F.pending.attach.flatMap fun a => (part a).edges).Perm F.residual.edges

namespace PaidRuns

variable {F}

theorem inside (R : F.PaidRuns) (a : F.Task) (x : Fin (hostOrder n)) :
    (R.part a).interior x ↔ (a.val.1,x) ∈ F.paidSites a (R.part a) := by
  simp only [paidSites,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨p,hp,hq,rfl⟩
    change Fin 4 at p
    rcases (show p = 1 ∨ p = 2 by omega) with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨1,by decide,by decide,rfl⟩
    · exact ⟨2,by decide,by decide,rfl⟩

theorem unique_owner {α β : Type} {xs : List α} {f : α → List β}
    (nd : (xs.flatMap f).Nodup) {a b : α} {x : β}
    (ha : a ∈ xs) (hb : b ∈ xs) (hx : x ∈ f a) (hy : x ∈ f b) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons c xs ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp ha with rfl|a'
    · rcases List.mem_cons.mp hb with rfl|b'
      · rfl
      · exact False.elim (nd.2.2 x hx x (List.mem_flatMap.mpr ⟨b,b',hy⟩) rfl)
    · rcases List.mem_cons.mp hb with rfl|b'
      · exact False.elim (nd.2.2 x hy x (List.mem_flatMap.mpr ⟨a,a',hx⟩) rfl)
      · exact ih nd.2.1 a' b'

theorem disjoint (R : F.PaidRuns) (a b : F.Task) (hs : a.val.1 = b.val.1)
    {x : Fin (hostOrder n)} (ha : (R.part a).interior x)
    (hb : (R.part b).interior x) : a = b := by
  have h := (R.inside a _).mp ha
  rw [hs] at h
  exact unique_owner R.unique (List.mem_attach _ a) (List.mem_attach _ b) h
    ((R.inside b _).mp hb)

theorem distinct_edges (R : F.PaidRuns) :
    (F.pending.attach.flatMap fun a => (R.part a).edges).Nodup :=
  R.exact.symm.nodup F.residual.nodup

theorem edge_disjoint (R : F.PaidRuns) (a b : F.Task)
    {x : Edge (hostOrder n)} (ha : x ∈ (R.part a).edges)
    (hb : x ∈ (R.part b).edges) : a = b :=
  unique_owner R.distinct_edges (List.mem_attach _ a) (List.mem_attach _ b) ha hb

end PaidRuns

/-- Install an entire paired-index solution. The list of indices on
which every piece of output is recorded is the original pending list. -/
theorem realize (solution : F.chest.Solved) : Nonempty F.PaidRuns := by
  obtain ⟨D,P⟩ := solution
  obtain ⟨f,spec,mem,full⟩ := index_inverse F.pending_unique P.pending
  have row (a) : (f a).s = a.val.1 := congrArg Prod.fst (spec a)
  have name (a) : (f a).z = a.val.2 := congrArg Prod.snd (spec a)
  let part := fun a => (f a).run P (mem a)
  refine ⟨⟨part,?_,?_,?_,?_,?_,?_⟩⟩
  · exact fun a => congrArg L.left.toFun (name a)
  · exact fun a => congrArg L.right.toFun (name a)
  · intro a x h
    rw [←row a]
    exact (Diamond.run_free P (mem a) h).1
  · intro a x h
    exact (Diamond.run_free P (mem a) h).2
  · let u := fun a : F.Task => (a.val.1,L.left.toFun (f a).x)
    let v := fun a : F.Task => (a.val.1,L.right.toFun (f a).y)
    have mn := (full.map Diamond.minusSlot).symm.nodup P.minusOnce
    have pn := (full.map Diamond.plusSlot).symm.nodup P.plusOnce
    rw [List.map_map] at mn pn
    apply (split_pair_list F.pending.attach u v).symm.nodup
    refine List.nodup_append.mpr ⟨?_,?_,?_⟩
    · apply nodup_key (nodup_attachment F.pending_unique)
      intro a ha b hb e
      apply key_injective mn ha hb
      exact Prod.ext ((row a).trans ((congrArg Prod.fst e).trans (row b).symm))
        (L.left.injective (congrArg Prod.snd e))
    · apply nodup_key (nodup_attachment F.pending_unique)
      intro a ha b hb e
      apply key_injective pn ha hb
      exact Prod.ext ((row a).trans ((congrArg Prod.fst e).trans (row b).symm))
        (L.right.injective (congrArg Prod.snd e))
    · intro x hx y hy e
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
      exact L.separate (f a).x (f b).y (congrArg Prod.snd e)
  · have edges (a) : (part a).edges =
        [Edge.map L.left (f a).minusEdge,L.arc (f a).arc,Edge.map L.right (f a).plusEdge] :=
      Diamond.run_edges P (mem a)
    rw [funext edges]
    refine (split_three_list _ _ _ _).trans (List.Perm.trans ?_ F.blocks)
    have m := ((full.map Diamond.minusEdge).trans P.minus).map (Edge.map L.left)
    have t := ((full.map Diamond.plusEdge).trans P.plus).map (Edge.map L.right)
    have k := ((full.map Diamond.arc).trans P.cross).map L.arc
    simp only [List.map_map] at m t k
    exact (m.append t).append k

end FStock
end BHPT.PathCase
