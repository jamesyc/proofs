module
public import BHPT.AtomDecompAWgoal

@[expose] public section

/-! Enumerate every possible parent payer exactly once in the
order used by the two actual sampling mechanisms. -/
namespace BHPT.AtomPrep.AtomDecomposition
open Binary Coins Nibble PinMerge
variable {g v K : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (R : D.Expansion) (A : U.Scaffold v)

theorem strip_nodup {α β : Type} {L : List α} (d : L.Nodup) (n : α→Nat)
    (f : (a : α)→Fin (n a)→β)
    (separate : ∀ a x b y,f a x=f b y→a=b)
    (unique : ∀ a x y,f a x=f a y→x=y) :
    (L.flatMap fun a => (List.finRange (n a)).map (f a)).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => List.Pairwise.map _ (fun x y ne e => ne (unique a x y e))
    (List.nodup_finRange _),?_⟩
  apply d.imp
  intro a b ne x hx y hy eq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  exact ne (separate a i b j eq)

abbrev SortedIndex (a : Fin D.jobs.length) := Fin (R.origin a).sorted.free.length

noncomputable def sortedPayer (a : Fin D.jobs.length) (x : SortedIndex R a) : D.Payer A :=
  .inr ⟨a,(R.origin a).down x⟩

noncomputable def upstream : List (D.Payer A) :=
  (A.hub.attach.flatMap fun h => (List.finRange h.val.pins).map
    fun j => Sum.inl ⟨h,j⟩) ++
  ((List.finRange D.jobs.length).flatMap fun a =>
    (List.finRange _).map (sortedPayer R A a))

theorem upstream_mem (z : D.Payer A) : z∈upstream R A := by
  rcases z with ⟨h,j⟩|⟨a,t⟩
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨h,List.mem_attach _ h,
      List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩)
  · apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_map.mpr
      ⟨(R.origin a).up t,List.mem_finRange _,?_⟩⟩
    rw [sortedPayer,(R.origin a).down_up]

theorem upstream_nd : (upstream R A).Nodup := by
  have base : A.hub.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y) hubKey
    (fun _ _ ne e => ne (congrArg _ e)) A.hub_key_nd
  have left : A.hub.attach.Nodup := List.Pairwise.of_map (S:=fun x y => x≠y)
    Subtype.val (fun _ _ ne e => ne (congrArg _ e))
    (by rw [List.attach_map_subtype_val];exact base)
  apply List.nodup_append.mpr
  refine ⟨strip_nodup left (fun h => h.val.pins)
    (fun h j => (Sum.inl ⟨h,j⟩ : D.Payer A))
    (fun _ _ _ _ e => congrArg Sigma.fst (Sum.inl.inj e))
    (fun _ _ _ e => eq_of_heq (Sigma.mk.inj (Sum.inl.inj e)).2),
    strip_nodup (List.nodup_finRange _) (fun a => (R.origin a).sorted.free.length)
      (sortedPayer R A) (fun _ _ _ _ e => congrArg Sigma.fst (Sum.inr.inj e))
      (fun a _ _ e => (R.origin a).down_inj (eq_of_heq (Sigma.mk.inj (Sum.inr.inj e)).2)),?_⟩
  intro p hp q hq e
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp hp
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,l⟩ := List.mem_flatMap.mp hq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
  contradiction

theorem upstream_sum (q : D.Payer A→Rat) :
    ((upstream R A).map q).sum=
      (A.hub.attach.map fun h => ((List.finRange h.val.pins).map
        fun j => q (.inl ⟨h,j⟩)).sum).sum+
      ((List.finRange D.jobs.length).map fun a => ((List.finRange _).map
        fun x => q (sortedPayer R A a x)).sum).sum := by
  rw [upstream,List.map_append,List.sum_append,Tariff.signed_flat,Tariff.signed_flat]
  simp only [List.map_map,Function.comp_def]

end BHPT.AtomPrep.AtomDecomposition
