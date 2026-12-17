module
public import BHPT.AtomBulkFinishSpurRatio

@[expose] public section

/-! # Expose each boundary edge exactly once
Every actual edge is owned by its greater index. Internal edges are
the child-indexed roster used earlier. The remaining edges are in
bijection with the given boundary names, including when that roster
is empty or the atom has only one free position. -/

namespace BHPT.AtomPrep
open Coins Nibble Binary Decomp BulkPattern
variable {v g : Nat} {S : AtomTemplate v g}

namespace RootedBulk
variable (R : RootedBulk S)

noncomputable def exterior (i : Fin S.fixed) : LocalEdge S :=
  Classical.choose (R.attachment i)

theorem exterior_spec (i : Fin S.fixed) :
    R.exterior i∈S.graph.edges ∧ (R.exterior i).high.val=S.free+i.val ∧
    ∀ e∈S.graph.edges,e.high.val=S.free+i.val→e=R.exterior i :=
  Classical.choose_spec (R.attachment i)

theorem external (i : Fin S.fixed) : ¬(R.exterior i).high.val<S.free :=
  Nat.not_lt.mpr ((R.exterior_spec i).2.1.symm ▸ Nat.le_add_right S.free i.val)

theorem external_end (i : Fin S.fixed) :
    fixedEnd S (R.exterior i) (R.external i)=i := by
  apply Fin.ext
  change (R.exterior i).high.val-S.free=i.val
  rw [(R.exterior_spec i).2.1,Nat.add_sub_cancel_left]

theorem split_edges :
    (S.inside ++ (List.finRange S.fixed).map R.exterior).Perm S.graph.edges := by
  have nd : ((List.finRange S.fixed).map R.exterior).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply (List.nodup_finRange _).imp
    intro i j ne eq
    have a := (R.exterior_spec i).2.1
    rw [eq,(R.exterior_spec j).2.1] at a
    exact ne (Fin.ext (by omega))
  have both : (S.inside ++ (List.finRange S.fixed).map R.exterior).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨S.graph.nodup.filter _,nd,?_⟩
    intro t m e n eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp n
    subst t
    exact R.external i (of_decide_eq_true (List.mem_filter.mp m).2)
  apply (List.perm_ext_iff_of_nodup both S.graph.nodup).mpr
  intro t
  rw [List.mem_append,AtomTemplate.inside,List.mem_filter,decide_eq_true_eq,List.mem_map]
  constructor
  · rintro (⟨m,_⟩|⟨i,_,rfl⟩)
    · exact m
    exact (R.exterior_spec i).1
  intro m
  by_cases h : t.high.val<S.free
  · exact .inl ⟨m,h⟩
  let i := fixedEnd S t h
  have k : i.val=t.high.val-S.free := rfl
  exact .inr ⟨i,List.mem_finRange _,((R.exterior_spec i).2.2 t m (by omega)).symm⟩

theorem full_sum (f : LocalEdge S→Rat) :
    (S.graph.edges.map f).sum=(S.inside.map f).sum+
      ((List.finRange S.fixed).map fun i => f (R.exterior i)).sum := by
  rw [←rat_sum_perm R.split_edges f,List.map_append,List.sum_append,List.map_map]
  rfl

end RootedBulk

namespace PinMerge
variable {c : Nat} {P : BulkPaint v g c} (R : RootedBulk S)
    (J : BulkMenu S P) (st : BulkStatus v g) (σ : BulkTape v g c)

theorem BulkMenu.external_arc (i : Fin S.fixed) (y z : Fin v) :
    J.arc st σ (R.exterior i) y z =
    if S.anchor i=z then J.role st σ
      ⟨(R.exterior i).low.val,edge_free J.incident _ (R.exterior_spec i).1⟩ y else 0 := by
  rw [BulkMenu.arc,edgeWord,dite_eq_right (R.external i),R.external_end]
  by_cases h : S.anchor i=z
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  rw [ite_eq_right h,ite_eq_right h]

end PinMerge
end BHPT.AtomPrep
