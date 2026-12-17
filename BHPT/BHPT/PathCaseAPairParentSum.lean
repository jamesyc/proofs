module
public import BHPT.PathCaseAPairPointwise

@[expose] public section

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition

private theorem price_by_parent {A : Type} {n : Nat} (L : List A) (parent : A→Fin n)
    (f : Fin n→Rat) :
    (L.map fun x=>f (parent x)).sum=
      ((List.finRange n).map fun y=>((L.filter fun x=>parent x==y).length:Rat)*f y).sum := by
  induction L with
  | nil => simp [rat_sum_const]
  | cons a L ih =>
    change f (parent a)+(L.map fun x=>f (parent x)).sum=_
    have split (y : Fin n) :
        (((a::L).filter fun x=>parent x==y).length:Rat)*f y=
          (if y=parent a then f y else 0)+((L.filter fun x=>parent x==y).length:Rat)*f y := by
      by_cases eq : y=parent a
      · simp only [List.filter_cons,beq_iff_eq,eq,ite_true,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
        grind
      · simp [eq,Ne.symm eq,Rat.zero_add]
    rw [ih,List.map_congr_left (fun y _=>split y),rat_sum_map_add]
    have one : ((List.finRange n).map fun y=>if y=parent a then f y else 0).sum=f (parent a) := by
      exact Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange _) f
    rw [one]

namespace BulkBoard
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

theorem path_parent_multiplicity (a : Fin D.jobs.length) (f : B.Idx a→Rat) :
    ((B.job a).inside.map (fun t=>if h : (M a).marked t.low.val=true ∧ t.high.val<(B.job a).free
      then f ⟨t.high.val,h.2⟩ else 0)).sum =
      ((List.finRange (B.job a).free).map fun x=>B.spurParents M a x*f x).sum := by
  let L := (B.job a).inside.filter (fun t=>(M a).marked t.low.val)
  let par (t : LocalEdge (B.job a)) : B.Idx a :=
    if h : t.high.val<(B.job a).free then ⟨_,h⟩ else ⟨0,R.free_pos B.label B.slots B.edges a⟩
  have left : ((B.job a).inside.map (fun t=>if h : (M a).marked t.low.val=true ∧ t.high.val<(B.job a).free
      then f ⟨t.high.val,h.2⟩ else 0)).sum=(L.map fun t=>f (par t)).sum := by
    unfold L
    rw [sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t m
    have live : t.high.val<(B.job a).free := of_decide_eq_true (List.mem_filter.mp m).2
    by_cases h : (M a).marked t.low.val=true
    · rw [dite_eq_left ⟨h,live⟩,ite_eq_left h,show par t=⟨_,live⟩ from dite_eq_left live]
    · rw [dite_eq_right (fun m=>h m.1),ite_eq_right h]
  rw [left,price_by_parent]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg (fun n : Rat=>n*f x)
  unfold spurParents AtomTemplate.markedChildren L
  apply congrArg (fun U : List (LocalEdge (B.job a))=>(U.length:Rat))
  simp only [List.filter_filter]
  apply List.filter_congr
  intro t m
  have live : t.high.val<(B.job a).free := of_decide_eq_true (List.mem_filter.mp m).2
  have test : (par t==x)=(t.high.val==x.val) := by
    rw [show par t=⟨_,live⟩ from dite_eq_left live]
    exact Bool.eq_iff_iff.mpr ⟨fun h=>beq_iff_eq.mpr (congrArg Fin.val (beq_iff_eq.mp h)),
      fun h=>beq_iff_eq.mpr (Fin.ext (beq_iff_eq.mp h))⟩
  rw [test]
  exact Bool.and_comm _ _

end BulkBoard
end BHPT.AtomPrep.PinMerge
