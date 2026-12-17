module
public import BHPT.PathCaseAPairIdeal
public import BHPT.AtomBulkFinishSpurRatio

@[expose] public section

/-! Two canonical members of the original marked-pair upper estimate.
Ordinary edges retain the double-slot forecast. A spur's parent is
counted once for each marked child, not merely as a distinct parent. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion}

namespace AtomTemplate
variable (U : AtomTemplate v g)

def markedChildren (mark : Nat→Bool) (x : Fin U.free) : Nat :=
  (U.inside.filter (fun t=>mark t.low.val && (t.high.val==x.val))).length

theorem markedChildren_le_degree (mark : Nat→Bool) (x : Fin U.free) :
    markedChildren U mark x≤localDegree U x := by
  unfold markedChildren localDegree Graph.degree
  have nd : (U.inside.filter (fun t=>mark t.low.val && (t.high.val==x.val))).Nodup :=
    (U.graph.nodup.filter _).filter _
  apply nd.length_le_of_subset
  intro e h
  obtain ⟨inn,hh⟩ := List.mem_filter.mp h
  have labeled := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hh).2
  exact List.mem_filter.mpr ⟨(List.mem_filter.mp inn).1,
    decide_eq_true (.inr (Fin.ext labeled.symm))⟩

end AtomTemplate

namespace BulkBoard
variable (B : BulkBoard R v c) (M : B.Changes)

noncomputable def spurParents : B.Field Rat :=
  fun a x=>(AtomTemplate.markedChildren (B.job a) (M a).marked x:Rat)

theorem spur_parents_nonneg (a : Fin D.jobs.length) (x : B.Idx a) :
    0≤B.spurParents M a x := Rat.natCast_nonneg

theorem spur_parents_coeffs : B.coefficients (B.spurParents M) := by
  intro a x
  have b := AtomTemplate.markedChildren_le_degree (B.job a) (M a).marked x
  have q : AtomTemplate.markedChildren (B.job a) (M a).marked x≤(B.job a).siteWeight x :=
    Nat.le_trans b (Nat.le_add_left _ _)
  have p := B.spur_parents_nonneg M a x
  have h := Rat.natCast_le_natCast.mpr q
  have u : 0≤((B.job a).siteWeight x:Rat) := Rat.natCast_nonneg
  exact ⟨by grind,h⟩

noncomputable def ordinaryInner (i : Fin g) (y z : Fin v) : BulkReport B i :=
  { B.inner i y z with
    weight := fun a x=> if (M a).marked x.val then 0 else (B.inner i y z).weight a x
    bounded := fun a x=>by
      split
      · have pos : 0≤((B.inner i y z).width a x:Rat) := Rat.natCast_nonneg
        exact ⟨by grind,pos⟩
      · exact (B.inner i y z).bounded a x }

theorem ordinary_inner_nonneg (i : Fin g) (y z : Fin v) : (B.ordinaryInner M i y z).Positive := by
  intro a m x
  change 0≤(if (M a).marked x.val then 0 else (B.inner i y z).weight a x)
  split
  · exact Rat.le_refl
  · exact (B.inner_positive i y z) a m x

theorem ordinary_inner_debit_eq (i : Fin g) (y z : Fin v) (err : Rat) :
    B.debit (B.ordinaryInner M i y z) err=B.debit (B.inner i y z) err := rfl

theorem ordinary_inner_price {limit : Fin g→Nat} (cost : D.Costed w v limit)
    (i : Fin g) (y z : Fin v) (within : (F i).order≤v)
    (err : Rat) (read : (B.ordinaryInner M i y z).Banked err) :
    (B.ordinaryInner M i y z).observed≤B.edgePrice i y z*(B.ordinaryInner M i y z).goal+
      B.debit (B.inner i y z) err := by
  let T := B.ordinaryInner M i y z
  have h := (T.discharge cost within read _ _ (B.exceptional_arity i y z)
    (Nat.le_refl _)).upper (B.ordinary_inner_nonneg M i y z)
  change T.observed-T.factor*T.goal≤B.debit T err at h
  rw [show T.factor=B.edgePrice i y z from rfl,B.ordinary_inner_debit_eq M i y z err] at h
  grind

end BulkBoard
end BHPT.AtomPrep.PinMerge
