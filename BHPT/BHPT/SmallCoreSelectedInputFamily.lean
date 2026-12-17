module
public import BHPT.SmallCoreSelectedAssistedInput
public import BHPT.SmallCoreExceptionalSpreadProgram
public import BHPT.SmallCoreSpreadActive
public import BHPT.SmallCoreExceptionalSpreadFirst
public import BHPT.SmallCoreSpreadDesk
public import BHPT.SmallCoreSpreadMarch
public import BHPT.SmallCoreExceptionalSpreadNativeTape

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected ExceptionalSpread DiffuseOwner
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
    {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual) (A : Z.NativeAuxTape)

/-- One previously realized spread panel and integral payment. The
introduction of this object is outside the selected route and must
use the one native weighted spread draw, not a fresh favorable copy. -/
structure SelectedPaidSpread where
  program : Z.NativeSpreadProgram A
  k : Nat
  tips : List (Fin (m+1+p)×Nat)
  actual : ActiveSpread Z A program k tips

namespace SelectedPaidSpread
noncomputable def paid (S : Z.SelectedPaidSpread A) : List (Edge (m+1+p)) :=
  (List.finRange (spreadLabels Z A).length).flatMap (fun i=>(S.actual.cut.guest i).paid)
end SelectedPaidSpread

/-- The selected family has exactly the active survivor index set,
immutable original guest/tree IDs, old physical leaf images and
a fixed heavy/light decision on each original eligible class. -/
structure SelectedInputFamily where
  row : (i : Fin A.U.length) →
    NativeSelectedInput (m:=A.U.length) (A.M.original (A.U.get i) (List.get_mem _ _)) Z.hostGraph
  heavy : Fin A.U.length→Bool
  exactClass : ∀ i u,u∈(row i).date.selected++(row i).date.aux →
    largeSite A.U.length (tipCount (Z.exceptionalFamily (A.U.get i)) u)=heavy i
  passiveHeads : ∀ i u,u∈(row i).earlier.tips→(row i).earlier.paidAt.image u∈Z.exceptionPassive
  donorAncestors : ∀ i u,u∈(row i).date.donors→(row i).core.image u∈Z.restLabels
  visibleAux : ∀ i,(row i).date.VisibleAux (AuxiliaryJ+3)

variable (B : Z.AuxPrefixBook A.M A.pre A.peelPaid)

include B in
theorem native_selected_row
    (S : (p≤20*(spreadLabels Z A).length ∧ (spreadLabels Z A)≠[])→Nonempty (Z.SelectedPaidSpread A))
    (i : Fin A.U.length) :
    ∃ Q : NativeSelectedInput (m:=A.U.length) (A.M.original (A.U.get i) (List.get_mem _ _)) Z.hostGraph,
      (∀ u∈Q.earlier.tips,Q.earlier.paidAt.image u∈Z.exceptionPassive) ∧
      (∀ u∈Q.date.donors,Q.core.image u∈Z.restLabels) ∧ Q.date.VisibleAux (AuxiliaryJ+3) := by
  let result (y : Fin (m+1+p)) (hy : y∈A.U) :=
    ∃ Q : NativeSelectedInput (m:=A.U.length) (A.M.original y hy) Z.hostGraph,
      (∀ u∈Q.earlier.tips,Q.earlier.paidAt.image u∈Z.exceptionPassive) ∧
      (∀ u∈Q.date.donors,Q.core.image u∈Z.restLabels) ∧ Q.date.VisibleAux (AuxiliaryJ+3)
  let x := A.U.get i
  have hU : x∈A.U := List.get_mem _ _
  have apart : x∉Z.exceptionPassive := by
    have h := Z.exception_separate
    intro pMem
    exact (List.nodup_append.mp (List.nodup_append.mp h).1).2.2 _ (A.peel.remain hU) _ pMem rfl
  rcases native_auxiliary_route A.M hU with single|⟨cyclic,active⟩|⟨spread,active⟩|assist
  · obtain ⟨Q,_,heads,_,donors,vis⟩ := SingleHistory.native_selected_input Z A.M A.singles
      (List.Subset.refl _) single hU apart
    exact ⟨Q,heads,fun u h=>False.elim (List.not_mem_nil (donors ▸ h)),
      Q.date.visible_aux_mono vis (by decide +kernel)⟩
  · rcases A.cyclic with ⟨small,_⟩|⟨C,_⟩
    · exact False.elim (Nat.not_lt_of_ge active small)
    · obtain ⟨j,eq⟩ := List.get_of_mem cyclic
      change cyclicAddress A.M j=A.U.get i at eq
      have jU : cyclicAddress A.M j∈A.U := eq.symm ▸ hU
      obtain ⟨Q,_,heads,donors,vis⟩ := CyclicMenuReceipt.native_selected_input Z A.M C j jU
      have out : ∃ Q : NativeSelectedInput (m:=A.U.length)
          (A.M.original (cyclicAddress A.M j) jU) Z.hostGraph,
          (∀ u∈Q.earlier.tips,Q.earlier.paidAt.image u∈Z.exceptionPassive) ∧
          (∀ u∈Q.date.donors,Q.core.image u∈Z.restLabels) ∧ Q.date.VisibleAux (AuxiliaryJ+3) :=
        ⟨Q,heads,fun u h=>False.elim (List.not_mem_nil (donors ▸ h)),
      Q.date.visible_aux_mono vis (by decide +kernel)⟩
      exact Eq.rec (motive:=fun y _ => ∀ hy,result y hy) (fun _=>out) eq hU
  · obtain ⟨Y⟩ := S ⟨active,fun h=>List.not_mem_nil (h ▸ (show x∈spreadLabels Z A from spread))⟩
    obtain ⟨j,eq⟩ := List.get_of_mem spread
    change (spreadLabels Z A).get j=A.U.get i at eq
    have jU : (spreadLabels Z A).get j∈A.U := eq.symm ▸ hU
    obtain ⟨Q,_,heads,old,vis⟩ := SpreadPanel.native_selected_input Z A
      Y.program Y.actual.panel Y.actual.layers Y.program.positive Y.actual.cut j jU
    have out : ∃ Q : NativeSelectedInput (m:=A.U.length)
        (A.M.original ((spreadLabels Z A).get j) jU) Z.hostGraph,
        (∀ u∈Q.earlier.tips,Q.earlier.paidAt.image u∈Z.exceptionPassive) ∧
        (∀ u∈Q.date.donors,Q.core.image u∈Z.restLabels) ∧ Q.date.VisibleAux (AuxiliaryJ+3) := ⟨Q,heads,old,Q.date.visible_aux_mono vis (by decide +kernel)⟩
    exact Eq.rec (motive:=fun y _ => ∀ hy,result y hy) (fun _=>out) eq hU
  · obtain ⟨Q,h,d,v⟩ := assisted_native_selected Z A B assist hU
    exact ⟨Q,h,d,Q.date.visible_aux_mono v (by decide +kernel)⟩

/-- Use the already obtained spread receipt in the active case. The
single dependent function is evaluated with proof-irrelevant evidence
of the one same active branch. It cannot choose per-guest panels. -/
noncomputable def native_selected_family
    (actualSpread : (p≤20*(spreadLabels Z A).length ∧ (spreadLabels Z A)≠[])→Z.SelectedPaidSpread A) :
    Z.SelectedInputFamily A where
  row := fun i=>Classical.choose (native_selected_row Z A B (fun h=>⟨actualSpread h⟩) i)
  heavy := fun i=>Classical.choose (A.classes (A.U.get i) (List.get_mem _ _))
  exactClass := fun i u h=>Classical.choose_spec (A.classes (A.U.get i) (List.get_mem _ _)) u
    ((Classical.choose (native_selected_row Z A B (fun h=>⟨actualSpread h⟩) i)).source h)
  passiveHeads := fun i=>(Classical.choose_spec (native_selected_row Z A B (fun h=>⟨actualSpread h⟩) i)).1
  donorAncestors := fun i=>(Classical.choose_spec (native_selected_row Z A B (fun h=>⟨actualSpread h⟩) i)).2.1
  visibleAux := fun i=>(Classical.choose_spec (native_selected_row Z A B (fun h=>⟨actualSpread h⟩) i)).2.2

end BHPT.SmallCore.Regular.Layout
