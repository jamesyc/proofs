module
public import BHPT.SmallCoreAssistedNativePeelInput
public import BHPT.SmallCoreAssistedRows

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem native_passive_clique_rows : Nonempty (PassiveRows (cliqueZone Z.exceptionPassive) p) := by
  let P := Z.exceptionPassive
  let H := cliqueZone P
  have pLen : P.length=p := by simp [P,exceptionPassive]
  have nd : P.Nodup := (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).2.1
  show Nonempty (PassiveRows H p)
  by_cases zero : p=0
  · have e : H.edges=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      have pn : P=[] := List.length_eq_zero_iff.mp (pLen.trans zero)
      have h := (clique_iff_onPanel.mp hz).1
      simp [pn] at h
    let R : Fin p→List (Edge (m+1+p)) := fun _ => []
    exact ⟨⟨⟨R,by simp [R,SlotJoin.physicalMatching],by simp [R],by simp [R,e],by simp [R]⟩,
      by simp [R],fun k => False.elim (by omega)⟩⟩
  · let A : AssistedPayments (cliqueZone (P++[])) (P++[]) ([] : List (Fin (m+1+p))).length
        (P++[]).length := AssistedPayments.start _ _ _
    have eq : A.residual=H := by
      change debitForest (cliqueZone (P++[])) []=cliqueZone P
      rw [List.append_nil]
      unfold debitForest
      congr 1
      change ((cliqueZone P).edges.filter (fun _ => true))=(cliqueZone P).edges
      exact List.filter_eq_self.mpr (by simp)
    have g : Nonempty (PassiveRows A.residual P.length) :=
      small_assisted_rows P [] (by simpa only [List.append_nil] using nd) (by omega) (by simp) A
    simpa only [pLen,eq] using g

/-- When the maximal peel clears the exceptional labels, there is no
large-constant requirement: the actual K_P is available in the same
host, and can be colored directly. This includes p=0 and empty rows. -/
theorem native_rows_peeled_all {E : List (Edge (m+1+p))}
    (fresh : ∀ e∈Z.internalDebits++E,¬onPanel Z.exceptionPassive e) :
    ∃ H : Graph (m+1+p),Nonempty (PassiveRows H p) ∧
      H.edges⊆(debitForest Z.hostGraph (Z.internalDebits++E)).edges ∧
      (∀ e∈H.edges,e.low∈Z.exceptionalLabels ∧ e.high∈Z.exceptionalLabels) := by
  let P := Z.exceptionPassive
  let H := cliqueZone P
  have row : Nonempty (PassiveRows H p) := Z.native_passive_clique_rows
  refine ⟨H,row,?_,?_⟩
  · intro e he
    exact mem_debitForest.mpr ⟨Edge.mem_complete _,fun h => fresh e h (clique_iff_onPanel.mp he)⟩
  · intro e h
    have b := clique_iff_onPanel.mp h
    exact ⟨List.mem_append_right _ b.1,List.mem_append_right _ b.2⟩

end BHPT.SmallCore.Regular.Layout
