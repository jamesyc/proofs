module
public import BHPT.SmallCoreAssistedSmallConcrete

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem SmallPanelReceipt.original_panel {C : List (Fin (m+1+p))} {b K : Nat}
    (A : Z.SmallPanelReceipt C b K) :
    ∀ e,e∈(debitForest (cliqueZone Z.exceptionAndPassive) A.E).edges↔e∈A.H.edges := by
  intro e
  have names : ∀ h : e∈(cliqueZone Z.exceptionAndPassive).edges,e∉Z.internalDebits := by
    intro h old
    have on := clique_iff_onPanel.mp h
    have key : Orientation.name (e.low,e.high)∈Z.internalDebits.map Subtype.val := by
      have l : e.low.val≤e.high.val := Nat.le_of_lt e.property
      rw [Orientation.name,ite_eq_left l]
      exact List.mem_map.mpr ⟨e,old,rfl⟩
    exact Z.exceptional_no_internal (show e.high∈Z.exceptionalLabels from on.2)
      (Z.hit_internal_name key)
  rw [←A.panelExact]
  change e∈(debitForest (cliqueZone Z.exceptionAndPassive) A.E).edges ↔
    e∈(debitForest (cliqueZone Z.exceptionAndPassive) (Z.internalDebits++A.E)).edges
  rw [mem_debitForest,mem_debitForest,List.mem_append]
  exact ⟨fun h => ⟨h.1,fun c => c.elim (names h.1) h.2⟩,fun h =>
    ⟨h.1,fun c => h.2 (.inr c)⟩⟩

end BHPT.SmallCore.Regular.Layout
