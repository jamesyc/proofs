module
public import BHPT.SmallCoreSelectedNativeReplay
public import BHPT.SmallCoreAssistedClosedFrames
public import BHPT.SmallCoreExceptionalActualTape
public import BHPT.SmallCoreExceptionalFrameCharges

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted ExceptionalSelected MultiLeaf ClosedTransfers
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)
  (U : List (Fin (m+1+p)))

local notation "Guests" => (fun i : Fin (List.length U) => Z.exceptionalFamily (List.get U i))

/-- Name every finished row by its original exceptional address, not
by a newly chosen local enumeration. -/
noncomputable def selectedDates (P : Frames Guests Z.hostGraph) : List (OriginalFrame Z.exceptionalFamily) :=
  (List.finRange U.length).map (fun i => ⟨U.get i,P i⟩)

theorem selected_dates_ids (P : Frames Guests Z.hostGraph) :
    (Z.selectedDates U P).map Sigma.fst=U := by
  rw [selectedDates,List.map_map]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_finRange,Function.comp_def,List.get_eq_getElem,Fin.val_cast]

theorem selected_dates_bill (P : Frames Guests Z.hostGraph) :
    (Z.selectedDates U P).flatMap bill =
      (List.finRange U.length).flatMap (fun i => (P i).placed.payment (fun _=>true)) := by
  rw [selectedDates,List.flatMap_map]
  rfl

theorem selected_dates_scope (P : Frames Guests Z.hostGraph) (V : List (Fin (m+1+p)))
    (sites : ∀ i u,u∈(P i).live→(P i).placed.image u∈V) :
    ∀ t∈Z.selectedDates U P,t.2.frameSite V := by
  intro t tm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp tm
  exact sites i

local notation "Palette" => ((Z.exceptionPassive++U)++Z.restLabels)

/-- Final selected phase with the exact post-peel roster and chronological
old bill. Its new native chronology and its original date list are
immediately usable by the common debris march. -/
theorem pay_named_selected {H : Graph (m+1+p)}
    {Q : Frames (fun i : Fin U.length => Z.exceptionalFamily (U.get i)) H}
    {S : SelectedSites Q U.get} {cell : Fin U.length→Fin 3}
    {li : ∀ ⦃a b⦄,U.get a=U.get b→a=b}
    {E peeled : List (Edge (m+1+p))}
    (P : S.PaidFrames cell (debitForest Z.hostGraph (Z.internalDebits++E)) li)
    (run : Z.EarlyRun Z.hostGraph Z.internalDebits E)
    (billed : E.Perm (peeled++(List.finRange U.length).flatMap
      (fun i => (Q i).placed.payment (fun _=>true))))
    (remain : U⊆Z.exceptionActive)
    (placed : ∀ i u,u∈(Q i).live→(Q i).placed.image u∈Palette) :
    ∃ next : List (Edge (m+1+p)),Nonempty (Z.EarlyRun Z.hostGraph Z.internalDebits next) ∧
      next.Perm (E++P.paid) ∧
      next.Perm (peeled++(Z.selectedDates U P.next).flatMap bill) ∧
      (∀ e,e∈P.paid↔onPanel U e) ∧
      (Z.selectedDates U P.next).map Sigma.fst=U ∧
      (∀ t∈Z.selectedDates U P.next,t.2.frameSite Palette) := by
  have pU : ∀ y,y∈(List.finRange U.length).map U.get ↔ y∈U := by
    intro y
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact List.get_mem _ _
    · intro h
      obtain ⟨i,rfl⟩ := List.get_of_mem h
      exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have eligible : Palette⊆Z.outerLabels := by
    intro y h
    rcases List.mem_append.mp h with a|b
    · exact List.mem_append_left _ ((List.mem_append.mp a).elim (List.mem_append_right _)
        (fun c => List.mem_append_left _ (remain c)))
    · exact List.mem_append_right _ b
  have uP : U⊆Palette := fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  have old (i) : (Q i).placed.payment (fun _=>true)⊆Z.internalDebits++E := by
    intro e em
    exact List.mem_append_right _ (billed.mem_iff.mpr (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,em⟩)))
  obtain ⟨next,nextRun,step⟩ := Z.pay_selected_frames P run old
    (fun i u h=>eligible (placed i u h)) (fun i=>eligible (uP (List.get_mem _ i)))
  have cut (e) : e∈P.paid↔onPanel U e := P.paid_panel S U pU e
  have fsc := Z.selected_frames_scope P U pU Palette uP placed
  refine ⟨next,nextRun,step,?_,cut,Z.selected_dates_ids U P.next,Z.selected_dates_scope U P.next _ fsc⟩
  have exactFrames := P.global_invoice.append_left peeled
  rw [Z.selected_dates_bill U P.next]
  exact step.trans ((billed.append_right _).trans
    (by simpa only [List.append_assoc,SelectedSites.PaidFrames.paid] using exactFrames))

end BHPT.SmallCore.Regular.Layout
