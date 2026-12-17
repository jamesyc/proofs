module
public import BHPT.SmallCoreExceptionalHeavyOpening
public import BHPT.SmallCoreSpreadSelectedStock
public import BHPT.SmallCoreSelectedWholeLedger

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
open Assisted DiffuseOwner ExceptionalSelected RegularGreedy ExceptionalSpread SpreadMarch
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
  {n p : Nat} {β : Rat} {qual : Fin (m+1)→Bool}
  (Z : Layout G F D n Paper.R Paper.δ β p qual) (A : Z.NativeAuxTape)
local notation "N" => (m+1+p)
local notation "K" => A.U.length
local notation "dc" => (List.length (spreadLabels Z A))

/-- Any exact prefix of this form keeps the actual selected clique:
the old payment leaves it intact, the cut has a passive endpoint,
and every new core debit hits the donor bank. -/
theorem selected_after (P : Z.NamedSelectedPrefix A) :
    (cliqueZone A.U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++P.after)).edges := by
  intro e em
  have on := clique_iff_onPanel.mp em
  have u : e.low∈Z.exceptionalLabels := List.mem_append_left _ (A.peel.remain on.1)
  have v : e.high∈Z.exceptionalLabels := List.mem_append_left _ (A.peel.remain on.2)
  have fresh := mem_debitForest.mp (A.selectedFresh em)
  refine mem_debitForest.mpr ⟨fresh.1,fun pay=>?_⟩
  have occurs := (P.afterSplit.append_left Z.internalDebits).mem_iff.mp pay
  rcases List.mem_append.mp occurs with base|be
  · exact fresh.2 (List.mem_append_left _ base)
  rcases List.mem_append.mp be with left|core
  · rcases List.mem_append.mp left with old|cut
    · exact fresh.2 (List.mem_append_right _ old)
    have ePanel : onPanel Z.exceptionAndPassive e := ⟨u,v⟩
    obtain ⟨x,xp,ex⟩ := ((P.cutExact e ePanel).mp cut).2
    have xx : x∈A.U := ex.elim (fun h=>h ▸ on.1) (fun h=>h ▸ on.2)
    exact (List.nodup_append.mp (List.nodup_append.mp Z.exception_separate).1).2.2
      x (A.peel.remain xx) x xp rfl
  · exact (P.coreTouchesW e core).elim
      (fun h=>(List.nodup_append.mp Z.exception_separate).2.2 _ u _ h rfl)
      (fun h=>(List.nodup_append.mp Z.exception_separate).2.2 _ v _ h rfl)

set_option maxHeartbeats 2700000 in
/-- Produce a single mounted incumbent from the original auxiliary run.
If spread is active, its one physically sampled panel supplies the
marking bounds, original frames, and all five measured invoice columns. -/
theorem true_opening_from_native {B : Z.AuxPrefixBook A.M A.pre A.peelPaid} {k : Nat}
    (I : Z.SpreadStart A B k) :
    ∃ P : Z.NamedSelectedPrefix A, ∃ (M : DonorMeters N) (D C₀ : List (Fin N×Nat)) (d : Nat),
      TrueOpeningQuotes Z A P M D C₀ k d ∧ d≤K ∧
      (cliqueZone A.U).edges⊆(debitForest Z.hostGraph (Z.internalDebits++P.after)).edges := by
  by_cases go : p≤20*dc ∧ spreadLabels Z A≠[]
  · obtain ⟨S,thin,r,O,cols⟩ := I.active_entry Z A B go.1 go.2
    let Y := fun _ : p≤20*dc ∧ spreadLabels Z A≠[] =>
      (⟨S,k,B.tips,O⟩ : Z.SelectedPaidSpread A)
    obtain ⟨P,eq⟩ := Z.named_selected_prefix_measured A B I.shape Y
      (fun _ j=>(cols j).2)
    rw [paid_quotes,dite_eq_left go] at eq
    have hi := List.perm_append_comm.trans eq.incidences.symm
    have hs := List.perm_append_comm.trans eq.selected.symm
    have hd := List.perm_append_comm.trans eq.degrees.symm
    have ht := List.perm_append_comm.trans eq.tips.symm
    exact ⟨P,_,_,_,dc,P.opening_with_spread Z A I S thin r O go.1 hi hs hd ht,
      Nat.le_trans (Nat.le_add_right _ _) (ActiveSpread.together Z A go.1),P.selected_after Z A⟩
  · let Y := fun h : p≤20*dc ∧ spreadLabels Z A≠[] =>
      (False.elim (go h) : Z.SelectedPaidSpread A)
    obtain ⟨P,eq⟩ := Z.named_selected_prefix_measured A B I.shape Y
      (fun h _=>(go h).elim)
    rw [paid_quotes,dite_eq_right go,InstalledQuote.nil_right] at eq
    exact ⟨P,B.donors,B.degrees,B.tips,0,
      P.opening_without_spread Z A I eq.incidences.symm eq.selected.symm eq.degrees.symm eq.tips.symm,
      Nat.zero_le _,P.selected_after Z A⟩
end BHPT.SmallCore.Regular.Layout.NamedSelectedPrefix
