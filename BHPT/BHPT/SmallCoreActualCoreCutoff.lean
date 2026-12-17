module
public import BHPT.SmallCoreActualLargeFinish

@[expose] public section

namespace BHPT.SmallCore.Regular.Paper
open Layout SafePairs SafePairs.Native Assisted DiffuseOwner.SampleSchedule.Plan
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

/-- Both layouts use the same original selected-payment engine. Their
different numerical caps are calculated here from the actual normalized
roster at the named finite order. -/
theorem core_of_selected_finish (n : Nat) (large : jointOrder actualScale≤n)
    (finish : ∀ {g m p : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)}
      {β : Rat} {qual : Fin (m+1)→Bool}, (Z : Layout G F D n R δ β p qual) → Z.FinishSelected) :
    NormalCoreBranch (coreFactor actualScale) n := by
  have u : actualScale≤n := Nat.le_trans (Nat.le_max_left ..) large
  have e : actualScale≤actualScale := Nat.le_refl _
  have order := (joint_order_ok actualScale large).1
  have sz := Nat.le_trans (Nat.le_max_left ..) order
  have profile := rates (joint_density_ok actualScale).1
  have sc := profile.setup sz
  have stock := bounded_core (show 0<R by decide +kernel) (Nat.le_trans (Nat.le_max_right ..) order)
  have big : 2*10^220≤n := Nat.le_trans
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) u
  have farLow : n≤actualFarK n := by
    unfold actualFarK
    have h := Nat.div_le_self n κ
    omega
  have farHigh : actualFarK n≤4*n := Nat.le_trans (Nat.sub_le ..) (by omega)
  apply core_of_large_debris n actualScale actualScale large e u
  · intro g F U light A
    obtain ⟨_,s⟩ := U.ledger.input profile sz
    have beta : farRate≤farRate := Rat.le_refl
    have pass := actual_ledger_margin U A.plan rfl beta e u sc farLow farHigh
    have heights := actual_far_debit big
    intro C S₀ E peel largest early old clear nonempty smaller
    exact A.plan.actual_large_debris (RosterSource.far A.joined) sc (A.joined.accepted s _ U.ledger.original_ids.2 stock)
      beta pass.1 farLow farHigh pass.2.1
      (by simpa only [exceptionActive,List.length_map,actualOldSlack,κ] using pass.2.2.1) pass.2.2.2
      heights.1 heights.2 (actual_far_debris_size A light) (finish A.plan)
      peel largest early old clear nonempty smaller
  · intro g F U A
    obtain ⟨_,s⟩ := U.ledger.input profile sz
    have beta : farRate≤nearRate := by decide +kernel
    have high : n≤4*n := by omega
    have pass := actual_ledger_margin U A.plan rfl beta e u sc (Nat.le_refl _) high
    have heights := actual_near_debit n
    intro C S₀ E peel largest early old clear nonempty smaller
    exact A.plan.actual_large_debris (RosterSource.near A.origins) sc (A.base_accepted s U.ledger.original_ids.2 stock profile.k0)
      beta pass.1 (Nat.le_refl _) high pass.2.1
      (by simpa only [exceptionActive,List.length_map,actualOldSlack,κ] using pass.2.2.1) pass.2.2.2
      heights.1 heights.2 (actual_near_debris_size A s) (finish A.plan)
      peel largest early old clear nonempty smaller

end BHPT.SmallCore.Regular.Paper
