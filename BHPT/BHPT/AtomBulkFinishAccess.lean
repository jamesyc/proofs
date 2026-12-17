module
public import BHPT.AtomBulkFinishCensus

@[expose] public section

/-! # The forecasts are for the matching that actually runs

No auxiliary template or arbitrary stochastic link is permitted to
witness the selected-slot or retained-endpoint cost. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

def marks (m : BulkMark B.job) : B.Field Rat := fun a x => indicator (m a x)

theorem unit_coeffs (q : B.Field Rat) (ok : ∀ a x,0≤q a x ∧ q a x≤1) :
    B.coefficients q := by
  intro a x
  have u : (1:Rat)≤((B.job a).siteWeight x:Rat) := by
    have n : 1≤(B.job a).siteWeight x := Nat.le_add_right _ _
    simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr n
  obtain ⟨p,r⟩ := ok a x
  exact ⟨by grind,by grind⟩

theorem marked_coeffs (m : BulkMark B.job) : B.coefficients (B.marks m) :=
  B.unit_coeffs _ fun a x => by unfold marks indicator; split <;> decide

theorem plain_coeffs : B.coefficients (fun _ _ => 1) :=
  B.unit_coeffs _ fun _ _ => by decide

theorem all_total (i : Fin g) (q : B.Field Rat) :
    B.total i q = ((List.finRange D.jobs.length).map fun a =>
      ((List.finRange (B.job a).free).map fun x => if (B.job a).guest=i then q a x else 0).sum).sum := by
  classical
  rw [total,AtomDecomposition.atGuest,vertices,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  simp only [decide_eq_true_eq]
  by_cases h : D.here i a
  · have k : (B.job a).guest=i := h
    simp only [h,k,ite_true]
  have k : (B.job a).guest≠i := h
  simp only [h,k,ite_false,rat_sum_const,Rat.mul_zero]

theorem marked_slot (i : Fin g) (y : Fin v) (m : BulkMark B.job) :
    B.actual i y (B.marks m) = B.program.observed B.status B.tape (markedSlot m i y) := by
  rw [actual,B.all_total,B.program.marked_ledger]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  by_cases h : (B.job a).guest=i
  · unfold marks indicator
    cases hm : m a x <;> simp only [h,true_and,ite_true,ite_false,Bool.false_eq_true,
      Rat.zero_mul,Rat.one_mul]
  simp only [h,false_and,ite_false]

theorem ordinary_slot (i : Fin g) (y : Fin v) :
    B.actual i y (fun _ _ => 1) =
      rowStock (initial (atomChoiceHypergraph (B.program.live B.status B.tape)))
        (freeSlotToken D.jobs.length i y) (B.program.normalized B.status B.tape) := by
  rw [actual,B.all_total,B.program.slot_ledger]
  simp only [Rat.one_mul,BulkMenu.atSlot]

theorem slot_cap (i : Fin g) (y : Fin v)
    (cost : D.Costed w N limit) (within : (F i).order≤N) :
    let T := B.census i y (fun _ _ => 1) B.plain_coeffs
    (v:Rat) * rowStock (initial (atomChoiceHypergraph (B.program.live B.status B.tape)))
        (freeSlotToken D.jobs.length i y) (B.program.normalized B.status B.tape) ≤
      B.slotPrice i y*(B.ideal i y (fun _ _ => 1)+T.delivered) +
      (BulkReport.error B*((3*N:Nat):Rat)+T.surcharge*(R.exceptionCost B.label B.slots B.edges i:Rat)) := by
  rw [←B.ordinary_slot]
  have bound := (B.signed_census i y _ B.plain_coeffs cost within).upper
    (fun _ _ _ => by decide)
  dsimp only
  exact (show ∀ a b p : Rat,a-b≤p→a≤b+p by intros;grind) _ _ _ bound

end BulkBoard
end BHPT.AtomPrep.PinMerge
