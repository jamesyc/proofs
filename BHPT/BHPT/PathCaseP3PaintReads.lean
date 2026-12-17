module
public import BHPT.PathCaseP3PaintTape
public import BHPT.AtomBulkFinishColumn

@[expose] public section

/-! Each P3 cohort uses the same standard verified one-wire column
through all three stages. Only the early address set is augmented;
later reads are gated by a literal value already in the outer tape. -/
namespace BHPT.PathCase.RawThin
open BHPT.AtomPrep BHPT.AtomPrep.PinMerge BHPT.Coins BHPT.Nibble
variable {v g c : Nat}

structure P3Read (v g c : Nat) where
  column : BulkColumn v g c
  wire : Fin column.count→BulkWire v g c
  singleton : ∀ i,column.wires i=[wire i]
  markers : Fin column.count→List (RawAddress v g×Bool)

namespace P3Read
variable (X : P3Read v g c) (P : BulkPaint v g c)

private theorem fold_single {α : Type} [DecidableEq α]
    (signal : BulkWire v g c→ReadTerm α)
    (unit : ∀ w ω,0≤(signal w).eval ω ∧ (signal w).eval ω≤1)
    (i) (ω : α→Bool) :
    (X.column.event signal unit i).eval ω=X.column.coeff i*(signal (X.wire i)).eval ω := by
  change X.column.coeff i*productValue ((X.column.wires i).map signal) ω=_
  simp only [X.singleton,productValue,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]

theorem early_box (i) (ω : NativePort v g→Bool) :
    Box ((X.column.event (BulkWire.early P) (BulkWire.early_unit P) i).eval ω) X.column.cap := by
  rw [X.fold_single]
  have h := BulkWire.early_unit P (X.wire i) ω
  have b : Box ((BulkWire.early P (X.wire i)).eval ω) 1 := ⟨Rat.le_trans (by decide) h.1,h.2⟩
  simpa only [Rat.mul_one] using (X.column.small i).mul b

def early :=
  (List.finRange X.column.count).map (fun i=>
    markRead (X.column.event (BulkWire.early P) (BulkWire.early_unit P) i) (X.markers i) (X.early_box P i))

noncomputable def middle (d : Nat) (ω : Address v g→Bool) :=
  (List.finRange X.column.count).map fun i=>
    (X.column.event (BulkWire.middle P d (realKeep ω))
      (BulkWire.middle_unit P d (realKeep ω)) i).frozenMark (!(paidMarks X.markers ω i))

noncomputable def late (d : Nat) (ω : Address v g→Bool)
    (w : PlanAddress (bulkPlanSize P (realKeep ω))→Bool) :=
  (List.finRange X.column.count).map fun i=>
    (X.column.event (BulkWire.late P d (realKeep ω) w)
      (BulkWire.late_unit P d (realKeep ω) w) i).frozenMark (!(paidMarks X.markers ω i))

theorem early_score (ω : Address v g→Bool) :
    scoreOf (X.early P) ω=
      p3Signal (List.finRange X.column.count) (paidMarks X.markers ω)
        X.column.coeff X.wire (BulkWire.early P) (realKeep ω) := by
  unfold early scoreOf p3Signal
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def,markRead,paidMarks,fold_single]
  rfl

theorem middle_score (d : Nat) (ω : Address v g→Bool) (w : PlanAddress (bulkPlanSize P (realKeep ω))→Bool) :
    scoreOf (X.middle P d ω) w=
      p3Signal (List.finRange X.column.count) (paidMarks X.markers ω)
        X.column.coeff X.wire (BulkWire.middle P d (realKeep ω)) w := by
  unfold middle scoreOf p3Signal
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  cases h : paidMarks X.markers ω i <;> simp [RangedRead.frozenMark,h,fold_single]

theorem late_score (d : Nat) (ω : Address v g→Bool)
    (w : PlanAddress (bulkPlanSize P (realKeep ω))→Bool) (t : BulkTape v g c) :
    scoreOf (X.late P d ω w) t=
      p3Signal (List.finRange X.column.count) (paidMarks X.markers ω)
        X.column.coeff X.wire (BulkWire.late P d (realKeep ω) w) t := by
  unfold late scoreOf p3Signal
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  cases h : paidMarks X.markers ω i <;> simp [RangedRead.frozenMark,h,fold_single]

theorem middle_budget (d : Nat) (ω : Address v g→Bool) (Q : Nat) :
    VerifiedReadBudget (planAddresses (bulkPlanSize P (realKeep ω)) P.rounds) (X.middle P d ω) Q ↔
    VerifiedReadBudget (planAddresses (bulkPlanSize P (realKeep ω)) P.rounds)
      (X.column.middle P d (realKeep ω)) Q := by
  simp only [VerifiedReadBudget,middle,frozen_mark_width,frozen_mark_total,BulkColumn.middle,BulkColumn.row]

theorem late_budget (d : Nat) (ω : Address v g→Bool)
    (w : PlanAddress (bulkPlanSize P (realKeep ω))→Bool) (Q : Nat) :
    VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g)) (X.late P d ω w) Q ↔
    VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g))
      (X.column.late P d (realKeep ω) w) Q := by
  simp only [VerifiedReadBudget,late,frozen_mark_width,frozen_mark_total,BulkColumn.late,BulkColumn.row]

end P3Read
end BHPT.PathCase.RawThin
