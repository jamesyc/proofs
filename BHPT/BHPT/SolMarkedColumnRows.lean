module
public import BHPT.SolMarkedRowSampler

@[expose] public section

/-! Add a protection gate to a budgeted native paint column. The
new read is live only on the outer tape; later rows reuse the
fixed bit and hence keep exactly their original read budgets. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor Binary
variable {v g c : Nat}

structure ProtectedBulkColumn (v g c : Nat) where
  column : BulkColumn v g c
  mark : Fin column.count→NativePort v g
  fan : ∀ x : NativePort v g,
    ((List.finRange column.count).filter fun i=>decide (x=mark i)).length≤column.arity

namespace ProtectedBulkColumn
variable (C : ProtectedBulkColumn v g c) (P : BulkPaint v g c)

private theorem event_box {α : Type} [DecidableEq α]
    (signal : BulkWire v g c→ReadTerm α)
    (unit : ∀ w a,0≤(signal w).eval a ∧ (signal w).eval a≤1)
    (i : Fin C.column.count) (ω : α→Bool) :
    Box ((C.column.event signal unit i).eval ω) (C.column.event signal unit i).width := by
  have prod (L : List (BulkWire v g c)) :
      Box (productValue (L.map signal) ω) 1 := by
    induction L with
    | nil => change Box (1:Rat) 1; exact ⟨by decide,by decide⟩
    | cons x L ih =>
      have h := unit x ω
      have z : Box ((signal x).eval ω) 1 := ⟨Rat.le_trans (by decide) h.1,h.2⟩
      simpa only [productValue,List.map_cons,List.prod_cons,Rat.mul_one] using z.mul ih
  simpa only [BulkColumn.event,Rat.mul_one] using (C.column.small i).mul (prod (C.column.wires i))

def outerBase (i : Fin C.column.count) :=
  C.column.event (BulkWire.early P) (BulkWire.early_unit P) i

theorem outerBox (i : Fin C.column.count) (k : BulkKeep v g) :
    Box ((C.outerBase P i).eval k) (C.outerBase P i).width :=
  C.event_box (BulkWire.early P) (BulkWire.early_unit P) i k

def outer : List (RangedRead (NativePort v g)) :=
  (List.finRange C.column.count).map fun i => (C.outerBase P i).liveMark (C.mark i) (C.outerBox P i)

noncomputable def middle (d : Nat) (k : BulkKeep v g) :=
  (List.finRange C.column.count).map fun i =>
    (C.column.event (BulkWire.middle P d k) (BulkWire.middle_unit P d k) i).frozenMark (k (C.mark i))

noncomputable def late (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) :=
  (List.finRange C.column.count).map fun i =>
    (C.column.event (BulkWire.late P d k ω) (BulkWire.late_unit P d k ω) i).frozenMark (k (C.mark i))

noncomputable def tapeRows : ExtraTapeRows v g c :=
  ⟨C.outer,C.middle,C.late⟩

theorem outer_width (x : NativePort v g) :
    addressWidth (C.outer P) x≤addressWidth (C.column.early P) x+(C.column.arity:Rat)*C.column.cap := by
  letI : BEq (NativePort v g) := instBEqOfDecidableEq
  unfold outer
  rw [live_mark_width_exact]
  apply Rat.add_le_add_left.mpr
  have res := rat_sum_map_le (List.finRange C.column.count)
    (fun i => if x=C.mark i ∧ x∉(C.outerBase P i).addresses then (C.outerBase P i).width else 0)
    (fun i => if x=C.mark i then C.column.cap else 0) (by
      intro i _
      by_cases h : x=C.mark i
      · simp only [h,true_and,ite_true]
        split
        · exact Rat.le_refl
        · exact C.column.cap0
      · simp [h])
  have filt := sum_filter_as_ite (List.finRange C.column.count) (fun i =>decide (x=C.mark i))
    (fun _ => C.column.cap)
  simp only [decide_eq_true_eq] at filt
  rw [←filt,rat_sum_const] at res
  exact Rat.le_trans res (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (C.fan x)) C.column.cap0)

theorem outer_total :
    rangeTotal (allNativePorts v g) (C.outer P)≤
      rangeTotal (allNativePorts v g) (C.column.early P)+(C.column.count:Rat)*C.column.cap := by
  letI : BEq (NativePort v g) := instBEqOfDecidableEq
  unfold outer
  rw [live_mark_total_exact (allNativePorts v g) (addresses_nodup ..)]
  apply Rat.add_le_add_left.mpr
  have b := rat_sum_map_le (List.finRange C.column.count)
    (fun i=> if C.mark i∈allNativePorts v g ∧ C.mark i∉(C.outerBase P i).addresses
      then (C.outerBase P i).width else 0) (fun _ => C.column.cap) (by
    intro i _
    split
    · exact Rat.le_refl
    · exact C.column.cap0)
  rwa [rat_sum_const,List.length_finRange] at b

theorem middle_fit (d : Nat) (k : BulkKeep v g) (Q : Nat)
    (fit : VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds) (C.column.middle P d k) Q) :
    VerifiedReadBudget (planAddresses (bulkPlanSize P k) P.rounds) (C.middle P d k) Q := by
  simpa only [middle,BulkColumn.middle,BulkColumn.row,VerifiedReadBudget, frozen_mark_total,frozen_mark_width] using fit

theorem late_fit (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) (Q : Nat)
    (fit : VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g)) (C.column.late P d k ω) Q) :
    VerifiedReadBudget (colorTapeAddresses P.stock (allNativePorts v g)) (C.late P d k ω) Q := by
  simpa only [late,BulkColumn.late,BulkColumn.row,VerifiedReadBudget,frozen_mark_total,frozen_mark_width] using fit

end ProtectedBulkColumn
end BHPT.AtomPrep.PinMerge
