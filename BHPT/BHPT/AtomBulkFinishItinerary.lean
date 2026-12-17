module
public import BHPT.AtomBulkFinishPrefix
public import BHPT.AtomDecompWguest

@[expose] public section

/-! # Actual squared source-width ledger

A scheduled occurrence is paid exactly once to its original source,
including in a trimmed guest.  This comparison does not assume the
paid schedule is in a predetermined order within different guests.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

open FamilyAnchorState FamilyAnchorState.NativeAnchorRun
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}


namespace BulkPulse
variable {unit base budget : Nat} {Wgt : SourceWeight F}

theorem total_paid (L : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (hit : L.Reaches Z tr) (Wgt : SourceWeight F) :
    A.cur.measuredWeight Wgt (List.finRange v)+(scheduledWeights D Wgt W).sum=
      Z.cur.measuredWeight Wgt (List.finRange v) := by
  induction L generalizing tr with
  | finish Q _ =>
    cases tr with
    | nil => rw [show Z=Q from hit];rfl
    | cons _ _ => exact False.elim hit
  | draw Q i W hk row next ih =>
    cases tr with
    | nil => exact False.elim hit
    | cons u t =>
      obtain ⟨pos,rest⟩ := hit
      let paid := (row.paid u pos).val
      have now := ih u pos (Q.cur.todo_balance_step good i bal paid) rest
      have step := Q.cur.weight_advance good i paid Wgt (List.finRange v)
      change (Q.next good i row u pos).cur.measuredWeight _ _=_ at step
      rw [step,ite_eq_left (List.mem_finRange _)] at now
      rw [Q.cur.scheduled_weights_step Wgt i W bal hk,List.sum_cons,←Nat.add_assoc]
      exact now

theorem scheduled_total (L : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (dom : D.Recrop U) (Wgt : SourceWeight F) :
    (scheduledWeights D Wgt W).sum≤U.mass Wgt := by
  obtain ⟨Z,tr,hit,_⟩ := L.positive_actual (fun _ _ => 1)
    (by rw [L.mean_one];decide)
  have paid := total_paid L bal hit Wgt
  have done := (hit.length_done L).2
  have eq : Z.cur.measuredWeight Wgt (List.finRange v) = U.mass Wgt := by
    apply congrArg Series
    funext i
    simp only [measuredRow,Z.cur.full_placed done i,dom.anchors,List.mem_finRange,ite_true]
  rw [eq] at paid
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq paid)

theorem anchor_price (dom : D.Recrop U)
    (fit : U.RowPrice Wgt v unit base budget) (j : Fin g) {k : Nat}
    (h : k<(D j).newOrder.length) :
    Wgt j ((D j).current k h)*v.log2^3≤base*unit := by
  apply fit.peak
  rw [←dom.anchors]
  exact List.mem_append_right _ (List.getElem_mem h)

theorem charged_step (dom : D.Recrop U)
    (fit : U.RowPrice Wgt v unit base budget)
    (Q : NativeAnchorState D v O E) (j : Fin g) :
    nextSourcePrice Wgt Q j*v.log2^3≤base*unit := by
  unfold nextSourcePrice
  split
  · exact anchor_price dom fit j _
  · simp

theorem each_price (dom : D.Recrop U)
    (fit : U.RowPrice Wgt v unit base budget)
    (W : List (Fin g)) :
    ∀ b∈scheduledWeights D Wgt W,b*v.log2^3≤base*unit := by
  induction W with
  | nil => intro _ a; exact False.elim (List.not_mem_nil a)
  | cons j W ih =>
    rw [scheduledWeights]
    intro b h
    rcases List.mem_cons.mp h with rfl|h
    · split
      · exact anchor_price dom fit j _
      · simp
    · exact ih _ h

def levy (base budget : Nat) (C : Rat) :=
  (base:Rat)*C+(base:Rat)*C+((base:Rat)*C)*((budget:Rat)*C)

theorem levy0 (base budget : Nat) {C : Rat} (c0 : 0≤C) : 0≤levy base budget C :=
  have b0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=base)) c0
  Rat.add_nonneg (Rat.add_nonneg b0 b0) (Rat.mul_nonneg b0 (Rat.mul_nonneg Rat.natCast_nonneg c0))

theorem peak_price (dom : D.Recrop U) (fit : U.RowPrice Wgt v unit base budget)
    {C : Rat} (c0 : 0≤C) (lv : 0<v.log2)
    (Q : NativeAnchorState D v O E) (j : Fin g) :
    C/(unit:Rat)*(nextSourcePrice Wgt Q j:Rat)+C/(unit:Rat)*(nextSourcePrice Wgt Q j:Rat) ≤
    levy base budget C/(v.log2:Rat)^3 := by
  have pay := AtomDecomposition.divide_price fit.unit_pos (charged_step dom fit Q j) c0
  rw [Rat.natCast_pow] at pay
  have d : 0<(v.log2:Rat)^3 := Rat.pow_pos (Rat.natCast_pos.mpr lv)
  apply Rat.le_of_mul_le_mul_right _ d
  rw [Rat.div_mul_cancel (Rat.ne_of_gt d)]
  have slack := Rat.mul_nonneg (Rat.mul_nonneg (Rat.natCast_nonneg (a:=base)) c0)
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=budget)) c0)
  unfold levy
  grind

theorem square_price (L : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (dom : D.Recrop U) (fit : U.RowPrice Wgt v unit base budget)
    {C : Rat} (c0 : 0≤C) (lv : 0<v.log2) :
    ((scheduledWeights D Wgt W).map (fun b : Nat =>
      (C/(unit:Rat)*(b:Rat))*(C/(unit:Rat)*(b:Rat)))).sum ≤
      levy base budget C/(v.log2:Rat)^3 := by
  let R := scheduledWeights D Wgt W
  let x : Nat→Rat := fun b => C/(unit:Rat)*(b:Rat)
  let d := (v.log2:Rat)^3
  have d0 : 0<d := Rat.pow_pos (Rat.natCast_pos.mpr lv)
  have b0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=base)) c0
  have x0 (b) : 0≤x b := Rat.mul_nonneg (AtomDecomposition.ratio_nonneg c0 fit.unit_pos) Rat.natCast_nonneg
  have s : (R.map x).sum≤(budget:Rat)*C := by
    have b := AtomDecomposition.divide_price fit.unit_pos
      (show R.sum*1≤budget*unit by rw [Nat.mul_one]; exact Nat.le_trans (scheduled_total L bal dom Wgt) fit.sum) c0
    unfold x
    rw [rat_sum_map_scale,←PinColor.cast_sum_nat,Rat.mul_comm]
    simpa only [Rat.natCast_ofNat,Rat.mul_one] using b
  have k := rat_sum_map_le R (fun b => d*(x b*x b)) (fun b => ((base:Rat)*C)*x b)
    (fun b m => by
      have y := AtomDecomposition.divide_price fit.unit_pos (each_price dom fit W b m) c0
      rw [Rat.natCast_pow] at y
      rw [←Rat.mul_assoc]
      apply Rat.mul_le_mul_of_nonneg_right _ (x0 b)
      unfold x d
      rw [Rat.mul_comm, Rat.mul_comm (C/(unit:Rat))]
      exact y)
  rw [rat_sum_map_scale,rat_sum_map_scale R x] at k
  apply Rat.le_of_mul_le_mul_right _ d0
  rw [Rat.div_mul_cancel (Rat.ne_of_gt d0),Rat.mul_comm]
  exact Rat.le_trans k (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left s b0)
    (by unfold levy; grind))

end BulkPulse
end BHPT.AtomPrep.PinMerge
