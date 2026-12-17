module
public import BHPT.PathCaseAPaintP3
public import BHPT.PathCaseP2ColumnLoss
public import BHPT.TerminalNativePinBudget
public import BHPT.TerminalOrdinaryScaffold

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (B : BulkBoard R v c) (M : B.Changes)

theorem path_plain_debit_eq (i : Fin g) (y : Fin v) (e : Rat) :
    B.debit (B.census i y (B.plainPathDegree M) (B.plain_path_coeffs M)) e =
      B.debit (B.census i y _ B.plain_coeffs) e := rfl

theorem paid_marked_total_cap (cost : D.Costed w v limit)
    (within : ∀ i,(F i).order≤v) (i : Fin g) :
    0≤B.markedNominal M i ∧ B.markedNominal M i≤3*(v:Rat) := by
  have h := B.volume_cap cost (within i)
    (fun a x=>if B.tagged M a x then 1 else 0)
    (fun a x=>by unfold AtomTemplate.siteWeight; split <;> omega)
  have z : B.markedNominal M i=(B.volume i (fun a x=>if B.tagged M a x then 1 else 0):Rat) := by
    unfold markedNominal volume total
    simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def,indicator]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    split <;> rfl
  rw [z]
  refine ⟨Rat.natCast_nonneg,?_⟩
  simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr h

theorem marked_omitted_le_nominal (i : Fin g) (y : Fin v) :
    0≤B.markedOmitted M i y ∧ B.markedOmitted M i y≤B.markedNominal M i := by
  constructor
  · rw [B.omitted_nat_eq]
    exact Rat.natCast_nonneg
  · rw [B.marked_tally M i y]
    have q : 0≤B.markedAllowed M i y := by
      unfold markedAllowed total
      refine sum_nonneg _ _ (fun a _=>sum_nonneg _ _ (fun x _=>?_))
      change 0≤indicator (B.passed M a x y)
      unfold indicator
      split <;> decide
    grind

theorem marked_all_omission_cost (early : B.Earlier) (cost : D.Costed w v limit)
    (within : ∀ i,(F i).order≤v) (dom : D.Recrop U) (A : U.Scaffold v)
    (palette : B.sparse=A.scaffoldPalette) (roster : B.bank.roster=A.hub)
    {cap : Nat} (capture : U.SmallCapture B.radius cap B.label) (thin : B.Sparse)
    (y : Fin v) :
    ((List.finRange g).map (fun i=>B.markedOmitted M i y)).sum≤
       (3*cap:Nat)+(3*(v:Rat))*(((A.bound.fixedDegree+1)^B.reach+A.columnCap:Nat):Rat) := by
  classical
  let I := (List.finRange g).filter (fun i=>decide (B.degreeKeep y i))
  let I' := B.blockedDegreeGuests y
  have h := B.marked_omission_columns M early cost dom capture thin I
    ((List.nodup_finRange _).filter _) y (fun i m=>of_decide_eq_true (List.mem_filter.mp m).2)
  have cast := Rat.natCast_le_natCast.mpr h
  rw [PinColor.cast_sum_nat,List.map_map] at cast
  have left : (I.map (fun i=>B.markedOmitted M i y)).sum≤(3*cap:Nat) := by
    simpa only [Function.comp_def,B.omitted_nat_eq] using cast
  have right : (I'.map (fun i=>B.markedOmitted M i y)).sum≤
      (3*(v:Rat))*(((A.bound.fixedDegree+1)^B.reach+A.columnCap:Nat):Rat) := by
    have j := rat_sum_map_le I' (fun i=>B.markedOmitted M i y) (fun _=>3*(v:Rat))
      (fun i _=>Rat.le_trans (B.marked_omitted_le_nominal M i y).2
        (B.paid_marked_total_cap M cost within i).2)
    rw [rat_sum_const,Rat.mul_comm (I'.length:Rat)] at j
    apply Rat.le_trans j
    apply Rat.mul_le_mul_of_nonneg_left _
      (Rat.mul_nonneg (by decide : (0:Rat)≤3) Rat.natCast_nonneg)
    apply Rat.natCast_le_natCast.mpr
    unfold I' blockedDegreeGuests degreeKeep
    rw [palette,roster]
    exact A.scaffold_common_column B.reach y
  apply Rat.le_trans _ (rat_add_le left right)
  suffices eq : ((List.finRange g).map (fun i=>B.markedOmitted M i y)).sum =
      (I.map (fun i=>B.markedOmitted M i y)).sum+(I'.map (fun i=>B.markedOmitted M i y)).sum by
    rw [eq]
    exact Rat.le_refl
  unfold I I' blockedDegreeGuests
  rw [sum_filter_as_ite,sum_filter_as_ite,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases h : B.degreeKeep y i <;> simp [h,Rat.zero_add,Rat.add_zero]

theorem spur_slot_abs_cap (y : Fin v) (i : Fin g) (s : Rat) (sp : 0<s)
    (floor : s≤B.paint.density (guestSlotPort i y,B.ink.ordinarySlot)) :
    (B.spurSlotPrice i y).abs≤s⁻¹ := by
  let d := B.paint.density (guestSlotPort i y,B.ink.ordinarySlot)
  have dp : 0<d := by change s≤d at floor;grind
  have unit := finite_color_term_unit B.paint.stock B.status (guestSlotPort i y,B.ink.ordinarySlot) B.tape
  let val := BulkSlice.BulkPaintRead B.status B.tape B.paint (guestSlotPort i y,B.ink.ordinarySlot)
  change 0≤val ∧ val≤1 at unit
  change (val/d).abs≤s⁻¹
  have nv : 0≤val/d := Rat.mul_nonneg unit.1 (Rat.le_of_lt (Rat.inv_pos.mpr dp))
  rw [Rat.abs_of_nonneg nv]
  apply Rat.le_of_mul_le_mul_right _ dp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)]
  have e := Rat.mul_le_mul_of_nonneg_left floor (Rat.le_of_lt (Rat.inv_pos.mpr sp))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt sp)] at e
  exact Rat.le_trans unit.2 e

theorem path_two_part_fee_global (early : B.Earlier) (cost : D.Costed w v limit)
    (within : ∀ i,(F i).order≤v) (dom : D.Recrop U) (A : U.Scaffold v)
    (palette : B.sparse=A.scaffoldPalette) (roster : B.bank.roster=A.hub)
    {cap : Nat} (capture : U.SmallCapture B.radius cap B.label) (thin : B.Sparse)
    (y : Fin v) (e d s : Rat) (sp : 0<s)
    (floor : ∀ i,s≤B.paint.density (guestSlotPort i y,B.ink.ordinarySlot))
    (role0 : 0≤B.pathRoleError)
    (plain : ∀ i,B.debit (B.census i y _ B.plain_coeffs) e≤d) :
    B.pathTwoPartFee M e y≤
      (g:Rat)*d + (B.floor⁻¹*(B.floor⁻¹*B.amp))*(2*cap:Nat) +
      B.pathRoleError*((g:Rat)*(3*(v:Rat))) +
      s⁻¹*((3*cap:Nat)+(3*(v:Rat))*(((A.bound.fixedDegree+1)^B.reach+A.columnCap:Nat):Rat)) := by
  let T := B.floor⁻¹*(B.floor⁻¹*B.amp)
  have eT (i) : (B.census i y (B.plainPathDegree M) (B.plain_path_coeffs M)).ticket=T := by
    simp [T,BulkReport.ticket,BulkReport.peak,census,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  have nonnegT : 0≤T := by
    unfold T
    have b := Rat.le_of_lt (Rat.inv_pos.mpr B.bank.positive)
    exact Rat.mul_nonneg b (Rat.mul_nonneg b (Rat.le_trans (by decide) B.window.constant))
  have loss := Rat.natCast_le_natCast.mpr (B.loss_column thin cost dom capture y)
  have loss' := Rat.mul_le_mul_of_nonneg_left loss nonnegT
  rw [PinColor.cast_sum_nat,List.map_map,←rat_sum_map_scale] at loss'
  have nom := rat_sum_map_le (List.finRange g) (fun i=>B.pathRoleError*B.markedNominal M i)
    (fun _=>B.pathRoleError*(3*(v:Rat))) (fun i _=>Rat.mul_le_mul_of_nonneg_left
      (B.paid_marked_total_cap M cost within i).2 role0)
  rw [rat_sum_const,List.length_finRange] at nom
  have om := rat_sum_map_le (List.finRange g)
    (fun i=>(B.spurSlotPrice i y).abs*B.markedOmitted M i y)
    (fun i=>s⁻¹*B.markedOmitted M i y) (fun i _=>Rat.mul_le_mul_of_nonneg_right
      (B.spur_slot_abs_cap y i s sp (floor i)) (B.marked_omitted_le_nominal M i y).1)
  rw [rat_sum_map_scale] at om
  have om' := Rat.le_trans om (Rat.mul_le_mul_of_nonneg_left
    (B.marked_all_omission_cost M early cost within dom A palette roster capture thin y)
    (Rat.le_of_lt (Rat.inv_pos.mpr sp)))
  have base := rat_sum_map_le (List.finRange g)
    (fun i=>B.debit (B.census i y (B.plainPathDegree M) (B.plain_path_coeffs M)) e)
    (fun _=>d) (fun i _=>by rw [B.path_plain_debit_eq M]; exact plain i)
  rw [rat_sum_const,List.length_finRange] at base
  simp only [pathTwoPartFee,eT,rat_sum_map_add]
  simp only [Function.comp_def] at loss'
  grind only

end BHPT.AtomPrep.PinMerge.BulkBoard
