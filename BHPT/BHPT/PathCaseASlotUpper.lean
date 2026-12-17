module
public import BHPT.PathCaseABoardSlotPressure
public import BHPT.AtomBulkFinishReceipt

@[expose] public section

/-! A P3 row budget uses the settled unmarked conditional census
and the exact count of uniformly redrawn marked leaves. Upper
capacity need not pay any lower omission error or independence of
neighboring marked leaves. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition PinColor

variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat}
variable (B : BulkBoard R v c) (M : B.Changes)

def ordinaryCoefficient : B.Field Rat := fun a x=>if (M a).marked x.val then 0 else 1

def spurSlotCoefficient : B.Field Rat := fun a x=>if (M a).marked x.val then 1 else 0

theorem ordinary_coefficient_range (a : Fin D.jobs.length) (x : B.Idx a) :
    0≤B.ordinaryCoefficient M a x ∧ B.ordinaryCoefficient M a x≤1 := by
  unfold ordinaryCoefficient
  split <;> decide

theorem ordinary_coefficient_good : B.coefficients (B.ordinaryCoefficient M) :=
  B.unit_coeffs _ (B.ordinary_coefficient_range M)

noncomputable def pathIdealRow (i : Fin g) (y : Fin v) :=
  B.ideal i y (B.ordinaryCoefficient M)+B.total i (B.spurSlotCoefficient M)

private theorem prices_le {A : Type} (L : List A) (f g : A→Rat)
    (h : ∀ a∈L,f a≤g a) : (L.map f).sum≤(L.map g).sum := by
  induction L with
  | nil => exact Rat.le_refl
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons]
    exact sum_le (h a (List.mem_cons_self ..)) (ih (fun x m=>h x (List.mem_cons_of_mem _ m)))

private theorem total_mono (i : Fin g) (f q : B.Field Rat)
    (paid : ∀ a∈D.atGuest i,∀ x,f a x≤q a x) : B.total i f≤B.total i q :=
  prices_le _ _ _ fun a ha=>prices_le _ _ _ fun x _=>paid a ha x

private theorem slot_factor_pos (i : Fin g) (y : Fin v)
    (pos : 0<B.paint.density (guestSlotPort i y,B.ink.ordinarySlot)) :
    0≤slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y := by
  unfold slotFactor rawFactor
  rw [Rat.div_def]
  exact Rat.mul_nonneg (finite_color_term_unit _ _ _ _).1
    (Rat.le_of_lt (Rat.inv_pos.mpr pos))

private theorem path_quote_cell (a : Fin D.jobs.length) (x : B.Idx a) (y : Fin v) :
    Box ((v:Rat)*(B.program.menu a).role B.status B.tape x y-B.pathOldAsk a x y) B.pathRoleError := by
  obtain ⟨len,one⟩ := single_size (B.job a).free x.val y x.isLt
  have h := (B.cell a).price_old B.window (B.admitted a)
    B.rate (single (B.job a).free x.val y) len (by rw [one]; exact (by decide : 1≤3))
  rw [one,List.length_singleton,Rat.pow_one] at h
  exact h

private theorem path_quote_upper (loose : ∀ a,(B.cell a).Loose (M a))
    (i : Fin g) (y : Fin v) (slot0 : 0≤slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y) :
    B.pathSlotQuote M i y≤(v:Rat)*B.actual i y (B.ordinaryCoefficient M)+
      slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y*B.total i (B.spurSlotCoefficient M)+
      B.pathRoleError*B.pathSlotWidth i := by
  let S := slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y
  let q : B.Field Rat := fun a x=>B.ordinaryCoefficient M a x*(B.program.menu a).role B.status B.tape x y
  let Z : B.Field Rat := fun a x=>S*B.spurSlotCoefficient M a x
  have point (a : Fin D.jobs.length) (ha : a∈D.atGuest i) (x : B.Idx a) :
      B.pathAsk M a x y≤(v:Rat)*q a x+Z a x+B.pathRoleError := by
    have e0 : 0≤B.pathRoleError := B.window.err0
    by_cases h : (M a).marked x.val=true
    · rw [B.quote_marked M loose a x y h]
      have g : (B.job a).guest=i := B.here ha
      have b : B.pathMarkGate a y≤S := by
        unfold pathMarkGate
        rw [g]
        split <;> first | exact Rat.le_refl | exact slot0
      dsimp [q,Z,ordinaryCoefficient,spurSlotCoefficient]
      simp only [h,ite_true,Rat.zero_mul,Rat.mul_zero,Rat.mul_one,Rat.zero_add]
      grind
    · rw [B.quote_unmarked M a x y (Bool.eq_false_iff.mpr h)]
      have b := (B.path_quote_cell a x y).1
      dsimp [q,Z,ordinaryCoefficient,spurSlotCoefficient]
      simp only [h]
      grind
  have t := B.total_mono i (fun a x=>B.pathAsk M a x y)
    (fun a x=>(v:Rat)*q a x+Z a x+B.pathRoleError) point
  change B.pathSlotQuote M i y≤_ at t
  rw [B.add,B.add,B.scalar,B.scalar] at t
  have fee : B.total i (fun _ _=>B.pathRoleError)=B.pathRoleError*B.pathSlotWidth i := by
    unfold total pathSlotWidth
    simp only [rat_sum_const,List.length_finRange]
    rw [←rat_sum_map_scale]
    exact congrArg List.sum (List.map_congr_left (fun a _=>Rat.mul_comm _ _))
  rw [fee] at t
  exact t

theorem path_slot_paid_signed (loose : ∀ a,(B.cell a).Loose (M a))
    (early : B.Earlier) (cost : D.Costed w v limit) (i : Fin g) (y : Fin v)
    (within : (F i).order≤v) (e : Rat)
    (pos : 0<B.paint.density (guestSlotPort i y,B.ink.ordinarySlot))
    (book : (B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)).Banked e) :
    B.pathSlotBase i y+B.pathSlotDebit M i y-
      slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y*B.pathIdealRow M i y≤
      B.debit (B.census i y (B.ordinaryCoefficient M) (B.ordinary_coefficient_good M)) e+
        2*B.pathRoleError*B.pathSlotWidth i := by
  let S := slotFactor B.paint B.status B.tape B.ink.ordinarySlot i y
  let q := B.ordinaryCoefficient M
  have S0 : 0≤S := B.slot_factor_pos i y pos
  have A := B.path_quote_upper M loose i y S0
  have O := (B.slot_bill early cost within y q (B.ordinary_coefficient_good M) book).upper
    (fun a _ x=>(B.ordinary_coefficient_range M a x).1)
  have price : B.slotPrice i y≤S := by
    unfold slotPrice
    split <;> first | exact Rat.le_refl | exact S0
  have ide : 0≤B.ideal i y q := by
    unfold ideal total
    apply Nibble.sum_nonneg
    intro a _
    apply Nibble.sum_nonneg
    intro x _
    exact Rat.mul_nonneg (B.ordinary_coefficient_range M a x).1
      (Rat.le_of_lt (((B.cell a).source.orient _).first_pos y))
  have P := Rat.mul_le_mul_of_nonneg_right price ide
  have same := B.path_slot_rejoin M loose i y
  change _≤B.debit (B.census i y q (B.ordinary_coefficient_good M)) e at O
  unfold pathSlotDebit pathIdealRow
  change _-_ * (B.ideal i y q + B.total i (B.spurSlotCoefficient M))≤_
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
