module
public import BHPT.PathCaseABoardSignedPressure
public import BHPT.PathCaseADegreeSpurQuote

@[expose] public section

/-! A single signed budget per slot and per physical edge, both on
the canonical marked P3 catalogue. The raw color, mask and kernel
cannot be replaced by a subsequent favorable sample. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition

variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat}
variable (B : BulkBoard R v c) (M : B.Changes)

noncomputable def pathSlotBase (i : Fin g) (y : Fin v) :=
  ((D.atGuest i).map fun a=>((List.finRange (B.job a).free).map fun x=>B.pathOldAsk a x y).sum).sum

noncomputable def pathSlotChange (i : Fin g) (y : Fin v) :=
  ((D.atGuest i).map fun a=>((List.finRange (B.job a).free).map
    fun x=>if (M a).marked x.val then B.pathMarkGate a y-B.pathOldAsk a x y else 0).sum).sum

theorem path_slot_rejoin (loose : ∀ a,(B.cell a).Loose (M a)) (i : Fin g) (y : Fin v) :
    B.pathSlotQuote M i y=B.pathSlotBase i y+B.pathSlotChange M i y := by
  unfold pathSlotQuote pathSlotBase pathSlotChange
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  cases h : (M a).marked x.val
  · rw [B.quote_unmarked M a x y h]
    simp only [Bool.false_eq_true,ite_false,Rat.add_zero]
  · rw [B.quote_marked M loose a x y h]
    simp only [ite_true]
    grind

noncomputable def pathSlotDebit (i : Fin g) (y : Fin v) :=
  B.pathSlotChange M i y+B.pathRoleError*B.pathSlotWidth i

noncomputable def pathPhysicalBase (f : Edge v) :=
  B.balance f (fun i=>B.pathInBase i f.low f.high+B.pathInBase i f.high f.low)

noncomputable def pathPhysicalDebit (f : Edge v) :=
  ((List.finRange g).map fun i=>B.pathInChange M i f.low f.high+B.pathInChange M i f.high f.low+
      2*B.pathRoleError*B.pathInWidth i).sum

theorem path_pressure_from_signed_stock (live : B.Current M)
    (loose : ∀ a,(B.cell a).Loose (M a)) (cost : D.Costed w v limit) (v0 : 0<v)
    (slots : ∀ i y,B.pathSlotBase i y+B.pathSlotDebit M i y≤(v:Rat))
    (edges : ∀ f,B.pathPhysicalBase f+B.pathPhysicalDebit M f≤(v:Rat)^2) :
    (∀ i y,B.occupation M i y≤1) ∧ (∀ f,B.wholeAt M f≤1) := by
  constructor
  · intro i y
    have q := (B.path_slot_quote M live i y).2
    rw [B.path_slot_rejoin M loose i y] at q
    have h := slots i y
    unfold pathSlotDebit at h
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr v0)
    rw [Rat.mul_comm _ (v:Rat),Rat.one_mul]
    grind
  intro f
  have q := B.path_signed_physical_load M live cost f
  apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n:=2) (Rat.natCast_pos.mpr v0))
  rw [Rat.mul_comm (B.wholeAt M f),Rat.one_mul]
  exact Rat.le_trans q (edges f)

end BHPT.AtomPrep.PinMerge.BulkBoard
