module
public import BHPT.TerminalOrdinaryMaskObstruction
public import BHPT.TerminalScaffoldPalette

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble PinColor Binary AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {L : Fin g→Nat} (B : BulkBoard R v c)

theorem scaffold_erase_bound (A : U.Scaffold v)
    (palette : B.sparse=A.scaffoldPalette) (roster : B.bank.roster=A.hub)
    (cost : D.Costed w v L) (within : ∀ i,(F i).order≤v) (y : Fin v) :
    B.degreeErase y ≤ (((A.bound.fixedDegree+1)^B.reach+A.columnCap:Nat):Rat)*
      (3*(v:Rat)*B.amp) := by
  apply Rat.le_trans (B.blocked_degree_bill cost y within)
  apply Rat.mul_le_mul_of_nonneg_right _
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤3) Rat.natCast_nonneg)
      (Rat.le_trans (by decide : (0:Rat)≤1) B.window.constant))
  apply Rat.natCast_le_natCast.mpr
  unfold blockedDegreeGuests degreeKeep
  rw [palette,roster]
  exact A.scaffold_common_column B.reach y

/-- In actual per-host degree units the old-scaffold and reverse ball
erasures cost at most v/W once v exceeds this explicit local order. -/
theorem scaffold_erase_scaled (A : U.Scaffold v)
    (palette : B.sparse=A.scaffoldPalette) (roster : B.bank.roster=A.hub)
    (cost : D.Costed w v L) (within : ∀ i,(F i).order≤v) (y : Fin v)
    (W M : Nat) (W0 : 0<W) (amp : B.amp≤(M:Rat))
    (size : 3*W*M*((A.bound.fixedDegree+1)^B.reach+A.columnCap)≤v) :
    B.degreeErase y/(v:Rat)≤(v:Rat)/(W:Rat) := by
  let C := (A.bound.fixedDegree+1)^B.reach+A.columnCap
  have er := B.scaffold_erase_bound A palette roster cost within y
  change B.degreeErase y≤(C:Rat)*(3*(v:Rat)*B.amp) at er
  have vp := Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt)
  have wp := Rat.natCast_pos.mpr W0
  have h := Rat.mul_le_mul_of_nonneg_left amp
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=C)) (Rat.mul_nonneg (by decide : (0:Rat)≤3) (Rat.le_of_lt vp)))
  have lim := Rat.natCast_le_natCast.mpr size
  change ((3*W*M*C:Nat):Rat)≤(v:Rat) at lim
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at lim
  have lim' := Rat.mul_le_mul_of_nonneg_right lim (Rat.le_of_lt vp)
  apply Rat.le_of_mul_le_mul_right _ vp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt vp)]
  apply Rat.le_of_mul_le_mul_right _ wp
  have cancel := Rat.div_mul_cancel (a:=(v:Rat)) (Rat.ne_of_gt wp)
  have eq : (v:Rat)/(W:Rat)*(v:Rat)*(W:Rat)=(v:Rat)*(v:Rat) := by grind
  rw [eq]
  have u := Rat.le_trans er (show (C:Rat)*(3*(v:Rat)*B.amp)≤(C:Rat)*(3*(v:Rat)*(M:Rat)) from by grind)
  have f := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt wp)
  grind
end BHPT.AtomPrep.PinMerge.BulkBoard
