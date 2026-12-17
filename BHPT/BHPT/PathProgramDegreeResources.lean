module
public import BHPT.PathProgramScreenProduct
public import BHPT.PathProgramSourceStop

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary FamilyAnchorState NativeAnchorRun SmallMenu

theorem path_degree_row_absorb {v width : Nat} {τ C : Rat}
    (v0 : 0<v) (τ0 : 0≤τ) (C1 : 1≤C) (rate : (width:Rat)/(v:Rat)≤τ) :
    (width:Rat)*C^4≤τ*Price.rowSlope C*(v:Rat) := by
  have n0 := Rat.natCast_pos.mpr v0
  have C0 : 0≤C := Rat.le_trans (by decide) C1
  have pow0 := Rat.pow_nonneg (n:=4) C0
  have q := Rat.mul_le_mul_of_nonneg_right rate (Rat.le_of_lt n0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt n0)] at q
  have deg := Rat.mul_le_mul_of_nonneg_right C1 pow0
  rw [Rat.one_mul,Rat.mul_comm C,←Rat.pow_succ] at deg
  have c1 : C^4≤Price.rowSlope C := by
    unfold Price.rowSlope
    have p := Rat.pow_nonneg (n:=5) C0
    grind only
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right q pow0)
    (by rw [show τ*Price.rowSlope C*(v:Rat)=(τ*(v:Rat))*Price.rowSlope C by grind only]
        exact Rat.mul_le_mul_of_nonneg_left c1 (Rat.mul_nonneg τ0 (Rat.le_of_lt n0)))

theorem path_degree_screen_radius {D b r col v : Nat} {τ : Rat}
    (fee : (((pathPanel D b r+col):Nat):Rat)≤(v:Rat)*τ) :
    (((D+1)^r+col:Nat):Rat)≤τ*(v:Rat) := by
  have q := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_max_left D b) 1) r
  unfold pathPanel at fee
  rw [Rat.mul_comm τ]
  exact Rat.le_trans (Rat.natCast_le_natCast.mpr (by omega)) fee

theorem path_degree_screen_size {v L E m : Nat} {τ : Rat}
    (fee : (m:Rat)≤τ*(v:Rat)) (tick : ((3*L*E:Nat):Rat)*τ≤1) :
    3*L*E*m≤v := by
  have a := Rat.mul_le_mul_of_nonneg_left fee (Rat.natCast_nonneg (a:=3*L*E))
  have b := Rat.mul_le_mul_of_nonneg_right tick (Rat.natCast_nonneg (a:=v))
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul]
  grind only

end BHPT.AtomPrep.Parity
