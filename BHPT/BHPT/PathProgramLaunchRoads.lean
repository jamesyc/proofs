module
public import BHPT.PathProgramOddCropBuild
public import BHPT.PathProgramBMarket
public import BHPT.PathCaseBFiniteRates
public import BHPT.PathProgramRealB

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG CPanel CPrecharge PinColor PinMerge Coins Nibble RawThin Engine Binary TerminalMoments
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => (hostOrder n)
local notation "V" => (N:Rat)

def pathRoadFloor (U : Orders c d h) := baseSeat U*(pathLower U)^2/2

def pathRoadDen (U : Orders c d h) := natCeil ((pathRoadFloor U)⁻¹)+1

theorem launch_road_floor_pos (U : Orders c d h) : 0<pathRoadFloor U :=
  Rat.mul_pos (Rat.mul_pos (base_seat U) (Rat.pow_pos (n:=2) (path_lower_positive U)))
    (Rat.inv_pos.mpr (by decide +kernel))

theorem launch_road_den_price (U : Orders c d h) : ((pathRoadDen U:Nat):Rat)⁻¹≤pathRoadFloor U := by
  have up := (natCeil_between (pathRoadFloor U)⁻¹
    (Rat.le_of_lt (Rat.inv_pos.mpr (launch_road_floor_pos U)))).1
  have k : (pathRoadFloor U)⁻¹≤(pathRoadDen U:Rat) :=
    Rat.le_trans up (Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _))
  have gt : 0<(pathRoadDen U:Rat) := Rat.natCast_pos.mpr (Nat.succ_pos _)
  apply Rat.le_of_mul_le_mul_right _ gt
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt gt)]
  have h := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt (launch_road_floor_pos U))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt (launch_road_floor_pos U))] at h
  exact h

private theorem two_root_floor {δ d : Rat} (m : 0≤δ) (p : δ≤d) (one : d≤1)
    (j : Nat) (size : j≤2) : δ^2≤d^j := by
  have f := Rat.le_trans p one
  have q : δ^2≤δ := by
    simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul,Rat.mul_one] using
      (Rat.mul_le_mul_of_nonneg_left f m)
  have p0 := Rat.le_trans m p
  have e : j=0∨j=1∨j=2 := by omega
  rcases e with rfl|rfl|rfl
  · simpa only [Rat.pow_zero] using Rat.le_trans q f
  · simpa only [Rat.pow_one] using Rat.le_trans q p
  · simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left p m) (Rat.mul_le_mul_of_nonneg_right p p0)

theorem launch_road_from_market {I : Exterior A.C n} {raw : Fin g→Fin N→Bool}
    {ξ : Rat} {rate : Fin g→Rat}
    (market : RawThin.BMarket I.residual raw A.rows.first A.rows.second A.rows.third (pathRatio U n) rate ξ)
    (density : pathLower U≤pathRatio U n)
    (seat : ∀ i,baseSeat U≤rate i)
    (small : ξ≤pathRoadFloor U*V) :
    ∀ i : Fin g,∀ X : List (Fin N),X.Nodup→X.length≤2→
      N≤pathRoadDen U*(PathMenu.eligible (k:=0) I.residual (fun _=>raw i) 0 X).length := by
  intro i X nd len
  have d0 := Rat.le_of_lt (path_lower_positive U)
  have base0 := Rat.le_of_lt (base_seat U)
  have F := two_root_floor d0 density market.rate.2 _ len
  have F0 := Rat.pow_nonneg d0 (n:=2)
  have p := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left F base0)
    (Rat.mul_le_mul_of_nonneg_right (seat i) (Rat.pow_nonneg market.rate.1))
  have q := Rat.mul_le_mul_of_nonneg_right p (Rat.natCast_nonneg (a:=N))
  have r := (market.guest i X nd (by omega)).down
  have low : pathRoadFloor U*V≤((PathMenu.eligible (k:=0) I.residual (fun _=>raw i) 0 X).length:Rat) := by
    have two : 2*(pathRoadFloor U*V)=(baseSeat U*(pathLower U)^2)*V := by
      unfold pathRoadFloor
      have h := Rat.div_mul_cancel (a:=baseSeat U*(pathLower U)^2) (by decide : (2:Rat)≠0)
      rw [Rat.mul_comm _ (2:Rat)] at h
      rw [←Rat.mul_assoc,h]
    rw [←two] at q
    grind only
  have inv := Rat.mul_le_mul_of_nonneg_right (launch_road_den_price U) (Rat.natCast_nonneg (a:=N))
  rw [Rat.mul_comm _ V] at inv
  exact rate_to_nat_stock N _ _ (Nat.succ_pos _) (Rat.le_trans inv low)

end BHPT.AtomPrep.Parity.PathOpening
