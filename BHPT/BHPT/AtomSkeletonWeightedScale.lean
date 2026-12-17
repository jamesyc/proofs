module
public import BHPT.AtomSkeletonWeighted

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g b : Nat}

/-- Explicit order for the auxiliary weighted skeleton stage.
The actual cap can be much smaller than v for low total marks. -/
def skeletonWeightOrder (b E : Nat) : Nat := 4*(b+1)*(E+1)

def skeletonWeightRoom (v b E : Nat) : Nat := v/skeletonWeightOrder b E

def skeletonWeightCap (v b E total : Nat) : Nat := total/skeletonWeightRoom v b E+1

theorem skeleton_weight_order_positive (b E : Nat) : 0<skeletonWeightOrder b E := by
  unfold skeletonWeightOrder
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)

theorem skeleton_weight_room_positive (v b E : Nat) (large : skeletonWeightOrder b E≤v) :
    0<skeletonWeightRoom v b E :=
  Nat.div_pos large (skeleton_weight_order_positive b E)

theorem skeleton_weight_room_tax (v b E total : Nat) (large : skeletonWeightOrder b E≤v) :
    total≤skeletonWeightRoom v b E*skeletonWeightCap v b E total := by
  let t := skeletonWeightRoom v b E
  have t0 := skeleton_weight_room_positive v b E large
  have e := Nat.mod_add_div total t
  have z := Nat.mod_lt total t0
  change total%t+t*(total/t)=total at e
  change total%t<t at z
  change total≤t*(total/t+1)
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem skeleton_weight_room_dense (v b E : Nat) (large : skeletonWeightOrder b E≤v) :
    v≤2*skeletonWeightOrder b E*skeletonWeightRoom v b E := by
  let C := skeletonWeightOrder b E
  let Y := skeletonWeightRoom v b E
  have C0 : 0<C := skeleton_weight_order_positive b E
  have hi := Nat.mod_lt v C0
  have e := Nat.mod_add_div v C
  have Y0 : 0<Y := skeleton_weight_room_positive v b E large
  have u := Nat.mul_le_mul_left C (show 1≤Y by omega)
  change C*1≤C*Y at u
  rw [Nat.mul_one] at u
  change _+C*Y=v at e
  change v≤2*C*Y
  rw [Nat.mul_assoc,Nat.two_mul]
  omega

theorem skeleton_weight_cap_upper (v b E total : Nat) (large : skeletonWeightOrder b E≤v)
    (t : Rat) (mass : (total:Rat)≤t*(v:Rat)^2) :
    (skeletonWeightCap v b E total:Rat)≤2*(skeletonWeightOrder b E:Rat)*t*(v:Rat)+1 := by
  let C := skeletonWeightOrder b E
  let Y := skeletonWeightRoom v b E
  let d := total/Y
  have wd := skeleton_weight_room_dense v b E large
  have v0 : 0<v := Nat.lt_of_lt_of_le (skeleton_weight_order_positive b E) large
  have V0 := Rat.natCast_pos.mpr v0
  have j := Nat.div_mul_le_self total Y
  have u : d*v≤2*C*total := by
    have a := Nat.mul_le_mul_left d wd
    have z := Nat.mul_le_mul_left (2*C) j
    change d*v≤_
    exact Nat.le_trans (by simpa [d,Y,C,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using a) z
  have e := Rat.natCast_le_natCast.mpr u
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at e
  have m := Rat.mul_le_mul_of_nonneg_left mass
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) (Rat.natCast_nonneg (a:=C)))
  have j : (d:Rat)*(v:Rat)≤2*(C:Rat)*t*(v:Rat)*(v:Rat) := by
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at m
    exact Rat.le_trans e (by grind)
  have k := Rat.mul_le_mul_of_nonneg_right j (Rat.le_of_lt (Rat.inv_pos.mpr V0))
  have r := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt V0)
  rw [Rat.mul_assoc (d:Rat) (v:Rat) ((v:Rat)⁻¹),r,Rat.mul_one,
    Rat.mul_assoc (2*(C:Rat)*t*(v:Rat)) (v:Rat) ((v:Rat)⁻¹),r,Rat.mul_one] at k
  change ((d+1:Nat):Rat)≤_
  rw [Rat.natCast_add]
  exact rat_add_le k Rat.le_refl

theorem skeleton_weight_ban_room (v b E : Nat) (large : skeletonWeightOrder b E≤v)
    (env : Rat) (_e0 : 0≤env) (eE : env≤(E:Rat)) :
    (Series (fun _ : Fin b => skeletonWeightRoom v b E):Rat)*(2*env/(v:Rat))<1 := by
  let C := skeletonWeightOrder b E
  let Y := skeletonWeightRoom v b E
  have v0 : 0<v := Nat.lt_of_lt_of_le (skeleton_weight_order_positive b E) large
  have V0 := Rat.natCast_pos.mpr v0
  have a := Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self v C)
  change ((Y*C:Nat):Rat)≤(v:Rat) at a
  rw [Rat.natCast_mul] at a
  have le : (b:Rat)*(E:Rat)≤((b:Rat)+1)*((E:Rat)+1) := by
    have u := Nat.mul_le_mul (show b≤b+1 by omega) (show E≤E+1 by omega)
    simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr u
  have Ceq : (C:Rat)=4*((b:Rat)+1)*((E:Rat)+1) := by
    simp only [C,skeletonWeightOrder,Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  have bE := Rat.mul_le_mul_of_nonneg_left eE (Rat.natCast_nonneg (a:=b))
  have ec : 4*((b:Rat)*env)≤(C:Rat) := by
    have x := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans bE le) (by decide : (0:Rat)≤4)
    rw [Ceq]
    grind
  have mult := Rat.mul_le_mul_of_nonneg_left ec (Rat.natCast_nonneg (a:=Y))
  have z := Rat.le_trans mult a
  have s := Rat.mul_le_mul_of_nonneg_right z (Rat.le_of_lt (Rat.inv_pos.mpr V0))
  rw [Rat.mul_inv_cancel _ (Rat.ne_of_gt V0)] at s
  rw [Orientation.series_map,DegreeLedger.sum_map_const,List.length_finRange,Nat.mul_comm,Rat.natCast_mul]
  change ((b:Rat)*(Y:Rat))*(2*env/(v:Rat))<1
  simp only [Rat.div_def] at *
  grind

/-- Deterministic realization at one natural-number stage cutoff,
retaining the original positive skeleton law and proving actual
load caps from measured finite source totals. -/
def SkeletonPlan.weighted {H : List (HubPlacement v g)} {W : List (SkeletonBill g b)}
    (P : SkeletonPlan H (W.map SkeletonBill.guest)) (E : Nat) (env : P.env≤(E:Rat))
    (large : skeletonWeightOrder b E≤v)
    (Wmax : Fin b→Nat) (step : ∀ a∈W,∀ r,a.weight r≤Wmax r) :
    SkeletonWeightedPlan (H:=H) (v:=v) W where
  base := P
  cap r := skeletonWeightCap v b E (totalBills W r)
  width := Wmax
  room _ := skeletonWeightRoom v b E
  positive _ := Nat.succ_pos _
  width_ok := step
  total_ok r := skeleton_weight_room_tax v b E (totalBills W r) large
  sparse := skeleton_weight_ban_room v b E large P.env P.env_nonneg env

end BHPT.AtomPrep.PinMerge
