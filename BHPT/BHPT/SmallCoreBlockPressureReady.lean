module
public import BHPT.SmallCoreBlockPressureApply

@[expose] public section

/-! Explicit conversion of the side cut into the physical sample's
integer floor. The ceil is on the offered-count budget, not on any
tree order or degree mean. -/
namespace BHPT.SmallCore.BlockEligibility.PaperPressure

def sampleDenom (σ : Rat) (q : Nat) : Nat := (((99:Rat)/100*σ*(q:Rat)).ceil).toNat

theorem sample_denom_true (σ : Rat) (σ0 : 0<σ) (q : Nat) :
    (99:Rat)/100*σ*(q:Rat)≤(sampleDenom σ q:Rat) := by
  let x := (99:Rat)/100*σ*(q:Rat)
  have x0 : 0≤x := Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt σ0)) Rat.natCast_nonneg
  have up := Rat.le_ceil (x:=x)
  have int0 : 0≤x.ceil := Rat.intCast_nonneg.mp (Rat.le_trans x0 up)
  have e : (sampleDenom σ q:Rat)=(x.ceil:Rat) := by
    change (x.ceil.toNat:Rat)=(x.ceil:Rat)
    rw [←Rat.intCast_natCast,Int.toNat_of_nonneg int0]
  rw [e]
  exact up

theorem sample_denom_fits (σ : Rat) (q m : Nat) (enough : (99:Rat)/100*σ*(q:Rat)≤(m:Rat)) :
    sampleDenom σ q≤m := by
  let x := (99:Rat)/100*σ*(q:Rat)
  have cut : x.ceil≤(m:Int) := (Rat.ceil_le_iff).mpr (by simpa only [Rat.intCast_natCast] using enough)
  change x.ceil.toNat≤m
  omega

theorem sample_denom_positive (σ : Rat) (σ0 : 0<σ) (q : Nat) (q0 : 0<q) :
    0<sampleDenom σ q := by
  apply Rat.natCast_pos.mp
  have lower : (0:Rat)<(99:Rat)/100*σ*(q:Rat) :=
    Rat.mul_pos (Rat.mul_pos (by decide +kernel) σ0) (Rat.natCast_pos.mpr q0)
  have upper := sample_denom_true σ σ0 q
  grind

theorem sample_small_cut_floor (σ : Rat) (σ0 : (1:Rat)/1000≤σ) (b q : Nat)
    (cell : b≤22*q) :
    (b:Rat)≤23000*(sampleDenom σ q:Rat) := by
  have q0 : (0:Rat)≤(q:Rat) := Rat.natCast_nonneg
  have e := Rat.natCast_le_natCast.mpr cell
  push_cast at e
  have bigger := Rat.mul_le_mul_of_nonneg_right σ0 q0
  have σp : 0<σ := by grind
  have r := sample_denom_true σ σp q
  have lr := Rat.mul_le_mul_of_nonneg_left r (by decide : (0:Rat)≤23000)
  grind

theorem nat_div_le_rational (a c : Nat) (c0 : 0<c) : (a/c:Nat)≤(a:Rat)/(c:Rat) := by
  have w : ((a/c:Nat):Rat)*(c:Rat)≤(a:Rat) := by
    rw [←Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr (Nat.div_mul_le_self _ _)
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr c0)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr c0))]
  exact w

theorem sampled_offer_floor {F : Family b} (S : State F) (i : Fin b) (u : Fin (F i).order)
    (mode : Mode b) (base extra : List (Fin b)) (R q : Nat) (rLarge : 1000000≤R)
    (σ : Rat) (σ0 : (1:Rat)/1000≤σ)
    (baseFloor : (199:Rat)/200*σ*(q:Rat)≤(base.length:Rat))
    (extraCost : (extra.length:Rat)≤(1:Rat)/250*σ*(q:Rat))
    (ordinary : base.length≤(S.offered i u mode base extra).length+q/(1000*R^40)+extra.length) :
    sampleDenom σ q≤(S.offered i u mode base extra).length := by
  apply sample_denom_fits
  have charge := Rat.natCast_le_natCast.mpr ordinary
  push_cast at charge
  let D := 1000*R^40
  have Dpos : 0<D := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have standard := nat_div_le_rational q D Dpos
  have Rpow : 1000≤R^40 := Nat.le_trans (by omega : 1000≤R)
    (by have h := Nat.pow_le_pow_right (show 1≤R by omega) (show 1≤40 by decide)
        simpa only [Nat.pow_one] using h)
  have cap : 1000000≤D := by
    have h := Nat.mul_le_mul_left 1000 Rpow
    exact h
  have den : (1000000:Rat)≤(D:Rat) := Rat.natCast_le_natCast.mpr cap
  have q0 : (0:Rat)≤(q:Rat) := Rat.natCast_nonneg
  have clear : ((q:Rat)/(D:Rat))*(D:Rat)=(q:Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr Dpos))
  have fee : (q:Rat)/(D:Rat)≤(1:Rat)/1000*σ*(q:Rat) := by
    have coeff : (0:Rat)≤(1:Rat)/1000*σ*(q:Rat) := Rat.mul_nonneg
      (Rat.mul_nonneg (by decide +kernel) (by grind : 0≤σ)) q0
    have lower := Rat.mul_le_mul_of_nonneg_left den coeff
    have tiny := Rat.mul_le_mul_of_nonneg_right σ0 q0
    apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr Dpos)
    rw [clear]
    grind
  change ((q/(1000*R^40):Nat):Rat)≤_ at standard
  have lost := Rat.le_trans standard fee
  grind

end BHPT.SmallCore.BlockEligibility.PaperPressure
