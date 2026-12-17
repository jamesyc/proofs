module
public import BHPT.SmallCoreSampleAdaptive
public import BHPT.SmallCoreOwnerUnion

@[expose] public section

namespace BHPT.SmallCore.SampleFactorial
open SafePairs DiffuseOwner

def density (b h : Nat) : Rat := (h:Rat)/(b:Rat)
def sampleRate (b h : Nat) : Rat :=
  if 1000000*h≤b then 24500*density b h else (53:Rat)/100
def sampleRatio (b h : Nat) : Rat :=
  if 1000000*h≤b then 35000*density b h else (53:Rat)/70
def sampleDegree (h : Nat) : Nat := 256*h

theorem power_product (a z : Rat) (k : Nat) : (a*z)^k=a^k*z^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ,ih]; grind

theorem power_sum (z : Rat) (r t : Nat) : z^(r+t)=z^r*z^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show r+(t+1)=(r+t)+1 by omega,Rat.pow_succ z (r+t),Rat.pow_succ z t,ih]
    grind

theorem density_nonneg (b h : Nat) (b0 : 0<b) : 0≤density b h :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr b0)))

theorem ratio_nonnegative (b h : Nat) (b0 : 0<b) : 0≤sampleRatio b h := by
  unfold sampleRatio
  split
  · exact Rat.mul_nonneg (by decide) (density_nonneg b h b0)
  · decide +kernel

theorem rate_to_ratio (b h : Nat) : sampleRate b h=(7:Rat)/10*sampleRatio b h := by
  unfold sampleRate sampleRatio
  split <;> grind

theorem count_with_density (b h : Nat) (b0 : 0<b) :
    (selectionCount b h:Rat)*(density b h)^h≤(8:Rat)^h := by
  have bPos : (0:Rat)<(b:Rat) := Rat.natCast_pos.mpr b0
  have scaled := Rat.natCast_le_natCast.mpr (explicit_subset_bound b h)
  push_cast at scaled
  have clear := ratio_power_denominator (h:Rat) (b:Rat) (Rat.ne_of_gt bPos) h
  have den : 0<(b:Rat)^h := Rat.pow_pos bPos
  apply Rat.le_of_mul_le_mul_right _ den
  rw [Rat.mul_assoc,show (density b h)^h*(b:Rat)^h=(h:Rat)^h from clear,←power_product]
  exact scaled

theorem small_density (b h : Nat) (b0 : 0<b) (s : 1000000*h≤b) :
    density b h≤(1:Rat)/1000000 := by
  have bPos : (0:Rat)<(b:Rat) := Rat.natCast_pos.mpr b0
  have t := Rat.natCast_le_natCast.mpr s
  push_cast at t
  have e : density b h*(b:Rat)=(h:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt bPos)
  apply Rat.le_of_mul_le_mul_right _ bPos
  rw [e]
  have u := Rat.mul_le_mul_of_nonneg_left t (by decide +kernel : (0:Rat)≤1/1000000)
  grind

theorem large_density (b h : Nat) (b0 : 0<b) (s : ¬1000000*h≤b) :
    (1:Rat)/1000000≤density b h := by
  have bPos : (0:Rat)<(b:Rat) := Rat.natCast_pos.mpr b0
  have t := Rat.natCast_le_natCast.mpr (show b≤1000000*h by omega)
  push_cast at t
  have e : density b h*(b:Rat)=(h:Rat) := Rat.div_mul_cancel (Rat.ne_of_gt bPos)
  apply Rat.le_of_mul_le_mul_right _ bPos
  rw [e]
  have u := Rat.mul_le_mul_of_nonneg_left t (by decide +kernel : (0:Rat)≤1/1000000)
  grind

theorem sample_union_budget (b h : Nat) (b0 : 0<b) :
    (selectionCount b h:Rat)*(selectionCount b h:Rat)*(sampleRatio b h)^sampleDegree h≤((1:Rat)/8)^h := by
  let a := density b h
  let c := (selectionCount b h:Rat)
  have a0 := density_nonneg b h b0
  have cnt : c*a^h≤(8:Rat)^h := count_with_density b h b0
  have c0 : 0≤c := Rat.natCast_nonneg
  unfold sampleRatio sampleDegree
  by_cases s : 1000000*h≤b
  · rw [ite_eq_left s]
    have aa := small_density b h b0 s
    have z0 : 0≤(35000:Rat)*a := Rat.mul_nonneg (by decide) a0
    have z : 35000*a≤(1:Rat)/20 := by
      have u := Rat.mul_le_mul_of_nonneg_left aa (by decide : (0:Rat)≤35000)
      change a≤(1:Rat)/1000000 at aa
      change 35000*a≤_ at u
      exact Rat.le_trans u (by decide +kernel)
    have con := RatBounds.square_mono (Rat.mul_nonneg c0 (Rat.pow_nonneg a0)) cnt
    have cur : (35000*a)^(254*h)≤(((1:Rat)/20)^16)^h := by
      apply Rat.le_trans (rat_pow_mono z0 z _)
      rw [MaskCoins.pow_mul_rat (by decide +kernel : ((1:Rat)/20)≠0)]
      apply rat_pow_mono (Rat.pow_nonneg (by decide +kernel))
      have ok : ((1:Rat)/20)^254≤((1:Rat)/20)^16 := by
        have step : ((1:Rat)/20)^254≤((1:Rat)/20)^16 := by decide +kernel
        exact step
      exact ok
    have split : 256*h=h+h+254*h := by omega
    change c*c*(35000*a)^(256*h)≤_
    rw [split]
    rw [power_sum,power_sum,power_product]
    have L : c*c*(((35000:Rat)^h*a^h)*((35000:Rat)^h*a^h))*
        (35000*a)^(254*h)≤
        ((8:Rat)^h*(8:Rat)^h)*((35000:Rat)^h*(35000:Rat)^h)*
        (((1:Rat)/20)^16)^h := by
      have E : c*c*(((35000:Rat)^h*a^h)*((35000:Rat)^h*a^h))*
          (35000*a)^(254*h)=(c*a^h*(c*a^h))*((35000:Rat)^h*(35000:Rat)^h)*
          (35000*a)^(254*h) := by grind
      rw [E]
      have base0 : 0≤(35000:Rat)^h*(35000:Rat)^h := Rat.mul_nonneg
        (Rat.pow_nonneg (by decide)) (Rat.pow_nonneg (by decide))
      have x := Rat.mul_le_mul_of_nonneg_right con base0
      have top0 : 0≤((8:Rat)^h*(8:Rat)^h)*((35000:Rat)^h*(35000:Rat)^h) :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (by decide)) (Rat.pow_nonneg (by decide))) base0
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right x (Rat.pow_nonneg z0))
        (Rat.mul_le_mul_of_nonneg_left cur top0)
    rw [←Rat.mul_assoc (c*c)]
    apply Rat.le_trans L
    rw [←power_product,←power_product,←power_product,←power_product]
    exact rat_pow_mono (by decide +kernel) (by decide +kernel) h
  · rw [ite_eq_right s]
    have lo := large_density b h b0 s
    have hPos : (0:Rat)<((1:Rat)/1000000)^h := Rat.pow_pos (by decide +kernel)
    have hmin := rat_pow_mono (by decide +kernel) lo h
    have m := Rat.mul_le_mul_of_nonneg_left hmin c0
    have clear : c≤(8000000:Rat)^h := by
      apply Rat.le_of_mul_le_mul_right _ hPos
      apply Rat.le_trans (Rat.le_trans m cnt)
      rw [←power_product,show (8000000:Rat)*(1/1000000)=8 by decide +kernel]
      exact Rat.le_refl
    have cc := RatBounds.square_mono c0 clear
    rw [MaskCoins.pow_mul_rat (by decide +kernel : ((53:Rat)/70)≠0)]
    have pos : 0≤(((53:Rat)/70)^256)^h :=
      Rat.pow_nonneg (Rat.pow_nonneg (by decide +kernel : (0:Rat)≤53/70))
    have scale := Rat.mul_le_mul_of_nonneg_right cc pos
    apply Rat.le_trans scale
    rw [←power_product,←power_product]
    exact rat_pow_mono (by decide +kernel) (by decide +kernel) h

end BHPT.SmallCore.SampleFactorial
