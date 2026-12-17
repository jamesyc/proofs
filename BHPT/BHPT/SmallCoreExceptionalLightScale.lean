module
public import BHPT.SmallCoreExceptionalLightTape
public import BHPT.SmallCoreExceptionalPowerRates

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open Nibble RatBounds

def lightError : Rat := 1/11000
theorem light_error_pos : 0<lightError := by change 0<(1:Rat)/11000; decide +kernel

private theorem square_next (a : Nat) (big : 3≤a) : (a+1)^2≤2*a^2 := by
  rw [Nat.pow_two,Nat.pow_two,Nat.add_mul a 1 (a+1),Nat.mul_add a a 1,
    Nat.one_mul,Nat.mul_one]
  have h := Nat.mul_le_mul_right a big
  omega

private theorem log_square_room {r : Nat} (wide : 2^160≤r) :
    10^12*(r.log2+2)^2≤r := by
  have pos : r≠0 := by
    have t : 0<(2:Nat)^160 := Nat.pow_pos (by decide)
    omega
  have log := (Nat.le_log2 pos).mpr wide
  have lift (t : Nat) : 10^12*(160+t+2)^2≤2^(160+t) := by
    induction t with
    | zero => decide +kernel
    | succ t ih =>
      have h := Nat.mul_le_mul_left (10^12) (square_next (160+t+2) (by omega))
      have j := Nat.mul_le_mul_left 2 ih
      have assoc : 10^12*(2*(160+t+2)^2)=2*(10^12*(160+t+2)^2) := by ac_rfl
      rw [assoc] at h
      rw [show 160+(t+1)+2=160+t+2+1 by omega,
        show (2:Nat)^(160+(t+1))=2*2^(160+t) by
          rw [show 160+(t+1)=160+t+1 by omega,Nat.pow_succ,Nat.mul_comm]]
      exact Nat.le_trans h j
  have h := lift (r.log2-160)
  rw [Nat.add_comm 160,Nat.sub_add_cancel log] at h
  exact Nat.le_trans h (Nat.log2_self_le pos)

private theorem bracket_log {m r : Nat} (m0 : 0<m) (hi : m<(r+1)^100) :
    m.log2+1≤100*(r.log2+2) := by
  let d := r.log2+2
  have b : r+1≤2^(r.log2+1) := Nat.succ_le_of_lt Nat.lt_log2_self
  have cap : r+1≤2^d := Nat.le_trans b (Nat.pow_le_pow_right (by decide) (by dsimp [d];omega))
  have gap : m<2^(100*d) := by
    rw [Nat.pow_mul']
    exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_left cap 100)
  exact Nat.succ_le_of_lt ((Nat.log2_lt (Nat.ne_of_gt m0)).mpr gap)

theorem bracket_min {m r : Nat} (large : ((10:Nat)^55)^100≤m)
    (hi : m<(r+1)^100) : (10:Nat)^55≤r := by
  have a := (Nat.pow_lt_pow_iff_left (show 100≠0 by decide)).mp (Nat.lt_of_le_of_lt large hi)
  omega

/-- The power cutoff is on the true surviving roster, not the host
order. With normalizer 11000*m, even near-heaviest light jumps permit
the dyadic exponential test without an artificial tiny-log cutoff. -/
theorem actual_light_scale {m r : Nat} {B : Rat}
    (min : ((10:Nat)^55)^100≤m) (hi : m<(r+1)^100)
    (B0 : 0≤B) (jump : B≤1/(11000*(r:Rat))) :
    let s := (dyadicScale m 0 lightError light_error_pos).scale
    B*s≤1/2 ∧ ∀ μ : Rat, μ≤2 → 2*s*s*B*μ≤1/2 := by
  have rmin := bracket_min min hi
  have wide : 2^160≤r := Nat.le_trans (by decide +kernel) rmin
  have M0 : 0<m := Nat.lt_of_lt_of_le (Nat.pow_pos (Nat.pow_pos (by decide))) min
  let d := ((r.log2+2:Nat):Rat)
  let s := (dyadicScale m 0 lightError light_error_pos).scale
  have s0 : 0≤s := (dyadicScale m 0 lightError light_error_pos).scale0
  have sExact : s=33000*((m.log2:Rat)+1) := by
    change ((3*(m.log2+1):Nat):Rat)/lightError=_
    rw [Rat.natCast_mul,Rat.natCast_add]
    have inv : lightError⁻¹=11000 := by unfold lightError; decide +kernel
    rw [Rat.div_def,inv]
    grind
  have s1 : 1≤s := by
    rw [sExact]
    have h : 0≤(m.log2:Rat) := Rat.natCast_nonneg
    grind
  have sd : s≤3300000*d := by
    rw [sExact]
    have h := Rat.natCast_le_natCast.mpr (bracket_log M0 hi)
    rw [Rat.natCast_mul,Rat.natCast_add] at h
    change (m.log2:Rat)+1≤100*d at h
    have q := Rat.mul_le_mul_of_nonneg_left h (by decide : (0:Rat)≤33000)
    grind
  have dr : (10^12:Rat)*(d*d)≤(r:Rat) := by
    have h := Rat.natCast_le_natCast.mpr (log_square_room wide)
    simp only [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at h
    change (10^12:Rat)*d^2≤(r:Rat) at h
    simpa only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] using h
  let q := 11000*(r:Rat)
  have q0 : 0<q := Rat.mul_pos (by decide) (Rat.natCast_pos.mpr (by omega : 0<r))
  have norm : B*q≤1 := by
    change B≤1/q at jump
    have h := Rat.mul_le_mul_of_nonneg_right jump (Rat.le_of_lt q0)
    rwa [Rat.div_mul_cancel (Rat.ne_of_gt q0)] at h
  have sq := square_mono s0 sd
  have d0 : 0≤d := Rat.natCast_nonneg
  have squareBudget : 8*(s*s)≤q := by
    calc
      _ ≤ 8*((3300000*d)*(3300000*d)) := Rat.mul_le_mul_of_nonneg_left sq (by decide)
      _ = (87120000000000:Rat)*(d*d) := by grind
      _ ≤ 11000*((10^12:Rat)*(d*d)) := by
        have t := Rat.mul_le_mul_of_nonneg_right (show (87120000000000:Rat)≤11000*10^12 by decide +kernel)
          (Rat.mul_nonneg d0 d0)
        rwa [Rat.mul_assoc] at t
      _ ≤ q := Rat.mul_le_mul_of_nonneg_left dr (by decide)
  have product : 8*(s*s)*B≤1 := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right squareBudget B0) (by simpa only [Rat.mul_comm q B] using norm)
  have var : 2*s*s*B*2≤1/2 := by grind
  have mono : 0≤2*s*s*B := Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) s0) s0) B0
  have width : B*s≤1/2 := by
    have h := Rat.mul_le_mul_of_nonneg_right s1 (Rat.mul_nonneg B0 s0)
    have j : B*s≤B*(s*s) := by grind
    grind
  exact ⟨width,fun μ h=>Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h mono) var⟩

theorem light_test_count {m L : Nat} (m8 : 8≤m) (tests : L≤m*m+2*m) :
    (4:Rat)*(L:Rat)+1≤(2:Rat)^dyadicOrder m 0 := by
  have low := Nat.mul_le_mul_right m m8
  have t : 8*m+1≤4*(m*m) := by omega
  have big := Nat.mul_le_mul_right (m*m) m8
  have len : 4*L+1≤m^3 := by
    rw [Nat.pow_succ,Nat.pow_two,Nat.mul_comm (m*m)]
    omega
  have high := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=m))) 3
  rw [←Nat.pow_mul'] at high
  unfold dyadicOrder
  simpa only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] using
    Rat.natCast_le_natCast.mpr (Nat.le_trans len high)

end BHPT.SmallCore.ExceptionalSelected.Light
