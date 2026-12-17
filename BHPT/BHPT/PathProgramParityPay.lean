module
public import BHPT.PathProgramParityStripe
public import BHPT.BinaryParameters

@[expose] public section
namespace BHPT.PathCase.ParityOrientation
open Coins Nibble RawThin ParityRaw AtomPrep PinMerge TerminalMoments
variable {v g : Nat} {L : LeafRoster v g} {H : Graph v}
local notation "V" => (v:Rat)

def firstPay (v : Nat) (α : Rat) := natCeil (α*(v:Rat)/8)
def twoPay (v : Nat) (z : Rat) := natCeil (z*(v:Rat))
def slackPay (z : Rat) := natCeil (2/z)
def parityCut (z : Rat) := max 8 (max (sidesCutoff 3 2 2 z) (natCeil (((slackPay z:Rat)+7)/z)))

theorem parity_round {z : Rat} (z0 : 0<z) (big : parityCut z≤v) :
    8≤v ∧ sidesCutoff 3 2 2 z≤v ∧ (slackPay z:Rat)+7≤z*V ∧
    2*v<(slackPay z+1)*twoPay v z ∧ (twoPay v z:Rat)≤z*V+1 := by
  obtain ⟨v8,b,c⟩ := (show 8≤v ∧ sidesCutoff 3 2 2 z≤v ∧
      natCeil (((slackPay z:Rat)+7)/z)≤v by unfold parityCut at big;omega)
  have vp := Rat.natCast_pos.mpr (show 0<v by omega)
  have zn := Rat.mul_pos z0 vp
  have n0 := Rat.natCast_nonneg (a:=slackPay z)
  have u := Rat.le_trans (natCeil_between _ (Rat.mul_nonneg
    (show (0:Rat)≤(slackPay z:Rat)+7 by grind only) (Rat.le_of_lt (Rat.inv_pos.mpr z0)))).1
    (Rat.natCast_le_natCast.mpr c)
  have l := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt z0)
  rw [←Rat.div_def,Rat.div_mul_cancel (Rat.ne_of_gt z0)] at l
  have y := natCeil_between _ (Rat.le_of_lt zn)
  have b0 : 2≤(slackPay z:Rat)*z := by
    have r := Rat.mul_le_mul_of_nonneg_right
      (natCeil_between ((2:Rat)/z) (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr z0)))).1
      (Rat.le_of_lt z0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt z0)] at r
    exact r
  refine ⟨v8,b,by grind only,?_,Rat.le_of_lt y.2⟩
  apply Rat.natCast_lt_natCast.mp
  simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat]
  unfold twoPay
  have a := Rat.mul_le_mul_of_nonneg_right b0 (Rat.le_of_lt vp)
  have q := Rat.mul_le_mul_of_nonneg_left y.1 n0
  grind only

theorem stripe_margins {z α m : Rat} (a0 : 0<α)
    (a1 : α≤m) (m1 : m≤1) (fine : 64*z≤α*α*α*α) :
    64*z≤α ∧ 64*z≤m*m ∧ 2*z≤(α/32)*m ∧ 2*z≤(α/32)*m*m ∧
    2*z≤(α/32)*m*m*α := by
  have m0 := Rat.le_trans (Rat.le_of_lt a0) a1
  have n := Rat.le_of_lt a0
  have u := Rat.le_trans a1 m1
  have h := Rat.mul_le_mul_of_nonneg_right a1 n
  have k := Rat.mul_le_mul_of_nonneg_left a1 m0
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans h k) n
  have w := Rat.mul_le_mul_of_nonneg_right b n
  have p := Rat.mul_le_mul_of_nonneg_left u (Rat.mul_nonneg (Rat.mul_nonneg m0 m0) n)
  have f := Rat.mul_le_mul_of_nonneg_left u (Rat.mul_nonneg m0 m0)
  have t := Rat.mul_le_mul_of_nonneg_left m1 (Rat.mul_nonneg m0 n)
  have t' := Rat.mul_le_mul_of_nonneg_left m1 n
  grind only

set_option maxHeartbeats 800000 in
theorem stripe_threshold
    {z α m : Rat} (z0 : 0<z) (a0 : 0<α)
    (a1 : α≤m) (m1 : m≤1) (fine : 64*z≤α*α*α*α)
    (big : parityCut z≤v) {PC : Nat}
    (enough : v≤L.count)
    (spare : α*V≤((L.count-v:Nat):Rat))
    (tiny : ((PC+2:Nat):Rat)≤z*V)
    (cap : ∀ x,L.parentCount x≤PC)
    (guest : ∀ i,L.guestCount i≤2)
    (data : Stripe L H (2*m) (z*V)) :
    Threshold L H m (α/32) z (firstPay v α) PC 2 := by
  obtain ⟨v8,_,q,_,_⟩ := parity_round z0 big
  obtain ⟨a,_,k,kk,kw⟩ := stripe_margins a0 a1 m1 fine
  have v0 := Rat.natCast_pos.mpr (show 0<v by omega)
  have vn := Rat.le_of_lt v0
  have alpha := Rat.mul_pos a0 v0
  have ceil := natCeil_between (α*V/8) (by grind only)
  have a' := Rat.mul_le_mul_of_nonneg_right a vn
  have av := Rat.mul_le_mul_of_nonneg_right a1 vn
  have m' := Rat.mul_le_mul_of_nonneg_right m1 vn
  have u := Rat.natCast_nonneg (a:=slackPay z)
  have small : firstPay v α≤v := by
    unfold firstPay
    apply Rat.natCast_le_natCast.mp
    grind only
  refine ⟨by grind only,by grind only,by grind only,by omega,enough,small,cap,guest,?_,?_,?_,?_,?_⟩
  · intro x
    have b := data.incoming x
    unfold firstPay
    grind only
  · intro i
    have b := data.leaves i
    have w := Rat.mul_le_mul_of_nonneg_right k vn
    grind only
  · intro i j apart
    have b := (data.pairs i j apart).2
    have w := Rat.mul_le_mul_of_nonneg_right kk vn
    rw [Rat.pow_succ,Rat.pow_one]
    grind only
  · have t := Rat.mul_le_mul_of_nonneg_right kw vn
    have hb : 0≤α/32*m*m := by grind only
    have l := Rat.mul_le_mul_of_nonneg_left spare hb
    grind only
  · apply room_from_small_eps _ _ _ (by omega) small (by grind only)
    unfold firstPay
    grind only

set_option maxHeartbeats 600000 in
theorem pay_stripe
    {z α m : Rat} (z0 : 0<z) (a0 : 0<α)
    (a1 : α≤m) (m1 : m≤1) (fine : 64*z≤α*α*α*α)
    (big : parityCut z≤v) {PC : Nat} (pc0 : 0<PC) (pc2 : PC≤(sampleScale v)^2)
    (enough : v≤L.count) (few : L.count≤2*v)
    (spare : α*V≤((L.count-v:Nat):Rat))
    (tiny : ((PC+2:Nat):Rat)≤z*V)
    (cap : ∀ x,L.parentCount x≤PC)
    (guest : ∀ i,L.guestCount i≤2)
    (data : Stripe L H (2*m) (z*V))
    (requests : List (Fin v×Fin v)) :
    Nonempty (LeafRoster.BReceipt (L:=L) (H:=H) requests PC (twoPay v z)) := by
  have T := stripe_threshold z0 a0 a1 m1 fine big enough spare tiny cap guest data
  obtain ⟨v8,cutoff,r,q,b⟩ := parity_round z0 big
  have wide : v+L.count+L.count^2≤v^3 := by
    have e : L.count^2≤4*(v*v) := Nat.le_trans (Nat.pow_le_pow_left few 2)
      (by rw [Nat.pow_two,show 4=(2:Nat)*2 by rfl]; exact Nat.le_of_eq (by ac_rfl))
    have g := Nat.mul_le_mul_right (v*v) v8
    have b : v≤v*v := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.pow_succ v 2,Nat.pow_two v,Nat.mul_comm (v*v) v]
    omega
  refine pay_at_cutoff L H 3 2 m (α/32) z (firstPay v α) PC 2 T z0 cutoff few
    (by decide) pc0 pc2 wide requests (twoPay v z) (slackPay z) (Nat.lt_of_le_of_lt few q) ?_ ?_
  · have c := Rat.mul_le_mul_of_nonneg_right (stripe_margins a0 a1 m1 fine).1 (Rat.natCast_nonneg (a:=v))
    have p := Rat.natCast_nonneg (a:=PC+2)
    have u := Rat.natCast_le_natCast.mp (show ((4*(PC+2):Nat):Rat)≤((L.count-v:Nat):Rat) by
      rw [Rat.natCast_mul,Rat.natCast_ofNat]
      grind only)
    omega
  · intro i j ne
    rw [←joint_is_actual L H]
    apply Rat.natCast_lt_natCast.mp
    have c := Rat.mul_le_mul_of_nonneg_right (stripe_margins a0 a1 m1 fine).2.1 (Rat.natCast_nonneg (a:=v))
    have d := (data.pairs i j ne).1
    have k := Rat.mul_pos z0 (Rat.natCast_pos.mpr T.floor)
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at tiny ⊢
    grind only

end BHPT.PathCase.ParityOrientation
