module
public import BHPT.SmallCoreForestSelect
public import BHPT.SmallCoreOwnerNumeric
public import BHPT.NibbleRoundParameters

@[expose] public section

namespace BHPT.SmallCore.Assisted
open Coins Nibble

theorem pow_add_rat (s : Rat) (a b : Nat) : s^(a+b)=s^a*s^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem pow_antitone (s : Rat) (s0 : 0≤s) (s1 : s≤1) {a b : Nat} (le : a≤b) :
    s^b≤s^a := by
  have h := Rat.mul_le_mul_of_nonneg_left (rat_pow_le_one s0 s1 (b-a))
    (Rat.pow_nonneg (n:=a) s0)
  rwa [Rat.mul_one,←pow_add_rat,show a+(b-a)=b by omega] at h

theorem inverse_bernoulli (c : Rat) (c0 : 0≤c) (c1 : c≤1) (n : Nat) :
    (1+(n:Rat)*c)*(1-c)^n≤1 := by
  induction n with
  | zero => simp <;> grind
  | succ n ih =>
    have x : 0≤(n:Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
    have sq := Rat.mul_nonneg c0 (Rat.mul_nonneg x c0)
    have step : (1+((n:Rat)+1)*c)*(1-c)≤1+(n:Rat)*c := by grind
    have term := Rat.mul_le_mul_of_nonneg_right step
      (Rat.pow_nonneg (n:=n) (show 0≤1-c by grind))
    rw [Rat.pow_succ,show ((n+1:Nat):Rat)=(n:Rat)+1 from Rat.natCast_add n 1]
    rw [Rat.mul_comm ((1-c)^n) (1-c),←Rat.mul_assoc]
    exact Rat.le_trans term ih

theorem bernoulli_minus (c : Rat) (c0 : 0≤c) (c1 : c≤1) (n : Nat) :
    1-(n:Rat)*c≤(1-c)^n := by
  induction n with
  | zero => simp <;> grind
  | succ n ih =>
    have mul := Rat.mul_le_mul_of_nonneg_right ih (show 0≤1-c by grind)
    have sq := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg c0 : 0≤(n:Rat)*c) c0
    rw [Rat.pow_succ,show ((n+1:Nat):Rat)=(n:Rat)+1 from Rat.natCast_add n 1]
    grind

abbrev base (c : Rat) : Rat := 1-c/20
abbrev probe (c : Rat) : Rat := 1-c

theorem rate_pos (c : Rat) (pos : 0<c) (small : c≤1/2) :
    0<base c ∧ base c≤1 ∧ 0<probe c ∧ probe c≤1 := by
  change 0<1-c/20 ∧ 1-c/20≤1 ∧ 0<1-c ∧ 1-c≤1
  have e : c/20=c*(1/20:Rat) := by rw [Rat.div_def,Rat.div_def,Rat.one_mul]
  rw [e]
  grind

theorem probe_power_bound (c : Rat) (k : Nat) (pos : 0<c) (small : c≤1/2)
    (sz : (k:Rat)*c≤1/2) : probe c^k≤1-(k:Rat)*c/2 := by
  let d := (k:Rat)*c
  have d0 : 0≤d := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt pos)
  have dh : d≤1/2 := sz
  have x := inverse_bernoulli c (Rat.le_of_lt pos) (show c≤1 by grind) k
  have prod : (1:Rat)≤(1-d/2)*(1+d) := by
    have p := Rat.mul_nonneg d0 (show 0≤1-d by grind)
    have simpDiv : d/2=d*(1/2:Rat) := by rw [Rat.div_def,Rat.div_def,Rat.one_mul]
    rw [simpDiv]
    grind
  have posm : (0:Rat)<1+d := by grind
  apply Rat.le_of_mul_le_mul_right _ posm
  change probe c^k*(1+d)≤(1-d/2)*(1+d)
  rw [Rat.mul_comm (probe c^k)]
  exact Rat.le_trans x prod

theorem fortieth_probe (c : Rat) (pos : 0<c) (small : c≤1/2) :
    base c^40≤probe c := by
  have e : c/20=c*(1/20:Rat) := by rw [Rat.div_def,Rat.div_def,Rat.one_mul]
  have nonneg : (0:Rat)≤c/20 := by rw [e]; exact Rat.mul_nonneg (Rat.le_of_lt pos) (by decide +kernel)
  have cap : c/20≤1 := by rw [e]; grind
  have x := inverse_bernoulli (c/20) nonneg cap 40
  have coeff : (1:Rat)+(40:Rat)*(c/20)=1+2*c := by rw [e]; grind
  change (1+(40:Rat)*(c/20))*base c^40≤1 at x
  rw [coeff] at x
  have den : (0:Rat)<1+2*c := by grind
  apply Rat.le_of_mul_le_mul_right _ den
  rw [Rat.mul_comm (base c^40)]
  have p := Rat.mul_nonneg (Rat.le_of_lt pos) (show 0≤1-2*c by grind)
  have y : (1:Rat)≤probe c*(1+2*c) := by change _≤(1-c)*(1+2*c); grind
  exact Rat.le_trans x y

end BHPT.SmallCore.Assisted
