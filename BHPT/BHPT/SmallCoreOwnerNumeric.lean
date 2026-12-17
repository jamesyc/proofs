module
public import BHPT.SmallCoreOwnerCounting

@[expose] public section

/-! Quantify both owner-design union budgets with exact finite
arithmetic. No logarithms, asymptotic estimates, or real exponentials. -/
namespace BHPT.SmallCore.DiffuseOwner

open SafePairs

def expansionCeiling : Nat := 10000000000
def probabilityBase : Nat := 100000000000000
def ownerCutoff : Nat := 10000000000000000

theorem expansion_nat (b a j : Nat) (aBound : a≤b)
    (jPos : 0<j) (small : expansionCeiling*j≤b) :
    (selectionCount b j*selectionCount a (3*j))*(603*j)^(8*j)*probabilityBase^j≤b^(8*j) := by
  let k := 4*j
  let c := selectionCount b j*selectionCount a (3*j)
  have kj : k=j+3*j := by dsimp [k]; omega
  have kk : k+k=8*j := by dsimp [k]; omega
  have count1 := explicit_subset_bound b j
  have count2 :
      selectionCount a (3*j)*j^(3*j)≤(8*b)^(3*j) := by
    have a₁ := Nat.mul_le_mul_left (selectionCount a (3*j)) (Nat.pow_le_pow_left (by omega : j≤3*j) (3*j))
    have a₂ := explicit_subset_bound a (3*j)
    have a₃ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 aBound) (3*j)
    exact Nat.le_trans a₁ (Nat.le_trans a₂ a₃)
  have counts : c*j^k≤(8*b)^k := by
    rw [kj,Nat.pow_add,Nat.pow_add]
    change (selectionCount b j*selectionCount a (3*j))*(j^j*j^(3*j))≤_
    calc
      _ = (selectionCount b j*j^j)*(selectionCount a (3*j)*j^(3*j)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul count1 count2
  have smallpow := Nat.pow_le_pow_left small k
  rw [Nat.mul_pow] at smallpow
  have p : c*(603*j)^(k+k)≤(8*b)^k*(603^(k+k)*j^k) := by
    rw [Nat.mul_pow,Nat.pow_add j]
    calc
      _ = (c*j^k)*(603^(k+k)*j^k) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ counts
  have base : 8^k*603^(k+k)≤(10^26)^j := by
    rw [kk]
    change 8^(4*j)*603^(8*j)≤(10^26)^j
    rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide : (8:Nat)^4*603^8≤10^26) _
  have n₁ : c*(603*j)^(k+k)*expansionCeiling^k≤(10^26)^j*b^(k+k) := by
    calc
      _ ≤ (8*b)^k*(603^(k+k)*j^k)*expansionCeiling^k := Nat.mul_le_mul_right _ p
      _ = (8^k*603^(k+k))*b^k*(expansionCeiling^k*j^k) := by
        rw [Nat.mul_pow]; ac_rfl
      _ ≤ (10^26)^j*b^k*b^k := Nat.mul_le_mul (Nat.mul_le_mul_right _ base) smallpow
      _ = _ := by rw [Nat.pow_add,Nat.mul_assoc]
  have factor : expansionCeiling^k=probabilityBase^j*(10^26)^j := by
    change (10^10)^(4*j)=(10^14)^j*(10^26)^j
    rw [Nat.pow_mul,←Nat.mul_pow]
  rw [factor,←Nat.mul_assoc,kk] at n₁
  change c*(603*j)^(8*j)*probabilityBase^j≤b^(8*j)
  have pos : 0<((10:Nat)^26)^j := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ pos
  exact Nat.le_trans n₁ (Nat.le_of_eq (Nat.mul_comm _ _))

theorem ratio_power_denominator (x y : Rat) (nz : y≠0) (n : Nat) :
    (x/y)^n*y^n=x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ]
    have small := Rat.div_mul_cancel (a:=x) nz
    grind

theorem rat_pow_mono {a b : Rat} (nonneg : 0≤a) (sample : a≤b) (n : Nat) :
    a^n≤b^n := by
  have b0 : 0≤b := Rat.le_trans nonneg sample
  induction n with
  | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih nonneg)
      (Rat.mul_le_mul_of_nonneg_left sample (Rat.pow_nonneg b0))

theorem owner_floor_ratio (b k : Nat) (bMin : 40200≤b) :
    (k:Rat)/(b/200:Nat)≤(201*(k:Rat))/(b:Rat) := by
  have d : 0<b/200 := by omega
  have p : 0<b := by omega
  have nat : b≤201*(b/200) := by omega
  have frac := Rat.div_mul_cancel (a:=(k:Rat)) (Rat.ne_of_gt (Rat.natCast_pos.mpr d))
  have pb : (0:Rat)<(b:Rat) := Rat.natCast_pos.mpr p
  have pd : (0:Rat)<((b/200:Nat):Rat) := Rat.natCast_pos.mpr d
  apply le_div_from_mul pb
  apply Rat.le_of_mul_le_mul_right _ pd
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr nat)
    (Rat.natCast_nonneg (a:=k))
  push_cast at h
  grind

theorem expansion_probability_budget (b a j : Nat) (bMin : ownerCutoff≤b)
    (aBound : a≤b) (jPos : 0<j) (small : expansionCeiling*j≤b) :
    ((selectionCount b j:Rat)*(selectionCount a (3*j):Rat))*
        (((3*j:Nat):Rat)/(b/200:Nat))^(8*j) ≤
      1/(probabilityBase:Rat)^j := by
  have bPos : (0:Rat)<(b:Rat) := Rat.natCast_pos.mpr (by unfold ownerCutoff at bMin; omega)
  have floorPos : 0<b/200 := by unfold ownerCutoff at bMin; omega
  have q0 : (0:Rat)≤((3*j:Nat):Rat)/(b/200:Nat) :=
    Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr floorPos)))
  have q := owner_floor_ratio b (3*j) (by unfold ownerCutoff at bMin; omega)
  push_cast at q
  have q' : ((3*j:Nat):Rat)/(b/200:Nat)≤((603*j:Nat):Rat)/(b:Rat) := by
    push_cast
    grind
  have over := rat_pow_mono q0 q' (8*j)
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left over (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg))
  have powerPos : (0:Rat)<(b:Rat)^(8*j) := Rat.pow_pos bPos
  have basePos : (0:Rat)<(probabilityBase:Rat)^j := Rat.pow_pos (by decide)
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos powerPos basePos)
  have bound := Rat.natCast_le_natCast.mpr (expansion_nat b a j aBound jPos small)
  push_cast at bound
  have a := ratio_power_denominator ((603*j:Nat):Rat) (b:Rat) (Rat.ne_of_gt bPos) (8*j)
  have d := Rat.div_mul_cancel (a:=(1:Rat)) (Rat.ne_of_gt basePos)
  grind

end BHPT.SmallCore.DiffuseOwner
