module
public import BHPT.SmallCoreCyclicPools

@[expose] public section

/-! Finite compensator bookkeeping in a single normalization. Both
site weight and the entered denominator are divided by the actual
pool size. A stopped prefix can only drop nonnegative contributions;
the lower bound is used only once a full physical trace is known. -/
namespace BHPT.SmallCore.BlockEligibility.Weighted.TinyMeans
open SafePairs
variable {α : Type}

structure Reads (α : Type) where
  mass : α→Rat
  mass0 : ∀ a,0≤mass a
  inMask : α→Bool
  offered : α→Bool
  goodRow : α→Bool
  secondMask : α→Bool
  denominator : α→Rat
  withinMask : ∀ a,offered a=true→inMask a=true
  denomLow : ∀ a,(95:Rat)/100000≤denominator a

namespace Reads
variable (R : Reads α)

def masked (a : α) : Rat := if R.inMask a then R.mass a else 0
def bad (a : α) : Rat := if R.goodRow a then 0 else R.masked a
def missed (a : α) : Rat := if R.offered a then 0 else R.masked a
def double (a : α) : Rat := if R.secondMask a then R.masked a else 0
def mean (w : Rat) (a : α) : Rat := if R.offered a then R.mass a*w/R.denominator a else 0
def joint (w : Rat) (a : α) : Rat := if R.secondMask a then R.mean w a else 0

theorem masked0 (a : α) : 0≤R.masked a := by unfold masked; split <;> first | apply R.mass0 | decide

theorem denom_pos (a : α) : 0<R.denominator a := by
  have e := R.denomLow a
  have p : (0:Rat)<95/100000 := by decide +kernel
  grind

theorem mean0 (w : Rat) (w0 : 0≤w) (a : α) : 0≤R.mean w a := by
  unfold mean
  split
  · exact Rat.mul_nonneg (Rat.mul_nonneg (R.mass0 a) w0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (R.denom_pos a)))
  · decide

def row_lower (ε : Rat) : Rat := 1000-4000000*ε

def row_upper (ε : Rat) : Rat := 1000+4000000*ε

theorem inverse_lower (ε : Rat) (eps0 : 0≤ε) (eps : ε≤(1:Rat)/10^8)
    (d : Rat) (d0 : 0<d) (high : d≤(1:Rat)/1000+2*ε) :
    row_lower ε≤d⁻¹ := by
  have lo0 : 0≤row_lower ε := by unfold row_lower; grind
  have a := Rat.mul_le_mul_of_nonneg_left high lo0
  have b := Rat.mul_nonneg eps0 eps0
  have m := Rat.inv_mul_cancel _ (Rat.ne_of_gt d0)
  apply Rat.le_of_mul_le_mul_right _ d0
  rw [m]
  unfold row_lower at *
  grind

theorem inverse_upper (ε : Rat) (eps0 : 0≤ε) (eps : ε≤(1:Rat)/10^8)
    (d : Rat) (d0 : 0<d) (low : (1:Rat)/1000-2*ε≤d) :
    d⁻¹≤row_upper ε := by
  have up0 : 0≤row_upper ε := by unfold row_upper; grind
  have a := Rat.mul_le_mul_of_nonneg_left low up0
  have f : ε*(1-4000*ε)≥0 := Rat.mul_nonneg eps0 (by grind)
  apply Rat.le_of_mul_le_mul_right _ d0
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt d0)]
  unfold row_upper at *
  grind

theorem inverse_coarse (a : α) : (R.denominator a)⁻¹≤1100 := by
  apply Rat.le_of_mul_le_mul_right _ (R.denom_pos a)
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt (R.denom_pos a))]
  have lo := Rat.mul_le_mul_of_nonneg_left (R.denomLow a) (by decide : (0:Rat)≤1100)
  grind

theorem upper_term (ε : Rat) (eps0 : 0≤ε) (eps : ε≤(1:Rat)/10^8)
    (w : Rat) (w0 : 0≤w) (a : α)
    (good : R.goodRow a=true→(1:Rat)/1000-2*ε≤R.denominator a) :
    R.mean w a≤w*row_upper ε*R.masked a+w*1100*R.bad a := by
  have p := Rat.mul_nonneg (R.mass0 a) w0
  have main0 : 0≤w*row_upper ε := Rat.mul_nonneg w0 (by unfold row_upper; grind)
  by_cases offer : R.offered a=true
  · have m := R.withinMask a offer
    by_cases g : R.goodRow a=true
    · have inv := inverse_upper ε eps0 eps _ (R.denom_pos a) (good g)
      have hit := Rat.mul_le_mul_of_nonneg_left inv p
      simp only [mean,offer,ite_true,masked,m,bad,g,Rat.mul_zero,Rat.add_zero]
      rw [Rat.div_def]
      grind
    · have inv := R.inverse_coarse a
      have hit := Rat.mul_le_mul_of_nonneg_left inv p
      have plus := Rat.mul_nonneg main0 (R.mass0 a)
      simp only [mean,offer,ite_true,masked,m,bad,g,Rat.div_def]
      grind
  · have p := Rat.mul_nonneg main0 (R.masked0 a)
    have h : 0≤R.bad a := by unfold bad; split <;> first | decide | apply R.masked0
    have v := Rat.mul_nonneg (Rat.mul_nonneg w0 (by decide : (0:Rat)≤1100)) h
    rw [mean,ite_eq_right offer]
    exact Rat.add_nonneg p v

theorem lower_term (ε : Rat) (eps0 : 0≤ε) (eps : ε≤(1:Rat)/10^8)
    (w : Rat) (w0 : 0≤w) (a : α)
    (good : R.goodRow a=true→R.denominator a≤(1:Rat)/1000+2*ε) :
    w*row_lower ε*R.masked a≤R.mean w a+w*row_lower ε*(R.bad a+R.missed a) := by
  have coeff0 : 0≤row_lower ε := by unfold row_lower; grind
  have front := Rat.mul_nonneg w0 coeff0
  have nonneg := R.mean0 w w0 a
  by_cases offer : R.offered a=true
  · have m := R.withinMask a offer
    by_cases g : R.goodRow a=true
    · have inv := inverse_lower ε eps0 eps _ (R.denom_pos a) (good g)
      have hit := Rat.mul_le_mul_of_nonneg_left inv (Rat.mul_nonneg (R.mass0 a) w0)
      simp only [mean,offer,ite_true,masked,m,bad,g,missed,Rat.mul_zero,Rat.add_zero,Rat.div_def]
      grind
    · simp only [missed,offer,ite_true,bad,g,Rat.add_zero]
      grind
  · have h : 0≤R.bad a := by unfold bad; split <;> first | decide | apply R.masked0
    have v := Rat.mul_nonneg front h
    rw [missed,ite_eq_right offer]
    grind

theorem joint_term (w : Rat) (w0 : 0≤w) (a : α) :
    R.joint w a≤w*1100*R.double a := by
  by_cases pair : R.secondMask a=true
  · by_cases offer : R.offered a=true
    · have m := R.withinMask a offer
      have hit := Rat.mul_le_mul_of_nonneg_left (R.inverse_coarse a) (Rat.mul_nonneg (R.mass0 a) w0)
      simp only [joint,pair,ite_true,double,masked,m,mean,offer,Rat.div_def]
      grind
    · unfold joint double mean
      rw [ite_eq_left pair,ite_eq_left pair,ite_eq_right offer]
      exact Rat.mul_nonneg (Rat.mul_nonneg w0 (by decide : (0:Rat)≤1100)) (R.masked0 a)
  · unfold joint double
    rw [ite_eq_right pair,ite_eq_right pair,Rat.mul_zero]
    exact Rat.le_refl

theorem upper_list (A : List α) (ε μ w : Rat) (eps0 : 0≤ε) (eps : ε≤(1:Rat)/10^8)
    (mus : μ≤(11:Rat)/10) (w0 : 0≤w) (w1 : w≤(102:Rat)/100)
    (good : ∀ a∈A,R.goodRow a=true→(1:Rat)/1000-2*ε≤R.denominator a)
    (mask : rowMass A R.masked≤μ/1000+ε) (bad : rowMass A R.bad≤5*ε) :
    rowMass A (R.mean w)≤w*μ+12500*ε := by
  have one := rowMass_le A _ _ (fun a am => R.upper_term ε eps0 eps w w0 a (good a am))
  rw [rowMass_add,rowMass_scale,rowMass_scale] at one
  have c0 : 0≤row_upper ε := by unfold row_upper; grind
  have p := Rat.mul_le_mul_of_nonneg_left mask (Rat.mul_nonneg w0 c0)
  have q := Rat.mul_le_mul_of_nonneg_left bad (Rat.mul_nonneg w0 (by decide : (0:Rat)≤1100))
  have a0 := Rat.mul_nonneg w0 eps0
  have A1 := Rat.mul_le_mul_of_nonneg_left mus a0
  have eSq := Rat.mul_le_mul_of_nonneg_left eps eps0
  have eS := Rat.mul_le_mul_of_nonneg_left eSq w0
  have h := Rat.mul_le_mul_of_nonneg_right w1 eps0
  unfold row_upper at *
  grind

theorem lower_list (A : List α) (ε μ w : Rat) (eps0 : 0≤ε) (eps : ε≤(1:Rat)/10^8)
    (mus : μ≤(11:Rat)/10) (w0 : 0≤w) (w1 : w≤(102:Rat)/100)
    (good : ∀ a∈A,R.goodRow a=true→R.denominator a≤(1:Rat)/1000+2*ε)
    (mask : μ/1000-ε≤rowMass A R.masked) (bad : rowMass A R.bad≤5*ε)
    (skip : rowMass A R.missed≤ε) :
    w*μ-12500*ε≤rowMass A (R.mean w) := by
  have one := rowMass_le A _ _ (fun a am => R.lower_term ε eps0 eps w w0 a (good a am))
  rw [rowMass_add,rowMass_scale,rowMass_scale,rowMass_add] at one
  have coeff : 0≤w*row_lower ε := Rat.mul_nonneg w0 (by unfold row_lower; grind)
  have p := Rat.mul_le_mul_of_nonneg_left mask coeff
  have bs : rowMass A R.bad+rowMass A R.missed≤5*ε+ε := by grind
  have q := Rat.mul_le_mul_of_nonneg_left bs coeff
  have a0 := Rat.mul_nonneg w0 eps0
  have A1 := Rat.mul_le_mul_of_nonneg_left mus a0
  have eS := Rat.mul_nonneg w0 (Rat.mul_nonneg eps0 eps0)
  have h := Rat.mul_le_mul_of_nonneg_right w1 eps0
  unfold row_lower at *
  grind

theorem joint_list (A : List α) (ε w : Rat) (eps : ε≤(1:Rat)/10^8)
    (w0 : 0≤w) (w1 : w≤(102:Rat)/100)
    (double : rowMass A R.double≤(2:Rat)/10^6+ε) :
    rowMass A (R.joint w)≤(3:Rat)/1000 := by
  have sum := rowMass_le A _ _ (fun a _ => R.joint_term w w0 a)
  rw [rowMass_scale] at sum
  have c := Rat.mul_nonneg w0 (by decide : (0:Rat)≤1100)
  have q := Rat.mul_le_mul_of_nonneg_left double c
  have low := Rat.mul_le_mul_of_nonneg_left eps c
  have rho := Rat.mul_le_mul_of_nonneg_right w1 (by decide +kernel : (0:Rat)≤(2/10^6+1/10^8)*1100)
  grind

end Reads
end BHPT.SmallCore.BlockEligibility.Weighted.TinyMeans
