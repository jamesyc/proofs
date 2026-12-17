module
public import BHPT.SmallCoreAssistedLargeConcrete
public import BHPT.SmallCoreRegularConstants

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open Assisted
variable {m : Nat} {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} (Z : Layout G F D n R δ β p qual)

theorem native_auxiliary_budget_all {U : List (Fin (m+1+p))}
    (remain : U⊆Z.exceptionActive) (nd : U.Nodup)
    (Rbig : 10^20≤R) (pSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    10*((10^30)*p+(101*p+10000*U.length))≤n ∧
    10*(U.length+Z.exceptionPassive.length+10000*U.length)≤n := by
  let t := BlockClass.theta R*(n:Rat)
  have r0 : 0<R := Nat.lt_of_lt_of_le (by decide +kernel) Rbig
  have uSmall : (U.length:Rat)≤t := by
    have count := nd.length_le_of_subset remain
    have z : (U.length:Rat)≤(Z.roster.debris.length:Rat) :=
      Rat.natCast_le_natCast.mpr (by simpa [exceptionActive] using count)
    have a := Z.roster.small
    rw [Rat.natCast_add] at a
    have nonneg := Rat.natCast_nonneg (a:=width n R)
    change _≤t at a
    grind
  have rSc : (10^33:Nat)≤R^2 := Nat.le_trans (by decide +kernel :
      10^33≤(10^20:Nat)^2) (Nat.pow_le_pow_left Rbig 2)
  have inv : ((10^33:Nat):Rat)*BlockClass.theta R≤1 := by
    rw [BlockClass.theta_inverse]
    have pos := Rat.natCast_pos.mpr (Nat.pow_pos r0 : 0<R^2)
    have l := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr rSc)
      (Rat.le_of_lt (Rat.inv_pos.mpr pos))
    rwa [Rat.mul_inv_cancel _ (Rat.ne_of_gt pos)] at l
  have B : (10^32:Nat)*(p+U.length)≤n := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_mul,Rat.natCast_add]
    have n0 := Rat.natCast_nonneg (a:=n)
    have each : (p:Rat)+(U.length:Rat)≤2*t := by change (p:Rat)≤t at pSmall; grind
    calc
      (((10^32:Nat):Rat))*((p:Rat)+(U.length:Rat))
        ≤ ((10^32:Nat):Rat)*(2*t) := Rat.mul_le_mul_of_nonneg_left each (Rat.natCast_nonneg)
      _ = ((2*10^32:Nat):Rat)*BlockClass.theta R*(n:Rat) := by
        unfold t
        rw [Rat.natCast_mul]
        change _ = (2:Rat)*((10^32:Nat):Rat)*BlockClass.theta R*(n:Rat)
        rw [←Rat.mul_assoc,←Rat.mul_assoc,Rat.mul_comm ((10^32:Nat):Rat) (2:Rat)]
      _ ≤ ((10^33:Nat):Rat)*BlockClass.theta R*(n:Rat) := by
        exact Rat.mul_le_mul_of_nonneg_right
          (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by decide +kernel))
            (Rat.le_of_lt (BlockClass.theta_pos r0))) n0
      _ ≤ (n:Rat) := by simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right inv n0
  have pLen : Z.exceptionPassive.length=p := by simp [exceptionPassive]
  rw [pLen]
  have H := Nat.mul_add (10^32) p U.length
  -- Fixed paper integers; both bills are dominated by one charge.
  omega

theorem native_auxiliary_budget {U : List (Fin (m+1+p))}
    (remain : U⊆Z.exceptionActive) (nd : U.Nodup)
    (Rbig : 10^20≤R) (pSmall : (p:Rat)≤BlockClass.theta R*(n:Rat)) :
    10*((10^30)*p+10000*U.length)≤n ∧
    10*(U.length+Z.exceptionPassive.length+10000*U.length)≤n := by
  obtain ⟨h,k⟩ := Z.native_auxiliary_budget_all remain nd Rbig pSmall
  exact ⟨by omega,k⟩

end BHPT.SmallCore.Regular.Layout
