module
public import BHPT.PathProgramHostFees
public import BHPT.PhysicalGuardPayment

@[expose] public section

namespace BHPT.AtomPrep.Parity
open Coins Decomp Decomp.Stage FamilyAnchorState.NativeAnchorRun
variable {v L : Nat} {τ factor : Rat}

/-- The same divisor fixes the number of long-mask hosts well below
the source debit, rather than introducing a new structural scale. -/
theorem path_thin_host_count (τ0 : 0<τ) (fac0 : 0≤factor)
    (Lcap : thinFactor (τ/4) factor τ≤L) (vL : L≤v) :
    2*(thinLoad v L:Rat)≤τ*(v:Rat) := by
  obtain ⟨l0,rail,_⟩ := thin_factor_spec (by grind only : 0<τ/4) fac0 τ0 Lcap
  have h := Rat.natCast_le_natCast.mpr (thin_bounds l0 vL).2.2
  rw [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at h
  have q := Rat.mul_le_mul_of_nonneg_left h (by decide : (0:Rat)≤2)
  have p := Rat.mul_le_mul_of_nonneg_right rail (Rat.natCast_nonneg (a:=v))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr l0)
  simp only [Rat.div_def] at p
  grind only

theorem path_source_stop_bound {r D cap wide small col : Nat}
    (capSize : 2*(cap:Rat)≤τ*(v:Rat))
    (ball : ((((D+1)^r*(col+1):Nat)):Rat)≤τ*(v:Rat))
    (sampleWide : (wide:Rat)≤τ*((v:Rat)*(v:Rat)))
    (sampleSmall : (small:Rat)≤τ*((v:Rat)*(v:Rat))) :
    (stopBudget v r D cap col wide small:Rat)≤(14*τ)*(v:Rat)*(v:Rat) := by
  have q := rat_add_le capSize ball
  rw [Nat.mul_add,Nat.mul_one,Rat.natCast_add] at q
  have x := Rat.mul_le_mul_of_nonneg_right q
    (Rat.mul_nonneg (by decide : (0:Rat)≤6) (Rat.natCast_nonneg (a:=v)))
  have t := rat_add_le (rat_add_le x sampleWide) sampleSmall
  unfold stopBudget
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at t ⊢
  grind only

end BHPT.AtomPrep.Parity
