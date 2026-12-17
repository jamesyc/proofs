module
public import BHPT.PathEFSharedReserve

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k)

private theorem div_le_floor_plus (a m : Nat) (m0 : 0<m) :
    a ≤ (a/m+1)*m := by
  have z := Nat.mod_add_div a m
  have y := Nat.mod_lt a m0
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a/m) m]
  omega

theorem pending_middle_floor (wide : 16*U.w≤hostOrder b) :
    3*(b:Rat)^2 ≤ (U.pending b:Rat)*(U.middle b:Rat)*(U.v:Rat)*(U.w:Rat) := by
  let N := hostOrder b
  have vw : U.v≤U.w := by have := U.sparse; omega
  have wideV : 16*U.v≤N := by exact Nat.le_trans (Nat.mul_le_mul_left _ vw) wide
  have a := div_le_floor_plus N U.v U.positive.2.1
  have z := div_le_floor_plus N U.w U.positive.2.2.1
  have nrow : 1≤N/U.v := (Nat.le_div_iff_mul_le U.positive.2.1).mpr (by omega)
  have ra : (N/U.v+1)*U.v = U.pending b*U.v+2*U.v := by
    rw [show N/U.v+1=U.pending b+2 from by unfold pending rows; change 1≤hostOrder b/U.v at nrow; unfold N; omega, Nat.add_mul]
  rw [ra] at a
  rw [Nat.add_mul,Nat.one_mul] at z
  have aq : 7*N≤8*(U.pending b*U.v) := by omega
  have zj : 15*N≤16*(U.middle b*U.w) := by change N≤U.middle b*U.w+U.w at z; omega
  have h := Nat.mul_le_mul aq zj
  have h' : 105*(N*N)≤128*(U.pending b*U.middle b*U.v*U.w) := by
    simpa only [show (105:Nat)=7*15 by decide, show (128:Nat)=8*16 by decide,
      Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  have n2 : 2*b≤N := by unfold N hostOrder; omega
  have h2 := Nat.mul_le_mul_left 105 (Nat.mul_le_mul n2 n2)
  have h3 : 420*(b*b)≤128*(U.pending b*U.middle b*U.v*U.w) := by
    apply Nat.le_trans _ h'
    calc
      _ = 105*((2*b)*(2*b)) := by rw [show (420:Nat)=105*(2*2) by decide]; ac_rfl
      _ ≤ _ := h2
  have a3 : 3*(b*b)≤ U.pending b*U.middle b*U.v*U.w := by omega
  simpa only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    using Rat.natCast_le_natCast.mpr a3

def sharedEF (b : Nat) : Rat :=
  (5/2)/((U.v:Rat)*(U.w:Rat)*U.physicalDensity b)

theorem sharedEF_normalized (large : U.threshold≤b) :
    U.sharedEF b*((U.v:Rat)*(U.w:Rat)*U.physicalDensity b)=5/2 := by
  exact Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos
    (Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.2.1))
    (U.path_density_unit large).1))

theorem sharedEF_positive (large : U.threshold≤b) : 0<U.sharedEF b := by
  unfold sharedEF
  exact Rat.mul_pos (by decide +kernel) (Rat.inv_pos.mpr (Rat.mul_pos
    (Rat.mul_pos (Rat.natCast_pos.mpr U.positive.2.1) (Rat.natCast_pos.mpr U.positive.2.2.1))
    (U.path_density_unit large).1))

theorem sharedEF_long (large : U.threshold≤b) {α : Rat} (a : 4/5≤α) :
    16 ≤ (8*(U.v:Rat)*(U.w:Rat))*(U.physicalDensity b*α*U.sharedEF b) := by
  have eq := U.sharedEF_normalized large
  have e : (8*(U.v:Rat)*(U.w:Rat))*(U.physicalDensity b*α*U.sharedEF b)=20*α := by
    calc
      _ = (8*α)*(U.sharedEF b*((U.v:Rat)*(U.w:Rat)*U.physicalDensity b)) := by grind only
      _ = _ := by rw [eq]; grind only
  rw [e]
  exact Rat.le_trans (show (16:Rat)≤20*(4/5) by decide +kernel)
    (Rat.mul_le_mul_of_nonneg_left a (by decide +kernel))

end BHPT.PathCase.StageG.Orders
