module
public import BHPT.PathDArmDrawFinite

@[expose] public section

namespace BHPT.PathCase.StageG.Orders
open BHPT.SmallCore BHPT.AtomPrep BHPT.Nibble Engine
variable {c d k b : Nat} (U : Orders c d k) (large : U.threshold≤b)

theorem prior_unit : (U.armNominal large).prior≤1 := by
  let M := U.armNominal large
  have bn : 0<b := M.bn
  have n0 : 0<hostOrder b := by unfold hostOrder; omega
  have n3 : hostOrder b≤3*b := by unfold hostOrder; omega
  have qle : U.pending b≤U.rows b := Nat.sub_le _ _
  have sl := (U.rounds b).1
  have lim : (U.slack b+2*U.pending b)*b + (4*U.pending b)*hostOrder b≤(2*U.slack b)*b := by
    have h := Nat.mul_le_mul_left (4*U.pending b) n3
    have e : (4*U.pending b)*(3*b) = (12*U.pending b)*b := by
      calc
        _ = (4*3)*(U.pending b*b) := by ac_rfl
        _ = _ := (Nat.mul_assoc ..).symm
    rw [e] at h
    have j := Nat.mul_le_mul_right b (show
      (U.slack b+2*U.pending b)+(12*U.pending b)≤2*U.slack b by omega)
    rw [Nat.add_mul] at j
    omega
  have b0 := M.b0
  have npos := Rat.natCast_pos.mpr n0
  have slotE : M.openFinal*(hostOrder b:Rat) = ((U.slack b+2*U.pending b:Nat):Rat) := ratio_value n0
  have x : M.prior*(hostOrder b:Rat)*(b:Rat) ≤ (2*(U.slack b:Rat))*(b:Rat) := by
    have h := M.terminals
    have id : M.prior=M.openFinal+4*M.terminal := by unfold Arm.Nominal.prior Arm.Nominal.vacancy; grind only
    rw [id,Rat.add_mul,Rat.add_mul,slotE]
    have k : 4*M.terminal*(hostOrder b:Rat)*(b:Rat) =
        (4*(U.pending b:Rat))*(hostOrder b:Rat) := by
      rw [show 4*M.terminal*(hostOrder b:Rat)*(b:Rat)=
          4*(M.terminal*(b:Rat))*(hostOrder b:Rat) by grind only]
      exact congrArg (fun x : Rat=>4*x*(hostOrder b:Rat)) h
    rw [k]
    simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr lim
  have z := Rat.le_of_mul_le_mul_right x b0
  have t := (U.stocks large).available
  have upper : 2*(U.slack b:Rat)≤(hostOrder b:Rat) := by
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr t
  exact Rat.le_of_mul_le_mul_right (by rw [Rat.one_mul]; exact Rat.le_trans z upper) npos

theorem prior_floor : 1≤(U.armNominal large).prior*(2*(U.u:Rat)) := by
  let M := U.armNominal large
  have n0 : 0<hostOrder b := by unfold hostOrder; omega
  have npos := Rat.natCast_pos.mpr n0
  have e : M.openFinal*(hostOrder b:Rat)=((U.slack b+2*U.pending b:Nat):Rat) := ratio_value n0
  have h := Rat.natCast_le_natCast.mpr (U.stocks large).slack
  simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_add] at e h
  have w := M.terminal_nonneg
  have v : M.prior = M.openFinal+4*M.terminal := by
    unfold Arm.Nominal.prior Arm.Nominal.vacancy
    grind only
  have low := Rat.mul_le_mul_of_nonneg_right (by grind only : M.openFinal≤M.prior) (Rat.le_of_lt npos)
  apply Rat.le_of_mul_le_mul_right _ npos
  rw [Rat.one_mul]
  have op : 0≤(2:Rat)*(U.u:Rat) := Rat.mul_nonneg (by decide) Rat.natCast_nonneg
  have q := Rat.natCast_nonneg (a:=U.pending b)
  have h2 : (U.slack b:Rat)≤M.openFinal*(hostOrder b:Rat) := by
    rw [e]
    grind only
  calc
    _ ≤ (2*(U.u:Rat))*(U.slack b:Rat) := h
    _ ≤ (2*(U.u:Rat))*(M.openFinal*(hostOrder b:Rat)) := Rat.mul_le_mul_of_nonneg_left h2 op
    _ ≤ (2*(U.u:Rat))*(M.prior*(hostOrder b:Rat)) := Rat.mul_le_mul_of_nonneg_left low op
    _ = _ := by change _ = M.prior*(2*(U.u:Rat))*(hostOrder b:Rat); grind only

theorem terminal_small : (U.armNominal large).terminal≤(U.armNominal large).prior^2/2 := by
  let M := U.armNominal large
  have bn : 0<b := M.bn
  have N3 : hostOrder b≤3*b := by unfold hostOrder; omega
  have v0 := Rat.natCast_pos.mpr U.positive.2.1
  have qle : (U.pending b)*U.v≤hostOrder b := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.sub_le (U.rows b) 1)) (Nat.div_mul_le_self ..)
  have small : M.terminal*(U.v:Rat)≤3 := by
    apply Rat.le_of_mul_le_mul_right _ M.b0
    have ht := M.terminals
    change M.terminal*(U.v:Rat)*(b:Rat)≤3*(b:Rat)
    rw [show M.terminal*(U.v:Rat)*(b:Rat)=M.terminal*(b:Rat)*(U.v:Rat) by grind only]
    change M.terminal*(M.b:Rat)*(U.v:Rat)≤_
    rw [ht]
    change (U.pending b:Rat)*(U.v:Rat)≤3*(b:Rat)
    simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using
      (Rat.natCast_le_natCast.mpr (Nat.le_trans qle N3))
  have p := U.prior_floor large
  have f := M.prior_pos
  have X0 : 0≤M.prior*(2*(U.u:Rat)) :=
    Rat.mul_nonneg (Rat.le_of_lt f) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
  change 1≤M.prior*(2*(U.u:Rat)) at p
  have hp := Rat.mul_le_mul_of_nonneg_left p X0
  rw [Rat.mul_one] at hp
  have sq := Rat.le_trans p hp
  have inv := Rat.natCast_le_natCast.mpr U.rare
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at inv
  have wi := Rat.mul_le_mul_of_nonneg_left inv (Rat.pow_nonneg (n:=2) (Rat.le_of_lt f))
  rw [Rat.pow_succ,Rat.pow_one] at wi
  have h : 100≤(M.prior*M.prior)*(U.v:Rat) := by
    have e := Rat.mul_le_mul_of_nonneg_left sq (by decide : (0:Rat)≤100)
    grind only
  change M.terminal≤M.prior^2/2
  apply Rat.le_of_mul_le_mul_right _ v0
  simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
  have r := Rat.mul_le_mul_of_nonneg_right h (by decide +kernel : (0:Rat)≤2⁻¹)
  grind only

end BHPT.PathCase.StageG.Orders
