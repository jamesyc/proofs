module
public import BHPT.NibbleRoundParameters

@[expose] public section

namespace BHPT.Nibble

open Binary Coins

def finalWidth (B D : Nat) (C : Rat) : Rat := 2*C^B*(D:Rat)

/-- The strictly positive rational parameters for the large-order
existence proof. Large-order constants are deliberately not optimized. -/
structure RoundingSchedule (B D : Nat) (C Ucap Tcap η : Rat) where
  J : Nat
  lam : Rat
  surv : Rat
  rowNoise : Rat
  supportNoise : Rat
  mixedNoise : Rat
  J0 : 0<J
  lam0 : 0<lam
  lam1 : lam≤1
  surv0 : 0<surv
  surv1 : surv≤1
  survEq : 1-surv=lam*(1+lam)
  r0 : 0<rowNoise
  u0 : 0<supportNoise
  t0 : 0<mixedNoise
  rowBudget : ∀ j≤J,((j:Rat)*(rowNoise+rowNoise))/residualTime surv B j≤lam
  totalBudget :
    (J:Rat)*(2*mixedNoise+Tcap*energyConstant B C*lam*lam)+
      finalWidth B D C*(surv^J*Ucap+(J:Rat)*supportNoise)≤η

theorem energy_nonneg (B : Nat) (C : Rat) (C0 : 0≤C) : 0≤energyConstant B C := by
  have c0 : 0≤C^B := Rat.pow_nonneg C0
  have b0 : 0≤(B:Rat) := Rat.natCast_nonneg
  have e0 : 0≤1+2*C+8*(B:Rat)*C := Rat.add_nonneg
    (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) C0))
    (Rat.mul_nonneg (Rat.mul_nonneg (by decide) b0) C0)
  unfold energyConstant
  exact Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg b0 c0) e0)
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
      (Rat.mul_nonneg (by decide) (Rat.add_nonneg b0 (by decide))) c0) b0) b0) (by decide))

theorem round_schedule_exists (B D : Nat) (C Ucap Tcap η : Rat)
    (C0 : 0≤C) (U0 : 0≤Ucap) (_T0 : 0≤Tcap) (η0 : 0<η) :
    Nonempty (RoundingSchedule B D C Ucap Tcap η) := by
  let W := finalWidth B D C
  let E := energyConstant B C
  have W0 : 0≤W := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg C0)) Rat.natCast_nonneg
  have E0 : 0≤E := energy_nonneg B C C0
  obtain ⟨L,L4,Lsize⟩ := nat_majorant ((8*(1+W*Ucap))/η)
  have Lp : 0<(L:Rat) := Rat.natCast_pos.mpr (by omega)
  obtain ⟨k,k4,ksize⟩ := nat_majorant ((8*(1+Tcap*E)*(L:Rat))/η)
  have kp : 0<(k:Rat) := Rat.natCast_pos.mpr (by omega)
  let lam := (k:Rat)⁻¹
  have lam0 : 0<lam := Rat.inv_pos.mpr kp
  have lamk : lam*(k:Rat)=1 := Rat.inv_mul_cancel _ (Rat.ne_of_gt kp)
  have lam4 : lam≤1/4 := by
    apply Rat.le_of_mul_le_mul_right _ kp
    rw [lamk]
    have kt : 4≤(k:Rat) := Rat.natCast_le_natCast.mpr (show (4:Nat)≤k from k4)
    have r := Rat.mul_le_mul_of_nonneg_left kt (by grind : (0:Rat)≤1/4)
    grind
  have lam1 : lam≤1 := by grind
  let s := 1-lam*(1+lam)
  have s1 : s≤1 := by
    have h := Rat.mul_nonneg (Rat.le_of_lt lam0) (show 0≤1+lam by grind)
    dsimp [s]
    grind
  have s0 : 0<s := by
    have q := Rat.mul_le_mul_of_nonneg_left lam1 (Rat.le_of_lt lam0)
    dsimp [s]
    grind
  have sd : 1-s=lam*(1+lam) := by dsimp [s]; grind
  let J := L*k
  have J0 : 0<J := Nat.mul_pos (by omega) (by omega)
  have Jp : 0<(J:Rat) := Rat.natCast_pos.mpr J0
  have lj : (J:Rat)*lam=(L:Rat) := by
    dsimp [J]
    rw [Rat.natCast_mul]
    grind
  let qmin := residualTime s B J
  have qp : 0<qmin := Rat.pow_pos s0
  let zr := (lam*qmin)/(2*((J:Rat)+1))
  let zu := η/(8*(1+W)*(J:Rat))
  let zt := η/(16*(J:Rat))
  have rp : 0<2*((J:Rat)+1) := Rat.mul_pos (by decide) (by grind)
  have up : 0<8*(1+W)*(J:Rat) := Rat.mul_pos (Rat.mul_pos (by decide) (by grind)) Jp
  have tp : 0<16*(J:Rat) := Rat.mul_pos (by decide) Jp
  have rz : 0<zr := Rat.mul_pos (Rat.mul_pos lam0 qp) (Rat.inv_pos.mpr rp)
  have uz : 0<zu := Rat.mul_pos η0 (Rat.inv_pos.mpr up)
  have tz : 0<zt := Rat.mul_pos η0 (Rat.inv_pos.mpr tp)
  refine ⟨⟨J,lam,s,zr,zu,zt,J0,lam0,lam1,s0,s1,sd,rz,uz,tz,?_,?_⟩⟩
  · intro j hj
    let q := residualTime s B j
    have qi : 0<q := Rat.pow_pos s0
    have g : qmin≤q := residual_lower B j J hj s s0 s1
    have e : zr*(2*((J:Rat)+1))=lam*qmin := Rat.div_mul_cancel (Rat.ne_of_gt rp)
    have k : (j:Rat)≤(J:Rat)+1 := by
      have h := Rat.natCast_le_natCast.mpr hj
      grind
    have w := Rat.mul_le_mul_of_nonneg_right k (Rat.le_of_lt rz)
    have r := Rat.mul_le_mul_of_nonneg_left g (Rat.le_of_lt lam0)
    change ((j:Rat)*(zr+zr))/q≤lam
    apply Rat.le_of_mul_le_mul_right _ qi
    rw [Rat.div_mul_cancel (Rat.ne_of_gt qi)]
    grind
  · have sq := Rat.mul_nonneg (Rat.le_of_lt lam0) (Rat.le_of_lt lam0)
    have su : s*(1+lam)≤1 := by dsimp [s]; have q := Rat.mul_nonneg sq (Rat.le_of_lt lam0); grind
    have geometric := geometric_decay s lam J s0 (Rat.le_of_lt lam0) su
    rw [lj] at geometric
    have du : W*Ucap*s^J≤η/8 := by
      have ll : 8*(1+W*Ucap)≤(L:Rat)*η := by
        have q := Rat.mul_le_mul_of_nonneg_right Lsize (Rat.le_of_lt η0)
        rwa [Rat.div_mul_cancel (Rat.ne_of_gt η0)] at q
      have pos : 0<1+(L:Rat) := by grind
      have v := Rat.mul_le_mul_of_nonneg_right geometric (Rat.le_of_lt pos)
      rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)] at v
      have w := Rat.mul_le_mul_of_nonneg_left v (Rat.mul_nonneg W0 U0)
      have a := Rat.mul_le_mul_of_nonneg_left ll (Rat.pow_nonneg (n := J) (Rat.le_of_lt s0))
      apply Rat.le_of_mul_le_mul_right _ pos
      have sJ0 : 0≤s^J := Rat.pow_nonneg (Rat.le_of_lt s0)
      grind
    have eT : (J:Rat)*(Tcap*E*lam*lam)≤η/8 := by
      have kk : 8*(1+Tcap*E)*(L:Rat)≤(k:Rat)*η := by
        have h := Rat.mul_le_mul_of_nonneg_right ksize (Rat.le_of_lt η0)
        rwa [Rat.div_mul_cancel (Rat.ne_of_gt η0)] at h
      have w := Rat.mul_le_mul_of_nonneg_right kk (Rat.le_of_lt lam0)
      have v := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤8) (Rat.le_of_lt Lp)) (Rat.le_of_lt lam0)
      have left : (J:Rat)*(Tcap*E*lam*lam)=Tcap*E*(L:Rat)*lam := by
        have e : (J:Rat)*(Tcap*E*lam*lam)=Tcap*E*((J:Rat)*lam)*lam := by grind
        rw [e,lj]
      rw [left]
      apply Rat.le_of_mul_le_mul_right _ (by decide : (0:Rat)<8)
      rw [Rat.div_mul_cancel (by decide)]
      have a : (k:Rat)*η*lam=η := by
        calc
          _ = η*(lam*(k:Rat)) := by grind
          _ = _ := by rw [lamk,Rat.mul_one]
      have b : 8*(1+Tcap*E)*(L:Rat)*lam =
          (((Tcap*E)*(L:Rat)*lam)*8)+(8*(L:Rat)*lam) := by grind
      rw [a,b] at w
      have mono := rat_add_le (Rat.le_refl (a := (((Tcap*E)*(L:Rat)*lam)*8))) v
      rw [Rat.add_zero] at mono
      exact Rat.le_trans mono w
    have dT : (J:Rat)*(2*zt)=η/8 := by
      have u := Rat.div_mul_cancel (a := η) (Rat.ne_of_gt tp)
      change zt*(16*(J:Rat))=η at u
      have one : ((8:Rat)⁻¹)*8=1 := Rat.inv_mul_cancel _ (by decide)
      have eq : η/8*8=η := Rat.div_mul_cancel (by decide)
      grind
    have dU : W*(J:Rat)*zu≤η/8 := by
      have u := Rat.div_mul_cancel (a := η) (Rat.ne_of_gt up)
      change zu*(8*(1+W)*(J:Rat))=η at u
      have eq : η/8*8=η := Rat.div_mul_cancel (by decide)
      have m := Rat.mul_nonneg (Rat.le_of_lt Jp) (Rat.le_of_lt uz)
      grind
    change (J:Rat)*(2*zt+Tcap*E*lam*lam)+W*(s^J*Ucap+(J:Rat)*zu)≤η
    grind

end BHPT.Nibble
