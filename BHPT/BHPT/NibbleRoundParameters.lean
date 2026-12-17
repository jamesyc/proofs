module
public import BHPT.NibbleFractionalCertificates

@[expose] public section

namespace BHPT.Nibble

open Binary Coins

theorem cube_le_for_log (A δ : Rat) (_A0 : 0≤A) (d0 : 0<δ) :
    ∃ N₀ : Nat,∀ N≥N₀, 16≤N.log2 ∧ A/(N.log2:Rat)^3≤δ := by
  obtain ⟨J,hJ⟩ := eventually_bin (A/δ)
  refine ⟨J,fun N hN => ?_⟩
  obtain ⟨b,h⟩ := hJ N hN
  refine ⟨b,?_⟩
  let q := (N.log2:Rat)
  have q1 : 1≤q := Rat.natCast_le_natCast.mpr (show 1≤N.log2 by omega)
  have qp : 0<q := by grind
  have cub : q≤q^3 := by
    have q0 := Rat.le_of_lt qp
    have q2 := Rat.mul_le_mul_of_nonneg_right q1 q0
    have q3 := Rat.mul_le_mul_of_nonneg_right q1 (Rat.mul_nonneg q0 q0)
    rw [Rat.one_mul] at q2 q3
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    exact Rat.le_trans q2 (by simpa only [Rat.mul_assoc] using q3)
  have p3 := Rat.pow_pos (n := 3) qp
  have a : A≤δ*q := by
    have t := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt d0)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt d0),Rat.mul_comm q δ] at t
    exact t
  have c := Rat.le_trans a (Rat.mul_le_mul_of_nonneg_left cub (Rat.le_of_lt d0))
  apply Rat.le_of_mul_le_mul_right _ p3
  change A/q^3*q^3≤δ*q^3
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt p3)]

theorem nat_majorant (A : Rat) : ∃ M : Nat, 4≤M ∧ A≤(M:Rat) := by
  let M := 4+A.ceil.toNat
  have h : A.ceil≤(M:Int) := by dsimp [M]; omega
  exact ⟨M,by dsimp [M]; omega,Rat.le_trans Rat.le_ceil (by
    rw [←Rat.intCast_natCast,Rat.intCast_le_intCast]
    exact h)⟩

theorem rat_pow_le_one {s : Rat} (s0 : 0≤s) (s1 : s≤1) (n : Nat) : s^n≤1 := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    have h := Rat.mul_le_mul_of_nonneg_right ih s0
    rw [Rat.one_mul] at h
    rw [Rat.pow_succ]
    exact Rat.le_trans h s1

theorem residual_lower (B i j : Nat) (h : i≤j) (s : Rat) (p0 : 0<s) (p1 : s≤1) :
    residualTime s B j≤residualTime s B i := by
  have nd : (B-1)*i≤(B-1)*j := Nat.mul_le_mul_left _ h
  obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le nd
  unfold residualTime
  rw [e,←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add (Rat.ne_of_gt p0),Rat.zpow_natCast,Rat.zpow_natCast]
  simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (rat_pow_le_one (Rat.le_of_lt p0) p1 z)
    (Rat.pow_nonneg (Rat.le_of_lt p0))

/-- A fixed number of moderately aggressive rounds removes an arbitrarily
large proportion of active resources. The proof is Bernoulli and uses
only a rational comparison factor, not a formal real exponential. -/
theorem geometric_decay (s lam : Rat) (J : Nat) (s0 : 0<s) (lam0 : 0≤lam)
    (contract : s*(1+lam)≤1) : s^J≤1/(1+(J:Rat)*lam) := by
  have p : 0<1+lam := by grind
  have q : 0<1+(J:Rat)*lam := by
    have z := Rat.mul_nonneg (Rat.natCast_nonneg : 0≤(J:Rat)) lam0
    grind
  have e : s^J*(1+lam)^J≤1 := by
    induction J with
    | zero => simp only [Rat.pow_zero,Rat.mul_one,Rat.le_refl]
    | succ J ih =>
      have c : 0≤s*(1+lam) := Rat.mul_nonneg (Rat.le_of_lt s0) (Rat.le_of_lt p)
      have pred : 0<1+(J:Rat)*lam := by
        have t := Rat.mul_nonneg (Rat.natCast_nonneg : 0≤(J:Rat)) lam0
        grind
      have a := Rat.mul_le_mul_of_nonneg_right (ih pred) c
      rw [Rat.one_mul] at a
      have t := Rat.le_trans a contract
      rw [Rat.pow_succ,Rat.pow_succ]
      grind
  have a := RatBounds.power_lower J lam0
  have m := Rat.mul_le_mul_of_nonneg_left a (Rat.pow_nonneg (Rat.le_of_lt s0) (n := J))
  apply Rat.le_of_mul_le_mul_right _ q
  rw [Rat.div_mul_cancel (Rat.ne_of_gt q)]
  exact Rat.le_trans m e

theorem loss_quadratic (B : Nat) (C s lam : Rat) (C0 : 0≤C) (s1 : s≤1)
    (lam0 : 0≤lam) (lam1 : lam≤1) (sd : 1-s=lam*(1+lam)) :
    step_linear_loss B C s lam lam lam≤(1+2*C+8*(B:Rat)*C)*lam*lam := by
  have dr : 0≤1-s := by grind
  have mul := Rat.mul_le_mul_of_nonneg_left lam1 lam0
  have loss : (1-s)≤2*lam := by rw [sd]; grind
  have both := RatBounds.square_mono dr loss
  have all := Rat.mul_le_mul_of_nonneg_left both (Rat.mul_nonneg (Rat.natCast_nonneg : 0≤(B:Rat))
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) C0))
  unfold step_linear_loss
  grind

def energyConstant (B : Nat) (C : Rat) : Rat :=
  (B:Rat)*C^B*(1+2*C+8*(B:Rat)*C)+2*((B:Rat)+1)*C^B*(B:Rat)*(B:Rat)*12

theorem drift_quadratic (B : Nat) (C s lam p : Rat) (C0 : 0≤C) (s1 : s≤1)
    (lam0 : 0≤lam) (lam1 : lam≤1) (pd : p≤lam*lam)
    (sd : 1-s=lam*(1+lam)) :
    driftAllowance B C (step_linear_loss B C s lam lam lam) (step_pair_loss s p)≤energyConstant B C*lam*lam := by
  have q0 : 0≤1-s := by grind
  have mul := Rat.mul_le_mul_of_nonneg_left lam1 lam0
  have u : 1-s≤2*lam := by rw [sd]; grind
  have h := RatBounds.square_mono q0 u
  have v : step_pair_loss s p≤12*lam*lam := by
    have d := Rat.mul_le_mul_of_nonneg_left pd (by decide : (0:Rat)≤8)
    unfold step_pair_loss
    grind
  have L := loss_quadratic B C s lam C0 s1 lam0 lam1 sd
  have c0 : 0≤C^B := Rat.pow_nonneg C0
  have b0 : 0≤(B:Rat) := Rat.natCast_nonneg
  have b1 : 0≤(B:Rat)+1 := Rat.add_nonneg b0 (by decide)
  have a := Rat.mul_le_mul_of_nonneg_left L (Rat.mul_nonneg b0 c0)
  have z := Rat.mul_le_mul_of_nonneg_left v (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) b1) c0) b0) b0)
  unfold driftAllowance energyConstant
  grind

end BHPT.Nibble
