module
public import BHPT.NibbleCommonRound

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

theorem dyadic_sub_error_scale (N K : Nat) (z : Rat) (z0 : 0<z) (N0 : 0<N) :
    (dyadicScale N K (z*(N:Rat)) (Rat.mul_pos z0 (Rat.natCast_pos.mpr N0))).scale =
      (dyadicScale N K z z0).scale/(N:Rat) := by
  change (dyadicOrder N K:Rat)/(z*(N:Rat)) = ((dyadicOrder N K:Rat)/z)/(N:Rat)
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

theorem linear_read_budget (M N A W V : Rat) (M0 : 0≤M) (N0 : 0<N)
    (Wle : W≤A) (Vle : W*W*V≤A*N)
    (jump : M*(A/N)≤1/2) (var : 2*M*M*(A/N)≤1/2) :
    (M/N)*W≤1/2 ∧ 2*((M/N)*W)*((M/N)*W)*V≤1/2 := by
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr N0)
  have res := Rat.inv_mul_cancel N (Rat.ne_of_gt N0)
  have q := Rat.mul_le_mul_of_nonneg_left Wle (Rat.mul_nonneg M0 inv)
  have e : (M/N)*A=M*(A/N) := by simp only [Rat.div_def]; grind
  change (M/N)*W≤(M/N)*A at q
  rw [e] at q
  have x := Rat.mul_le_mul_of_nonneg_right Vle (Rat.mul_nonneg inv inv)
  have y : A*N*(N⁻¹*N⁻¹)=A/N := by simp only [Rat.div_def]; grind
  rw [y] at x
  have a := Rat.mul_le_mul_of_nonneg_left x (Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) M0) M0)
  have h : 2*(M/N*W)*(M/N*W)*V=2*M*M*(W*W*V*(N⁻¹*N⁻¹)) := by
    simp only [Rat.div_def]
    grind
  rw [h]
  exact ⟨Rat.le_trans q jump,Rat.le_trans a var⟩

theorem dyadic_loss_half (N K : Nat) (z : Rat) (z0 : 0<z) :
    (dyadicScale N K z z0).loss+(dyadicScale N K z z0).loss=dyadicLoss N K := by
  unfold TailScale.loss dyadicLoss
  rw [dyadic_cost]
  simp only [Rat.div_def]
  grind

theorem dyadic_loss_ok (N K : Nat) (z : Rat) (z0 : 0<z) :
    (dyadicScale N K z z0).loss≤dyadicLoss N K := by
  have c : 0≤(dyadicScale N K z z0).loss := by
    unfold TailScale.loss
    rw [dyadic_cost]
    exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))
  rw [←dyadic_loss_half N K z z0]
  grind

/-- For any fixed tolerance and uniformly bounded local statistic sizes,
the two-stage numerical jump/variance assumptions follow from linear
physical read budgets, at all sufficiently large dyadic orders. -/
theorem dyadic_linear_budget (N K : Nat) (z A W V : Rat) (z0 : 0<z) (A0 : 0≤A)
    (big : 16≤N.log2)
    (large : 4*A*(((K+3:Nat):Rat)/z)≤(N.log2:Rat) ∧
      16*A*(((K+3:Nat):Rat)/z)*(((K+3:Nat):Rat)/z)≤(N.log2:Rat))
    (Wle : W≤A) (Vle : W*W*V≤A*(N:Rat)) :
    let q := dyadicScale N K (z*(N:Rat)) (Rat.mul_pos z0 (Rat.natCast_pos.mpr
      (by have h := Nat.log2_le_self N; omega)));
    q.scale*W≤1/2 ∧ 2*(q.scale*W)*(q.scale*W)*V≤1/2 := by
  have Np : 0<N := by have h := Nat.log2_le_self N; omega
  let q := dyadicScale N K (z*(N:Rat)) (Rat.mul_pos z0 (Rat.natCast_pos.mpr Np))
  change q.scale*W≤1/2 ∧ 2*(q.scale*W)*(q.scale*W)*V≤1/2
  have e : q.scale=(dyadicScale N K z z0).scale/(N:Rat) := dyadic_sub_error_scale N K z z0 Np
  rw [e]
  have h := dyadic_budget N K z A z0 A0 big large
  exact linear_read_budget _ _ A W V (dyadicScale N K z z0).scale0
    (Rat.natCast_pos.mpr Np) Wle Vle h.2.2.1 h.2.2.2

theorem dyadic_inverse_cubic_budget (N K : Nat) (z A W V : Rat) (z0 : 0<z) (A0 : 0≤A)
    (big : 16≤N.log2)
    (large : 4*A*(((K+3:Nat):Rat)/z)≤(N.log2:Rat) ∧
      16*A*(((K+3:Nat):Rat)/z)*(((K+3:Nat):Rat)/z)≤(N.log2:Rat))
    (Wle : W≤A/(N.log2:Rat)^3) (Vle : V≤A/(N.log2:Rat)^3) :
    let q := dyadicScale N K z z0;
    q.scale*W≤1/2 ∧ 2*q.scale*q.scale*V≤1/2 := by
  let q := dyadicScale N K z z0
  change q.scale*W≤1/2 ∧ 2*q.scale*q.scale*V≤1/2
  have h := dyadic_budget N K z A z0 A0 big large
  have e := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat)≤2) q.scale0) q.scale0
  exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_left Wle q.scale0) h.1,
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left Vle e) h.2.1⟩

end BHPT.Nibble
