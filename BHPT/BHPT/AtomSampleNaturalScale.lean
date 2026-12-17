module
public import BHPT.AtomSampleAmplifier

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

private theorem times_pow_two (n : Nat) : 2*2^n+1≤2^(n+2) := by
  have p : 0<2^n := Nat.pow_pos (by decide)
  rw [Nat.pow_add]
  omega

/-- The actual three-layer read amplification, including the dyadic
copy cone, is at most a fixed power of the log-log scale in its binary
exponent. Only the powers of the structural bounds, not the host
order or the individual tuple list, enter this comparison. -/
theorem bulk_read_amplifier_log (t c D n d M z : Nat) (z0 : 0<z)
    (tB : t+1≤2^z) (cB : c+1≤2^z) (DB : D+1≤2^z)
    (nB : n≤z) (dB : d+1≤z) (MB : M≤2^z) :
    bulkReadAmplifier t c D n d*M≤2^(30*z^3) := by
  let r := n*(d+1)
  have rB : r≤z*z := Nat.mul_le_mul nB dB
  have zS : 1≤z*z := Nat.mul_pos z0 z0
  have zC : z≤z^3 := by
    calc
      z = z^1 := (Nat.pow_one _).symm
      _ ≤ z^3 := Nat.pow_le_pow_right z0 (by decide)
  have zC0 : 1≤z^3 := by omega
  have hY : z*(4*(r+1))≤8*z^3 := by
    have a : r+1≤2*(z*z) := by omega
    calc
      _ ≤ z*(4*(2*(z*z))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a)
      _ = _ := by
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
        rw [show (8:Nat)=4*2 by decide]
        ac_rfl
  have hZ : (z+2)*(r+2)≤9*z^3 := by
    have a : z+2≤3*z := by omega
    have b : r+2≤3*(z*z) := by omega
    calc
      _ ≤ (3*z)*(3*(z*z)) := Nat.mul_le_mul a b
      _ = _ := by
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
        rw [show (9:Nat)=3*3 by decide]
        ac_rfl
  have Y : (D+1)^(4*(r+1))≤2^(z*(4*(r+1))) := by
    rw [Nat.pow_mul 2]
    exact Nat.pow_le_pow_left DB _
  have Z : (2*2^n+1)^(r+2)≤2^((z+2)*(r+2)) := by
    rw [Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.le_trans (times_pow_two n)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega))) _
  change (t+1)*(c+1)*(2*(D+1)^(4*(r+1)))*(2*2^n+1)^(r+2)*M≤_
  calc
    _ ≤ 2^z*2^z*(2*2^(z*(4*(r+1))))*2^((z+2)*(r+2))*2^z :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul tB cB)
        (Nat.mul_le_mul_left _ Y)) Z) MB
    _ = 2^(z+z+(1+z*(4*(r+1)))+(z+2)*(r+2)+z) := by
      simp only [Nat.pow_add,Nat.pow_one]
    _ ≤ 2^(30*z^3) := Nat.pow_le_pow_right (by decide) (by omega)

theorem eventual_actual_bulk_read_amplifier (C j : Nat) (C0 : 0<C) :
    ∃ v₀ : Nat,∀ v≥v₀,∀ (t c D n d M : Nat),
      let z := C*(v.log2.log2+1)^j
      t+1≤2^z→c+1≤2^z→D+1≤2^z→n≤z→d+1≤z→M≤2^z→
      bulkReadAmplifier t c D n d*M≤sampleScale v := by
  obtain ⟨v₀,h⟩ := eventual_common_amplification (30*C^3) (j*3)
  refine ⟨v₀,?_⟩
  intro v hv t c D n d M z a b c₁ d₁ e f
  have q := bulk_read_amplifier_log t c D n d M z (Nat.mul_pos C0 (Nat.pow_pos (by omega)))
    a b c₁ d₁ e f
  apply Nat.le_trans q
  have hZ : 30*z^3=30*C^3*(v.log2.log2+1)^(j*3) := by
    unfold z
    rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc]
  rw [hZ]
  exact h v hv

end BHPT.AtomPrep.PinMerge
