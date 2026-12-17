module
public import BHPT.AtomFullTagRows
public import BHPT.AtomPolylogGeometry

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble

def sampleScale (v : Nat) : Nat := 2^(v.log2/4)

theorem sample_scale_pos (v : Nat) : 0<sampleScale v := Nat.pow_pos (by decide)

theorem sample_scale_fourth (v : Nat) (v0 : 0<v) : (sampleScale v)^4≤v := by
  unfold sampleScale
  rw [←Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.div_mul_le_self v.log2 4))
    (Nat.log2_self_le (by omega))

theorem sample_scale_cover (v : Nat) (large : 16≤v) : v≤(sampleScale v)^8 := by
  have nz : v≠0 := by omega
  have lg := (Nat.le_log2 nz).mpr (show 2^4≤v from large)
  have upper : v<2^(v.log2+1) := by
    by_cases e : v<2^(v.log2+1)
    · exact e
    · have f := (Nat.le_log2 nz).mpr (show 2^(v.log2+1)≤v by omega)
      omega
  unfold sampleScale
  rw [←Nat.pow_mul]
  exact Nat.le_trans (Nat.le_of_lt upper)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

def sampleScaleCutoff (Q₀ : Nat) : Nat := 2^(4*Q₀)

theorem sample_scale_from_cutoff (Q₀ : Nat) :
    ∀ v≥sampleScaleCutoff Q₀,Q₀≤sampleScale v := by
  intro v z
  change 2^(4*Q₀)≤v at z
  have pos : 0<2^(4*Q₀) := Nat.pow_pos (by decide)
  have nz : v≠0 := by omega
  have q := (Nat.le_log2 nz).mpr z
  have c : Q₀≤v.log2/4 := by omega
  exact Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := Q₀)))
    (Nat.pow_le_pow_right (by decide : 0<2) c)

theorem eventual_sample_scale (Q₀ : Nat) : ∃ v₀ : Nat,∀ v≥v₀,Q₀≤sampleScale v :=
  ⟨sampleScaleCutoff Q₀,sample_scale_from_cutoff Q₀⟩

def commonAmplificationCutoff (C j : Nat) : Nat := loglogCutoff (4*C) j

theorem common_amplification_from_cutoff (C j : Nat) :
    ∀ v≥commonAmplificationCutoff C j,2^(C*(v.log2.log2+1)^j)≤sampleScale v := by
  intro v hv
  have k := loglog_polynomial_below (4*C) j v hv
  have e : 4*C*(v.log2.log2+1)^j=4*(C*(v.log2.log2+1)^j) := Nat.mul_assoc ..
  rw [e] at k
  exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)

theorem eventual_common_amplification (C j : Nat) :
    ∃ v₀ : Nat,∀ v≥v₀,2^(C*(v.log2.log2+1)^j)≤sampleScale v :=
  ⟨commonAmplificationCutoff C j,common_amplification_from_cutoff C j⟩

theorem sample_scale_test_count (v T K : Nat) (vG : 16≤v) (n : T≤v^K) :
    T≤(sampleScale v)^(8*K) :=
  Nat.le_trans n (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (sample_scale_cover v vG) _)

private theorem symm_ratio_bound (v Q N : Nat) (v0 : 0<v) (Q0 : 0<Q)
    (b : Q*N≤v) : (N:Rat)/(v:Rat)≤1/(Q:Rat) := by
  have vn := Rat.ne_of_gt (Rat.natCast_pos.mpr v0)
  have qn := Rat.ne_of_gt (Rat.natCast_pos.mpr Q0)
  have w := Rat.div_mul_cancel (a := (N:Rat)) vn
  have z := Rat.div_mul_cancel (a := (1:Rat)) qn
  have a : (Q:Rat)*(N:Rat)≤(v:Rat) := by
    exact Rat.natCast_mul Q N ▸ Rat.natCast_le_natCast.mpr b
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos (Rat.natCast_pos.mpr v0) (Rat.natCast_pos.mpr Q0))
  grind

/-- The width and squared-influence tests use the same common
amplification, with no dependence on how many tuples a row actually
has after imposing its legal exclusions. -/
theorem common_amplification_fits (v Q P : Nat) (v0 : 0<v) (Q0 : 0<Q) (P0 : 0<P)
    (budget : Q*P*P≤v) (W T : Rat) (T0 : 0≤T)
    (Wcap : W≤(P:Rat)/(v:Rat)) (Tcap : T≤(P:Rat)) :
    TupleCreditFits Q (W,T) := by
  have a : Q*P≤Q*P*P := Nat.le_mul_of_pos_right _ P0
  have b := symm_ratio_bound v Q P v0 Q0 (Nat.le_trans a budget)
  have h := Rat.mul_le_mul_of_nonneg_right Wcap T0
  have q0 : 0≤(P:Rat)/(v:Rat) :=
    Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  have h₂ := Rat.mul_le_mul_of_nonneg_left Tcap q0
  have c : Q*(P*P)≤v := by rwa [←Nat.mul_assoc]
  have q := symm_ratio_bound v Q (P*P) v0 Q0 c
  rw [Rat.natCast_mul] at q
  simp only [Rat.div_def] at h₂ q
  exact ⟨Rat.le_trans Wcap b,Rat.le_trans h (Rat.le_trans h₂ (by grind))⟩

theorem sample_amplification_fits (v P : Nat) (v0 : 0<v) (P0 : 0<P)
    (small : P≤sampleScale v) (W T : Rat) (T0 : 0≤T)
    (Wcap : W≤(P:Rat)/(v:Rat)) (Tcap : T≤(P:Rat)) :
    TupleCreditFits (sampleScale v) (W,T) := by
  apply common_amplification_fits v (sampleScale v) P v0 (sample_scale_pos v) P0 _ W T T0 Wcap Tcap
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left (sampleScale v) small) small
  have d : sampleScale v * sampleScale v * sampleScale v≤(sampleScale v)^4 := by
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using
      (Nat.pow_le_pow_right (sample_scale_pos v) (show 3≤4 by decide))
  exact Nat.le_trans c (Nat.le_trans d (sample_scale_fourth v v0))

end BHPT.AtomPrep.PinMerge
