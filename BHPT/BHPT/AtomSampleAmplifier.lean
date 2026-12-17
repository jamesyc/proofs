module
public import BHPT.AtomSampleScale

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g c : Nat}

/-- A single deterministic upper bound for all six literal read
multipliers (width and total in each of the three coin layers). -/
def bulkReadAmplifier (t c D n d : Nat) : Nat :=
  (t+1)*(c+1)*(2*(D+1)^(4*(n*(d+1)+1)))*(2*2^n+1)^(n*(d+1)+2)

theorem bulk_read_amplifier_pos (t c D n d : Nat) : 0<bulkReadAmplifier t c D n d := by
  unfold bulkReadAmplifier
  exact Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))))
    (Nat.pow_pos (Nat.succ_pos _))

theorem bulk_read_amplifier_bounds (t c D n d : Nat) :
    let A := bulkReadAmplifier t c D n d
    t*2≤A ∧ t*(c+1)≤A ∧
      t*(2*(D+1)^2)≤A ∧ t*(2*((D+1)^2)^2)≤A ∧
      t*(2*(D+1)^(2*(n*(d+1))+1))≤A ∧
      t*(2^n*(copyConeBudget (2^n) n d*(2*2^n)))≤A := by
  let r := n*(d+1)
  let X := (t+1)*(c+1)
  let Y := 2*(D+1)^(4*(r+1))
  let Z := (2*2^n+1)^(r+2)
  change t*2≤X*Y*Z ∧ t*(c+1)≤X*Y*Z ∧ t*(2*(D+1)^2)≤X*Y*Z ∧
    t*(2*((D+1)^2)^2)≤X*Y*Z ∧ t*(2*(D+1)^(2*r+1))≤X*Y*Z ∧
    t*(2^n*(copyConeBudget (2^n) n d*(2*2^n)))≤X*Y*Z
  have X0 : 0<X := Nat.mul_pos (by omega) (by omega)
  have Y0 : 0<Y := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have Z0 : 0<Z := Nat.pow_pos (by omega)
  have tX : t≤X := Nat.le_trans (by omega : t≤t+1) (Nat.le_mul_of_pos_right _ (by omega))
  have y {k : Nat} (h : k≤4*(r+1)) : t*(2*(D+1)^k)≤X*Y*Z :=
    Nat.le_trans (Nat.mul_le_mul tX
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h))) (Nat.le_mul_of_pos_right _ Z0)
  have flat : 2*((D+1)^2)^2=2*(D+1)^4 := by rw [←Nat.pow_mul]
  refine ⟨?_,?_,y (by omega),?_,y (by omega),?_⟩
  · simpa only [Nat.pow_zero,Nat.mul_one] using (y (k := 0) (by omega))
  · have h := Nat.mul_le_mul_right (c+1) (show t≤t+1 by omega)
    exact Nat.le_trans h (Nat.le_trans (Nat.le_mul_of_pos_right X Y0) (Nat.le_mul_of_pos_right _ Z0))
  · rw [flat]
    exact y (by omega)
  · have base0 : 0<2*2^n+1 := by omega
    have q : 2^n≤2*2^n+1 := by omega
    have qq : 2*2^n≤2*2^n+1 := by omega
    have inZ : 2^n*(copyConeBudget (2^n) n d*(2*2^n))≤Z := by
      calc
        _ ≤ (2*2^n+1)*((2*2^n+1)^r*(2*2^n+1)) :=
          Nat.mul_le_mul q (Nat.mul_le_mul_left _ qq)
        _ = Z := by simp only [Z,Nat.pow_succ]; ac_rfl
    exact Nat.mul_le_mul (Nat.le_trans tX (Nat.le_mul_of_pos_right X Y0)) inZ

private theorem nat_div_nonneg (v0 : 0<v) (a : Nat) : 0≤(a:Rat)/(v:Rat) :=
  Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))

private theorem width_from_normalized (J : AtomTupleForecast v g c) (v0 : 0<v) (M A b : Nat)
    (norm : ((v^J.free:Nat):Rat)*J.range≤(M:Rat)) (cap : b≤A) :
    (((b*v^(J.free-1):Nat):Rat)*J.range)≤((A*M:Nat):Rat)/(v:Rat) := by
  have nz := Rat.ne_of_gt (Rat.natCast_pos.mpr v0)
  have d : J.free=(J.free-1)+1 := by have e := J.freePos; omega
  have eq : (v^J.free:Nat)=v^(J.free-1)*v := by
    exact d ▸ (Nat.pow_succ v (J.free-1))
  rw [eq,Rat.natCast_mul] at norm
  rw [Rat.natCast_mul]
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr v0)
  rw [Rat.div_mul_cancel nz,Rat.natCast_mul]
  have h := Rat.mul_le_mul_of_nonneg_left norm (show 0≤(b:Rat) from Rat.natCast_nonneg)
  have k := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cap)
    (show 0≤(M:Rat) from Rat.natCast_nonneg)
  grind

private theorem total_from_normalized (J : AtomTupleForecast v g c) (M A b : Nat)
    (norm : ((v^J.free:Nat):Rat)*J.range≤(M:Rat)) (cap : b≤A) :
    (((v^J.free*b:Nat):Rat)*J.range)≤((A*M:Nat):Rat) := by
  rw [Rat.natCast_mul,Rat.natCast_mul]
  have h := Rat.mul_le_mul_of_nonneg_left norm (show 0≤(b:Rat) from Rat.natCast_nonneg)
  have q := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cap)
    (show 0≤(M:Rat) from Rat.natCast_nonneg)
  grind

theorem actual_tuple_read_credits_fit (J : AtomTupleForecast v g c) (v0 : 0<v)
    (D n d M : Nat) (M0 : 0<M) (norm : ((v^J.free:Nat):Rat)*J.range≤(M:Rat))
    (small : bulkReadAmplifier J.tags.length c D n d*M≤sampleScale v) :
    TupleCreditFits (sampleScale v) (J.widthCap D (M:Rat),J.totalCap D (M:Rat)) ∧
    TupleCreditFits (sampleScale v) J.colorCredit ∧
    TupleCreditFits (sampleScale v) (J.mergeCredit n d D) := by
  let A := bulkReadAmplifier J.tags.length c D n d
  let P := A*M
  have P0 : 0<P := Nat.mul_pos (bulk_read_amplifier_pos ..) M0
  obtain ⟨cW,cT,oW,oT,mW,mT⟩ := bulk_read_amplifier_bounds J.tags.length c D n d
  have finish := sample_amplification_fits v P v0 P0 small
  refine ⟨?_,?_,?_⟩
  · apply finish _ _
    · unfold AtomTupleForecast.totalCap
      exact Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
    · unfold AtomTupleForecast.widthCap
      rw [show (P:Rat)=(A:Rat)*(M:Rat) from Rat.natCast_mul _ _]
      exact Rat.mul_le_mul_of_nonneg_right
        (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr oW) Rat.natCast_nonneg)
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
    · unfold AtomTupleForecast.totalCap
      rw [show (P:Rat)=(A:Rat)*(M:Rat) from Rat.natCast_mul _ _]
      exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr oT) Rat.natCast_nonneg
  · apply finish _ _
    · exact Rat.mul_nonneg Rat.natCast_nonneg J.range0
    · exact width_from_normalized J v0 M A _ norm cW
    · exact total_from_normalized J M A _ norm cT
  · apply finish _ _
    · exact Rat.mul_nonneg Rat.natCast_nonneg J.range0
    · exact width_from_normalized J v0 M A _ norm mW
    · exact total_from_normalized J M A _ norm mT

end BHPT.AtomPrep.PinMerge
