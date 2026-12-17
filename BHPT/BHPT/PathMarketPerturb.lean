module
public import BHPT.PathCRosterEnvelope

@[expose] public section

/-! Small rational pool windows perturb all D/E lock prices by
a single relative factor. The proof uses exponent at most six,
which covers both the three-position D and six-position E menu. -/
namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine

theorem path_pow_band {ε : Rat} (e0 : 0≤ε) (e16 : ε≤1/16) (k : Nat) (k6 : k≤6) :
    1-(k:Rat)*ε≤(1-ε)^k ∧ (1+ε)^k≤1+2*(k:Rat)*ε := by
  induction k with
  | zero => simp [Rat.sub_eq_add_neg,Rat.add_zero]
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih (by omega)
    have a0 : 0≤1-ε := by grind only
    have b0 : 0≤1+ε := by grind only
    have t := Rat.mul_le_mul_of_nonneg_right lo a0
    have w := Rat.mul_le_mul_of_nonneg_right hi b0
    have k0 := Rat.natCast_nonneg (a:=k)
    have kk : (k:Rat)≤6 := Rat.natCast_le_natCast.mpr (show k≤6 by omega)
    have u := Rat.mul_nonneg k0 (Rat.mul_nonneg e0 e0)
    have h := Rat.mul_le_mul_of_nonneg_right e16 (Rat.mul_nonneg (by decide : (0:Rat)≤2) k0)
    have c := Rat.mul_le_mul_of_nonneg_left kk (by decide +kernel : (0:Rat)≤(1/16)*2)
    have top : (1/16:Rat)*2*6≤1 := by decide +kernel
    have den := Rat.mul_le_mul_of_nonneg_right (show 2*(k:Rat)*ε≤1 by grind only) e0
    rw [Rat.one_mul] at den
    simp only [Rat.pow_succ]
    have j : ((k+1:Nat):Rat)=(k:Rat)+1 := Rat.natCast_add _ _
    rw [j]
    constructor <;> grind only

theorem path_pow_monotone {ε : Rat} (e0 : 0≤ε) (e16 : ε≤1/16) (k : Nat) :
    (1-ε)^k≤1 ∧ 1≤(1+ε)^k := by
  have f : 0≤1-ε := by grind only
  have g : 0≤1+ε := by grind only
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Rat.pow_succ]
    have a := Rat.mul_le_mul_of_nonneg_right ih.1 f
    have b := Rat.mul_le_mul_of_nonneg_right ih.2 g
    rw [Rat.one_mul] at a b
    exact ⟨Rat.le_trans a (by grind only),Rat.le_trans (by grind only) b⟩

theorem path_lock_factors {ε : Rat} (e0 : 0≤ε) (e16 : ε≤1/16) (k n : Nat)
    (k6 : k≤6) (nk : n≤k) :
    1-18*ε≤(1-ε)^(k-n)/(1+ε)^k ∧
      (1+ε)^(k-n)/(1-ε)^k≤1+36*ε := by
  have lo1 : 0<1-ε := by grind only
  have hi1 : 0<1+ε := by grind only
  have loP : 0<(1-ε)^k := Rat.pow_pos lo1
  have hiP : 0<(1+ε)^k := Rat.pow_pos hi1
  have lo := path_pow_band e0 e16 (k-n) (by omega)
  have hi := path_pow_band e0 e16 k k6
  have ki : (k:Rat)≤6 := Rat.natCast_le_natCast.mpr k6
  have ni : ((k-n:Nat):Rat)≤6 := Rat.natCast_le_natCast.mpr (show k-n≤6 by omega)
  have p := Rat.mul_le_mul_of_nonneg_right ki e0
  have q := Rat.mul_le_mul_of_nonneg_right ni e0
  have hiU : (1+ε)^k≤1+12*ε := Rat.le_trans hi.2 (by grind only)
  have loL : 1-6*ε≤(1-ε)^(k-n) := Rat.le_trans (by grind only) lo.1
  have loU : (1+ε)^(k-n)≤1+12*ε := Rat.le_trans lo.2 (by grind only)
  have hiL : 1-6*ε≤(1-ε)^k := Rat.le_trans (by grind only) hi.1
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hiP
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hiP)]
    by_cases f : 0≤1-18*ε
    · have h := Rat.mul_le_mul_of_nonneg_left hiU f
      have j := Rat.mul_nonneg e0 e0
      have k : (1-18*ε)*(1+12*ε)≤1-6*ε := by grind only
      exact Rat.le_trans h (Rat.le_trans k loL)
    · have f' : 1-18*ε≤0 := by grind only
      have a := Rat.mul_le_mul_of_nonneg_right f' (Rat.le_of_lt hiP)
      rw [Rat.zero_mul] at a
      exact Rat.le_trans a (Rat.pow_nonneg (Rat.le_of_lt lo1))
  · apply Rat.le_of_mul_le_mul_right _ loP
    rw [Rat.div_mul_cancel (Rat.ne_of_gt loP)]
    have s : 0≤1+36*ε := by grind only
    have h := Rat.mul_le_mul_of_nonneg_left hiL s
    have c := Rat.mul_le_mul_of_nonneg_right e16 e0
    have r := Rat.mul_le_mul_of_nonneg_left c (by decide : (0:Rat)≤216)
    have v := Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (216:Rat)*(1/16)≤18) e0
    have eq : 216*((1/16:Rat)*ε)=216*(1/16)*ε := by grind only
    rw [eq] at r
    have num := Rat.le_trans r v
    have k : 1+12*ε≤(1+36*ε)*(1-6*ε) := by grind only
    exact Rat.le_trans loU (Rat.le_trans k h)

theorem path_lock_band {w d ε : Rat} (w0 : 0<w) (d0 : 0<d)
    (e0 : 0≤ε) (e16 : ε≤1/16) {k n r : Nat} (k6 : k≤6) (nk : n≤k) :
    (1-18*ε)*(w^n*d^r)⁻¹ ≤ (1-ε)^(k-n)/((1+ε)^k*(w^n*d^r)) ∧
      (1+ε)^(k-n)/((1-ε)^k*(w^n*d^r))≤(1+36*ε)*(w^n*d^r)⁻¹ := by
  obtain ⟨lo,hi⟩ := path_lock_factors e0 e16 k n k6 nk
  have pos : 0<w^n*d^r := Rat.mul_pos (Rat.pow_pos w0) (Rat.pow_pos d0)
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  have l := Rat.mul_le_mul_of_nonneg_right lo inv
  have h := Rat.mul_le_mul_of_nonneg_right hi inv
  simp only [Rat.div_def,Rat.inv_mul_rev] at *
  constructor <;> grind only

end BHPT.PathCase.StageG
