module
public import BHPT.PathCaseMultiplicityMoment
public import BHPT.PathCaseMultiplicityDateUnion
public import Init.Data.Nat.Sqrt.Lemmas

@[expose] public section

/-! A fixed twelfth moment suffices. The host-order cutoff is only
to make the pair union small; no need to optimize its exponent. -/
namespace BHPT.PathCase
open Coins Nibble
variable {S A R : Type} [DecidableEq A]

private theorem pow_mono {a b : Rat} (a0 : 0≤a) (le : a≤b) (k : Nat) : a^k≤b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left le (Rat.pow_nonneg a0))
      (Rat.mul_le_mul_of_nonneg_right ih (Rat.le_trans a0 le))

def fourthUp (N : Nat) := N.sqrt.sqrt+1

theorem fourth_up (N : Nat) : N≤(fourthUp N)^4 := by
  have a := Nat.lt_succ_sqrt N
  have b := Nat.lt_succ_sqrt N.sqrt
  have h : N.sqrt+1≤fourthUp N*fourthUp N := b
  have c := Nat.le_trans (Nat.le_of_lt a) (Nat.mul_le_mul h h)
  rw [show fourthUp N*(fourthUp N)*(fourthUp N*fourthUp N)=(fourthUp N)^4 by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl] at c
  exact c

/-- The integer bound is inside the paper's N^(.3) target, expressed
without real powers: (floor fourth-root + 13)^20 ≤ N^6. -/
theorem fourth_test_threshold (N : Nat) (big : 33^4≤N) :
    (fourthUp N+12)^20≤N^6 := by
  let r := N.sqrt.sqrt
  have lower : 32≤r := by
    apply Classical.byContradiction
    intro h
    have h' : fourthUp N≤32 := by dsimp [fourthUp,r] at *; omega
    have e := Nat.le_trans (fourth_up N) (Nat.pow_le_pow_left h' 4)
    exact (by decide : ¬33^4≤32^4) (Nat.le_trans big e)
  have r2 : r^2≤N.sqrt := by simpa [r,Nat.pow_succ] using (Nat.sqrt_le N.sqrt)
  have r4 : r^4≤N := by
    have h := Nat.mul_le_mul r2 r2
    have e : r^4=r^2*r^2 := by rw [←Nat.pow_add]
    exact Nat.le_trans (e ▸ h) (Nat.sqrt_le N)
  have close : fourthUp N+12≤2*r := by change r+1+12≤2*r; omega
  have pow2 : 2^20≤r^4 := by
    exact Nat.le_trans (by decide : 2^20≤32^4) (Nat.pow_le_pow_left lower 4)
  calc
    _ ≤ (2*r)^20 := Nat.pow_le_pow_left close 20
    _ = 2^20*r^20 := Nat.mul_pow 2 r 20
    _ ≤ r^4*r^20 := Nat.mul_le_mul_right _ pow2
    _ = (r^4)^6 := by rw [←Nat.pow_add,←Nat.pow_mul]
    _ ≤ N^6 := Nat.pow_le_pow_left r4 6

theorem fourth_moment_budget
    (N : Nat) (N0 : 0<N) (M Q : Rat) (_M0 : 0≤M)
    (lots : 16*M^12≤(N:Rat)) (tail : (fourthUp N:Rat)^12*Q≤(N:Rat)^2*M^12) :
    Q≤1/16 := by
  let d := (fourthUp N:Rat)
  have d0 : 0<d := Rat.natCast_pos.mpr (Nat.succ_pos _)
  have p0 : 0<d^12 := Rat.pow_pos d0
  have b : (N:Rat)≤d^4 := by
    simpa only [Rat.natCast_pow] using (Rat.natCast_le_natCast.mpr (fourth_up N))
  have cube := pow_mono Rat.natCast_nonneg b 3
  have k : (d^4)^3=d^12 := by
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    simp only [Rat.mul_assoc]
  rw [k] at cube
  have mul := Rat.mul_le_mul_of_nonneg_left lots
    (Rat.pow_nonneg (n:=2) (Rat.le_of_lt (Rat.natCast_pos.mpr N0)))
  have con : (N:Rat)^2*M^12≤(1/16:Rat)*d^12 := by
    have mid := Rat.mul_le_mul_of_nonneg_left cube (by decide +kernel : (0:Rat)≤1/16)
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at mul mid ⊢
    grind
  apply Rat.le_of_mul_le_mul_right _ p0
  rw [Rat.mul_comm Q]
  exact Rat.le_trans tail con

theorem real_pair_multiplicity
    (T : List (S→List (S×Rat))) (s : S)
    (nn : ∀ t∈T,∀ z e,e∈t z→0≤e.2)
    (W : List A) (nd : W.Nodup) (I : List R)
    (N : Nat) (N0 : 0<N) (w : W.length≤N^2) (i : I.length≤N^2)
    (M : Rat) (M0 : 0≤M) (big : 16*M^12≤(N:Rat))
    (hit : R→List S→A→Bool)
    (joint : ∀ u∈I,∀ X,X.Nodup→X⊆W→X.length=12→
      manyHistory T s (fun z=>X.all (hit u z))≤(M/(N:Rat)^2)^12) :
    manyHistory T s (fun z=>I.any (fun u=>decide (fourthUp N+12≤W.countP (hit u z))))≤1/16 := by
  let h := (N:Rat)^2
  have h0 : 0<h := Rat.pow_pos (Rat.natCast_pos.mpr N0)
  have r0 := Rat.mul_nonneg M0 (Rat.le_of_lt (Rat.inv_pos.mpr h0))
  have e := simultaneous_weighted_tail T s nn W nd I 12 (fourthUp N) (M/h) r0 hit joint
  apply fourth_moment_budget N N0 M _ M0 big
  have w' : (W.length:Rat)≤h := by simpa only [Rat.natCast_pow] using (Rat.natCast_le_natCast.mpr w)
  have i' : (I.length:Rat)≤h := by simpa only [Rat.natCast_pow] using (Rat.natCast_le_natCast.mpr i)
  apply Rat.le_trans e
  rw [←rat_power_mul]
  have wp := Rat.mul_le_mul_of_nonneg_right w' r0
  change (W.length:Rat)*(M/h)≤h*(M/h) at wp
  rw [Rat.mul_comm h,Rat.div_mul_cancel (Rat.ne_of_gt h0)] at wp
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left
    (pow_mono (Rat.mul_nonneg Rat.natCast_nonneg r0) wp 12) Rat.natCast_nonneg)
    (Rat.mul_le_mul_of_nonneg_right i' (Rat.pow_nonneg M0))

end BHPT.PathCase
