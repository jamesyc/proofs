module
public import BHPT.AtomAnchorRawWatch
public import BHPT.AtomHostWatch
public import BHPT.TailScale

@[expose] public section

/-! Signed raw tail with a grid-free statement, on the actual paid
chronology. The denominator grid cancels from the variance and
size constraints; it is not a choice-extracted graph cutoff. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)} {p : Rat} {good : D.Sound}
variable {A : NativeAnchorState D v O E} {W : List (Fin g)}

private theorem qmul {x : Rat} (nonzero : x≠0) (a b : Nat) : x^(a*b)=(x^a)^b := by
  have plus (a b : Nat) : x^(a+b)=x^a*x^b := by
    rw [←Rat.zpow_natCast,Int.natCast_add,Rat.zpow_add nonzero,Rat.zpow_natCast,Rat.zpow_natCast]
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ,plus,ih,Rat.pow_succ]

private theorem qbound {a b : Rat} (a0 : 0≤a) (ab : a≤b) (k : Nat) : a^k≤b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih a0)
      (Rat.mul_le_mul_of_nonneg_left ab (Rat.pow_nonneg (Rat.le_trans a0 ab)))

private theorem cut_toNat {k : Nat} {u : Rat} (a0 : 0≤u)
    (h : (cut k u:Rat)=(k:Rat)*u) : ((cut k u).toNat:Rat)=(k:Rat)*u := by
  have k0 := Rat.mul_nonneg (Rat.natCast_nonneg (a:=k)) a0
  have c : 0≤(cut k u:Rat) := by rw [h]; exact k0
  have i := Rat.intCast_nonneg.mp c
  rw [←Rat.intCast_natCast,Int.toNat_of_nonneg i,h]

theorem native_raw_tail (R : NativeAnchorRun good p A W) (q : TailScale)
    (f : RawValue D v O E) (b V : PastValue D v O E)
    (cal : rawCalibration f b V q.scale R)
    (budget : ∀ tr,2*q.scale*q.scale*rawVariance V R tr≤1/2) :
    q.cost*R.mean (fun _ tr => indicator (decide (q.error≤rawResidual f R tr)))≤2 := by
  let a := q.error/(q.order:Rat)
  have r0 := Rat.natCast_pos.mpr q.order0
  have a0 : 0≤a := Rat.mul_nonneg q.error0 (Rat.le_of_lt (Rat.inv_pos.mpr r0))
  have eq := Rat.div_mul_cancel (a:=q.error) (Rat.ne_of_gt r0)
  obtain ⟨k,k0,exactK⟩ := finite_clear (q.error::a::rawCells f R)
  let s := q.scale/(k:Rat)
  have K0 := Rat.natCast_pos.mpr k0
  have s0 : 0≤s := Rat.mul_nonneg q.scale0 (Rat.le_of_lt (Rat.inv_pos.mpr K0))
  have grid : ∀ x∈rawCells f R,(cut k x:Rat)=(k:Rat)*x := fun x m =>
    exactK x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
  let U := native_raw_proof f b V q.scale q.scale0 k k0 R cal grid
  have δexact : (cut k q.error:Rat)=(k:Rat)*q.error := exactK _ List.mem_cons_self
  have aexact : (cut k a:Rat)=(k:Rat)*a :=
    exactK a (List.mem_cons_of_mem _ List.mem_cons_self)
  have ht := U.watch.upper_tail s0 (fun tr h => by rw [U.variance tr h]; exact budget tr) (cut k q.error)
  have same :
      R.mean (fun _ tr => indicator (decide (cut k q.error≤(U.watch.ledger tr).1)))=
      R.mean (fun _ tr => indicator (decide (q.error≤rawResidual f R tr))) := by
    have e (tr : Trace v) (h : U.watch.reached tr) :
        cut k q.error≤(U.watch.ledger tr).1 ↔ q.error≤rawResidual f R tr := by
      rw [←Rat.intCast_le_intCast,δexact,U.centered tr h]
      exact ⟨fun z => Rat.le_of_mul_le_mul_left z K0,
        fun z => Rat.mul_le_mul_of_nonneg_left z (Rat.le_of_lt K0)⟩
    have eq' (tr : Trace v) (h : U.watch.reached tr) :
        indicator (decide (cut k q.error≤(U.watch.ledger tr).1))=
          indicator (decide (q.error≤rawResidual f R tr)) := by
      have w : decide (cut k q.error≤(U.watch.ledger tr).1)=decide (q.error≤rawResidual f R tr) :=
        Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact e tr h)
      exact congrArg indicator w
    exact Rat.le_antisymm
      (U.watch.mean_over_reached _ _ (fun _ _ tr h => by rw [eq' tr h]; exact Rat.le_refl))
      (U.watch.mean_over_reached _ _ (fun _ _ tr h => by rw [eq' tr h]; exact Rat.le_refl))
  rw [same] at ht
  let j := (cut k a).toNat
  have jc : (j:Rat)=(k:Rat)*a := cut_toNat a0 aexact
  have jd : cut k q.error=((j*q.order:Nat):Int) := by
    apply Rat.intCast_inj.mp
    rw [δexact,Rat.intCast_natCast,Rat.natCast_mul,jc]
    change a*(q.order:Rat)=q.error at eq
    grind
  have js : (j:Rat)*s=q.scale*a := by
    have inv := Rat.mul_inv_cancel (k:Rat) (Rat.ne_of_gt K0)
    rw [jc]
    simp only [s,Rat.div_def]
    grind
  have price := RatBounds.power_lower j s0
  rw [js] at price
  have base := Rat.mul_nonneg q.scale0 a0
  have sg : (1+s:Rat)≠0 := by grind
  have compare := qbound (show 0≤1+q.scale*a by grind) price q.order
  change (1+s)^cut k q.error*R.mean (fun _ tr => indicator (decide (q.error≤rawResidual f R tr)))≤2 at ht
  rw [jd,Rat.zpow_natCast,qmul sg] at ht
  have mass0 := R.mean_nonneg (fun _ tr => indicator (decide (q.error≤rawResidual f R tr)))
    (fun _ _ _ => by unfold indicator; split <;> decide)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right compare mass0) ht

def fixedHostValue (x : Fin v) (w : PastValue D v O E) : RawValue D v O E :=
  fun P i => givenHostWeight x (w P i)

def fixedHostVariance (w : PastValue D v O E) (p : Rat) : PastValue D v O E :=
  fun P i => p*(w P i*w P i)

theorem host_calibration (R : NativeAnchorRun good p A W) (q : TailScale) (x : Fin v)
    (w b : PastValue D v O E) (p0 : 0≤p)
    (bound : ∀ P i,Box (w P i) (b P i)) (small : ∀ P i,b P i*q.scale≤1/2) :
    rawCalibration (fixedHostValue x w) b (fixedHostVariance w p) q.scale R := by
  induction R with
  | finish => trivial
  | draw P i W hk row next ih =>
    refine ⟨?_,small P i,?_,?_,ih⟩
    · intro u
      exact host_watch_centered_range (fixedRow row) x (fun _ => w P i) (fun _ => b P i) [] u (bound P i)
    · change 0≤p*(w P i*w P i)
      have sq : 0≤w P i*w P i := by
        by_cases h : 0≤w P i
        · exact Rat.mul_nonneg h h
        · have n : 0≤-(w P i) := by grind
          have r := Rat.mul_nonneg n n
          grind
      exact Rat.mul_nonneg p0 sq
    · have μ : rowMean row (givenHostWeight x (w P i))=row.mass x*w P i :=
        given_host_expectation (fixedRow row) [] x (w P i)
      change rowMean row (fun y => (givenHostWeight x (w P i) y-rowMean row (givenHostWeight x (w P i)))*
        (givenHostWeight x (w P i) y-rowMean row (givenHostWeight x (w P i))))≤_
      rw [μ]
      exact given_host_variance_cap (fixedRow row) [] x (w P i)

theorem fixed_host_raw_tail (R : NativeAnchorRun good p A W) (q : TailScale) (x : Fin v)
    (w b : PastValue D v O E) (p0 : 0≤p)
    (bound : ∀ P i,Box (w P i) (b P i)) (small : ∀ P i,b P i*q.scale≤1/2)
    (budget : ∀ tr,2*q.scale*q.scale*rawVariance (fixedHostVariance w p) R tr≤1/2) :
    q.cost*R.mean (fun _ tr => indicator
      (decide (q.error≤rawResidual (fixedHostValue x w) R tr)))≤2 :=
  native_raw_tail R q _ _ _ (R.host_calibration q x w b p0 bound small) budget

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
