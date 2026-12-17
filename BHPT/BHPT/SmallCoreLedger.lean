module
public import BHPT.Stock

@[expose] public section

/-! Exact indexed load ledgers and the lightest-bin rule. No packing or
concentration hypothesis is used, and empty families are permitted. -/

namespace BHPT.SmallCore

theorem series_const (m a : Nat) : Series (fun _ : Fin m => a) = m * a := by
  induction m with
  | zero => simp [series_zero]
  | succ m ih =>
    rw [series_succ]
    change a + Series (fun _ : Fin m => a) = (m+1) * a
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem series_point {m : Nat} (x : Fin m) (a : Nat) :
    Series (fun y : Fin m => if x = y then a else 0) = a := by
  induction m with
  | zero => exact Fin.elim0 x
  | succ m ih =>
    refine Fin.cases ?_ (fun x => ?_) x
    · rw [series_succ]
      have h : (fun i : Fin m => if (0 : Fin (m+1)) = i.succ then a else 0) =
          (fun _ : Fin m => 0) := by
        funext i
        exact ite_eq_right (Fin.succ_ne_zero i).symm
      rw [h,series_const]
      simp
    · rw [series_succ]
      simp only [Fin.succ_ne_zero, Fin.succ_inj, ite_false,Nat.zero_add]
      exact ih x

/-- Choose a least-load bin without any additional finite typeclass. -/
def leastBin : {m : Nat} → (Fin (m+1) → Nat) → Fin (m+1)
  | 0, _ => 0
  | m+1, w =>
    let j := leastBin (fun i : Fin (m+1) => w i.succ)
    if w 0 ≤ w j.succ then 0 else j.succ

theorem leastBin_spec {m : Nat} (w : Fin (m+1) → Nat) (j : Fin (m+1)) :
    w (leastBin w) ≤ w j := by
  induction m with
  | zero =>
    have equal : j = 0 := Fin.ext (by have h := j.isLt; omega)
    simp [equal,leastBin]
  | succ m ih =>
    let w' : Fin (m+1) → Nat := fun i => w i.succ
    let t := leastBin w'
    have ht (i : Fin (m+1)) : w t.succ ≤ w i.succ := ih w' i
    change w (if w 0 ≤ w t.succ then 0 else t.succ) ≤ w j
    refine Fin.cases ?_ (fun i => ?_) j
    · split <;> omega
    · have hi := ht i
      split <;> omega

def bump (w : Fin m → Nat) (i : Fin m) (a : Nat) (j : Fin m) : Nat :=
  w j + (if i = j then a else 0)

theorem bump_total (w : Fin m → Nat) (i : Fin m) (a : Nat) :
    Series (bump w i a) = Series w + a := by
  unfold bump
  rw [series_add,series_point]

/-- The exact amount at a bin contributed by indexed guests. -/
def binLoad (size : Fin g → Nat) (alloc : Fin g → Fin m) (j : Fin m) : Nat :=
  Series fun i => if alloc i = j then size i else 0

/-- Total stock does not change when splitting indexed guests among bins. -/
theorem sum_binLoad (size : Fin g → Nat) (alloc : Fin g → Fin m) :
    Series (binLoad size alloc) = Series size := by
  induction g with
  | zero =>
    unfold binLoad
    simp [series_zero,series_const]
  | succ g ih =>
    rw [series_succ size]
    have step : (fun j : Fin m => Series
      (fun i : Fin (g+1) => if alloc i = j then size i else 0)) =
      fun j => (if alloc 0 = j then size 0 else 0) +
        binLoad (fun i : Fin g => size i.succ) (fun i : Fin g => alloc i.succ) j := by
      funext j
      exact series_succ _
    change Series (fun j : Fin m => Series
      (fun i : Fin (g+1) => if alloc i = j then size i else 0)) = _
    rw [step,series_add,series_point,ih]

/-- Input order is the index order. For the C bins it can be decreasing
order of original guest size; the mass and span identities do not need
that additional property. -/
def distributeFrom {m : Nat} :
    {g : Nat} → (Fin g → Nat) → (Fin (m+1) → Nat) → Fin g → Fin (m+1)
  | 0, _, _, i => Fin.elim0 i
  | g+1, a, w, i =>
    let j := leastBin w
    Fin.cases j (distributeFrom (fun t : Fin g => a t.succ) (bump w j (a 0))) i

def finalLoad (a : Fin g → Nat) (w : Fin (m+1) → Nat) (j : Fin (m+1)) : Nat :=
  w j + binLoad a (distributeFrom a w) j

theorem finalLoad_step (a : Fin (g+1) → Nat) (w : Fin (m+1) → Nat) :
    finalLoad a w =
    finalLoad (fun i : Fin g => a i.succ) (bump w (leastBin w) (a 0)) := by
  funext j
  simp only [finalLoad,binLoad,distributeFrom,series_succ,
    Fin.cases_zero,Fin.cases_succ,bump,Nat.add_assoc] <;> rfl

theorem finalLoad_total (a : Fin g → Nat) (w : Fin (m+1) → Nat) :
    Series (finalLoad a w) = Series w + Series a := by
  unfold finalLoad
  rw [series_add,sum_binLoad]

theorem bump_least_span {n : Nat} (a : Nat) (w : Fin (m+1) → Nat)
    (ha : a ≤ n) (hw : ∀ i j, w i ≤ w j + n) (i j : Fin (m+1)) :
    bump w (leastBin w) a i ≤ bump w (leastBin w) a j + n := by
  have lo := leastBin_spec w j
  have old := hw i j
  by_cases hi : leastBin w = i
  · by_cases hj : leastBin w = j
    · have eq : i = j := hi.symm.trans hj
      simp [eq]
    · simp only [bump,ite_eq_left hi,ite_eq_right hj,Nat.add_zero]
      rw [hi] at lo
      omega
  · unfold bump
    rw [ite_eq_right hi,Nat.add_zero]
    omega

theorem finalLoad_span {n : Nat} (a : Fin g → Nat) (w : Fin (m+1) → Nat)
    (ha : ∀ i, a i ≤ n) (hw : ∀ i j, w i ≤ w j+n) :
    ∀ i j, finalLoad a w i ≤ finalLoad a w j+n := by
  induction g generalizing w with
  | zero =>
    simpa [finalLoad,binLoad,series_zero] using hw
  | succ g ih =>
    rw [finalLoad_step]
    apply ih
    · intro i
      exact ha i.succ
    · exact bump_least_span _ _ (ha 0) hw

def allocate {m : Nat} (a : Fin g → Nat) : Fin g → Fin (m+1) :=
  distributeFrom a (fun _ => 0)

theorem allocate_span {n : Nat} (a : Fin g → Nat) (ha : ∀ i, a i ≤ n)
    (i j : Fin (m+1)) :
    binLoad a (allocate a) i ≤ binLoad a (allocate a) j + n := by
  simpa [finalLoad,allocate] using
    finalLoad_span a (fun _ : Fin (m+1) => 0) ha (by simp) i j

/-- If the mean is less than `n+1`, some integral bin has load at most
`n`. In particular, with span `n`, all loads are at most `2n`. -/
theorem allocate_ceiling {n : Nat} (a : Fin g → Nat) (ha : ∀ i, a i ≤ n)
    (mass : Series a < (m+1)*(n+1)) (i : Fin (m+1)) :
    binLoad a (allocate a) i ≤ 2*n := by
  let w : Fin (m+1) → Nat := binLoad a (allocate a)
  let t := leastBin w
  have hlow (j : Fin (m+1)) : w t ≤ w j := leastBin_spec w j
  have mini : w t ≤ n := by
    by_cases ht : w t ≤ n
    · exact ht
    · have ge := series_le (fun _ : Fin (m+1) => n+1) w (fun j => by
        have hj := hlow j
        omega)
      rw [series_const,sum_binLoad] at ge
      omega
  have sp := allocate_span a ha i t
  change w i ≤ w t + n at sp
  change w i ≤ 2*n
  omega

end BHPT.SmallCore
