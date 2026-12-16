module
public import Pivot.Chain

/-!
# Baseline states of an augmented line

A state using only baseline labels is a left/right cut: any right step
immediately followed by a left step would form a directed digon.
The cuts, in descending order, form the required listing on a bare line.
-/

@[expose] public section
namespace Pivot
namespace Chain
variable {n : Nat} (C : Chain n)

/-- Every label other than the two baseline labels gives a self-loop. -/
def Bare : Prop :=
  ∀ i a, a ∈ C.labels i →
    a = C.left i ∨ a = C.right i ∨ C.head i a = some i

/-- The baseline states of any augmented line. -/
def Baseline (p : Fin n → Nat) : Prop :=
  C.Valid p ∧ ∀ i, p i = C.left i ∨ p i = C.right i

@[simp] theorem cut_zero : C.cut 0 = C.right := by
  funext i
  simp [cut]

@[simp] theorem cut_size : C.cut n = C.left := by
  funext i
  simp [cut, i.isLt]

theorem cut_mem (k : Nat) (i : Fin n) : C.cut k i ∈ C.labels i := by
  unfold cut
  split
  · exact C.left_mem i
  · exact C.right_mem i

theorem cut_parent (k : Nat) (i : Fin n) :
    C.parent (C.cut k) i = if i.val < k then leftHead i else rightHead i := by
  unfold parent cut
  split
  · exact C.head_left _
  · exact C.head_right _

private theorem esc_left (k d : Nat) (i : Fin n) (hi : i.val < k) (hd : i.val < d) :
    Escapes (C.parent (C.cut k)) i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    by_cases hp : 0 < i.val
    · let j : Fin n := ⟨i.val - 1, by omega⟩
      apply Escapes.step (j := j)
      · rw [cut_parent, ite_eq_left hi]
        simp [leftHead, hp, j]
      · apply ih j <;> simp only [j] <;> omega
    · apply Escapes.exit
      rw [cut_parent, ite_eq_left hi]
      simp [leftHead, hp]

private theorem esc_right (k d : Nat) (i : Fin n) (hi : k ≤ i.val) (hd : n - i.val ≤ d) :
    Escapes (C.parent (C.cut k)) i := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    by_cases hp : i.val + 1 < n
    · let j : Fin n := ⟨i.val + 1, hp⟩
      apply Escapes.step (j := j)
      · rw [cut_parent, ite_eq_right (Nat.not_lt.mpr hi)]
        simp [rightHead, hp, j]
      · apply ih j <;> simp only [j] <;> omega
    · apply Escapes.exit
      rw [cut_parent, ite_eq_right (Nat.not_lt.mpr hi)]
      simp [rightHead, hp]

theorem cut_valid (k : Nat) : C.Valid (C.cut k) := by
  refine ⟨C.cut_mem k, fun i => ?_⟩
  by_cases hi : i.val < k
  · exact C.esc_left k n i hi i.isLt
  · exact C.esc_right k n i (by omega) (by omega)

theorem valid_left : C.Valid C.left := by
  simpa only [cut_size] using C.cut_valid n

theorem valid_right : C.Valid C.right := by
  simpa only [cut_zero] using C.cut_valid 0

theorem cut_baseline (k : Nat) : C.Baseline (C.cut k) := by
  refine ⟨C.cut_valid k, fun i => ?_⟩
  unfold cut
  split <;> simp

theorem cut_inj {k l : Nat} (hk : k ≤ n) (hl : l ≤ n) (h : C.cut k = C.cut l) :
    k = l := by
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro hn
    have hlt := Nat.lt_of_not_ge hn
    let i : Fin n := ⟨l, by omega⟩
    apply C.diff i
    have hi : i.val < k := hlt
    have hi' : ¬ i.val < l := by simp [i]
    simpa only [cut, ite_eq_left hi, ite_eq_right hi'] using congrFun h i
  · apply Classical.byContradiction
    intro hn
    have hlt := Nat.lt_of_not_ge hn
    let i : Fin n := ⟨k, by omega⟩
    apply C.diff i
    have hi : i.val < l := hlt
    have hi' : ¬ i.val < k := by simp [i]
    simpa only [cut, ite_eq_left hi, ite_eq_right hi'] using congrFun h.symm i

theorem flip_cut (k : Nat) (hk : k < n) : Flip (C.cut (k+1)) (C.cut k) := by
  let i : Fin n := ⟨k, hk⟩
  refine ⟨i, ?_, fun j hne => ?_⟩
  · simpa [cut, i] using C.diff i
  · have hneq : j.val ≠ k := fun h => hne (Fin.ext h)
    have hiff : j.val < k + 1 ↔ j.val < k := by omega
    simp only [cut, hiff]

theorem cannot_loop {p : Fin n → Nat} (hp : C.Valid p) (i : Fin n) :
    C.head i (p i) ≠ some i := by
  have h := hp.2 i
  change C.parent p i ≠ some i
  clear hp
  induction h with
  | exit h => simp [h]
  | step h _ ih =>
    intro hi
    have e := Option.some.inj (hi.symm.trans h)
    cases e
    exact ih h

private theorem no_digon {ι : Type} {p : ι → Option ι} {i : ι} (h : Escapes p i) :
    ∀ j, p i = some j → p j = some i → False := by
  induction h with
  | exit h => intro j hj; simp [h] at hj
  | step h _ ih =>
    intro j hj hj'
    cases Option.some.inj (h.symm.trans hj)
    exact ih _ hj' h

theorem right_propagates {p : Fin n → Nat} (hp : C.Baseline p) (i j : Fin n)
    (h : j.val = i.val + 1) (hi : p i = C.right i) : p j = C.right j := by
  rcases hp.2 j with hj | hj
  · have he : C.parent p i = some j := by
      unfold parent
      rw [hi, C.head_right]
      simp [rightHead, show i.val + 1 < n by omega, Fin.ext_iff, h]
    have he' : C.parent p j = some i := by
      unfold parent
      rw [hj, C.head_left]
      simp [leftHead, h]
    exact False.elim (no_digon (hp.1.2 i) j he he')
  · exact hj

theorem right_suffix {p : Fin n → Nat} (hp : C.Baseline p) (i : Fin n)
    (hi : p i = C.right i) (j : Fin n) (h : i.val ≤ j.val) : p j = C.right j := by
  suffices ∀ d : Nat, ∀ j : Fin n, j.val = i.val + d → p j = C.right j from
    this (j.val - i.val) j (by omega)
  intro d
  induction d with
  | zero =>
    intro j he
    have : j = i := Fin.ext (by omega)
    simpa only [this] using hi
  | succ d ih =>
    intro j he
    let w : Fin n := ⟨i.val+d, by omega⟩
    exact C.right_propagates hp w j (by simp only [w]; omega) (ih w rfl)

theorem baseline_eq_cut {p : Fin n → Nat} (hp : C.Baseline p) :
    ∃ k, k ≤ n ∧ p = C.cut k := by
  suffices ∀ d k : Nat, k + d = n → (∀ i : Fin n, i.val < k → p i = C.left i) →
      ∃ l, l ≤ n ∧ p = C.cut l from
    this n 0 (by omega) (by intro i; omega)
  intro d
  induction d with
  | zero =>
    intro k hk h
    exact ⟨n, Nat.le_refl n, by rw [C.cut_size]; funext i; exact h i (by omega)⟩
  | succ d ih =>
    intro k hk h
    let i : Fin n := ⟨k, by omega⟩
    rcases hp.2 i with hl | hr
    · apply ih (k+1) (by omega)
      intro j hj
      by_cases hlt : j.val < k
      · exact h j hlt
      · have he : j = i := Fin.ext (by simp only [i]; omega)
        rw [he, hl]
    · refine ⟨k, by omega, ?_⟩
      funext j
      unfold cut
      split
      · exact h j (by assumption)
      · exact C.right_suffix hp i hr j (by simp only [i]; omega)

/-- Explicit recursion listing the cuts from `k` down to zero. -/
def cuts : Nat → List (Fin n → Nat)
  | 0 => [C.cut 0]
  | k+1 => C.cut (k+1) :: cuts k

@[simp] theorem cuts_head (k : Nat) : (C.cuts k).head? = some (C.cut k) := by
  cases k <;> rfl

@[simp] theorem cuts_last (k : Nat) : (C.cuts k).getLast? = some C.right := by
  induction k with
  | zero => simp [cuts]
  | succ k ih =>
    cases k with
    | zero => simp [cuts]
    | succ k =>
      rw [cuts, cuts]
      rw [cuts] at ih
      exact ih

theorem mem_cuts (k : Nat) (p : Fin n → Nat) :
    p ∈ C.cuts k ↔ ∃ j, j ≤ k ∧ p = C.cut j := by
  induction k with
  | zero => simp [cuts]
  | succ k ih =>
    rw [cuts, List.mem_cons, ih]
    constructor
    · rintro (he | ⟨j,hj,he⟩)
      · exact ⟨k+1, Nat.le_refl _, he⟩
      · exact ⟨j, by omega, he⟩
    · rintro ⟨j,hj,he⟩
      by_cases hj' : j = k+1
      · exact .inl (by rw [he, hj'])
      · exact .inr ⟨j, by omega, he⟩

theorem cuts_nodup (k : Nat) (hk : k ≤ n) : (C.cuts k).Nodup := by
  induction k with
  | zero => simp [cuts]
  | succ k ih =>
    rw [cuts, List.nodup_cons]
    refine ⟨?_, ih (by omega)⟩
    rw [mem_cuts]
    rintro ⟨j,hj,he⟩
    have := C.cut_inj hk (by omega) he
    omega

theorem cuts_steps (k : Nat) (hk : k ≤ n) : Steps Flip (C.cuts k) := by
  induction k with
  | zero => exact True.intro
  | succ k ih =>
    have h := C.flip_cut k (by omega)
    have h' := ih (by omega)
    cases k <;> exact ⟨h, h'⟩

/-- Every augmented line contains the complete cut path. -/
theorem baseline_path : Hamilton C.Baseline Flip C.left C.right := by
  refine ⟨C.cuts n, C.cuts_nodup n (Nat.le_refl _), ?_,
    C.cuts_steps n (Nat.le_refl _), by simp, C.cuts_last n⟩
  intro p
  rw [C.mem_cuts]
  constructor
  · rintro ⟨k,_,rfl⟩
    exact C.cut_baseline k
  · exact C.baseline_eq_cut

/-- For an unaugmented line, the cut path is spanning. -/
theorem bare_path (hb : C.Bare) : Hamilton C.Valid Flip C.left C.right := by
  have he : C.Baseline = C.Valid := by
    funext p
    apply propext
    refine ⟨fun h => h.1, fun hp => ⟨hp, fun i => ?_⟩⟩
    rcases hb i _ (hp.1 i) with hl | hr | hloop
    · exact Or.inl hl
    · exact Or.inr hr
    · exact False.elim (C.cannot_loop hp i hloop)
  rw [← he]
  exact C.baseline_path

end Chain
end Pivot
