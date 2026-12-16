module
public import Pivot.Chain.Parallel

/-!
# The first three line sizes

For at most two nonroots, every nonloop choice has a baseline
destination. Parallel-label restoration then supplies both endpoints
with no assumptions on multiplicities.
-/
@[expose] public section
namespace Pivot
namespace Chain

variable {n : Nat} {C : Chain n}

/-- On a simple line, a label pointing to a baseline head is designated. -/
theorem Simple.designated (s : C.Simple) {i : Fin n} {a : Nat} (ha : a ∈ C.labels i)
    (h : C.head i a = leftHead i ∨ C.head i a = rightHead i) :
    a = C.left i ∨ a = C.right i := by
  by_cases l : a = C.left i
  · exact .inl l
  by_cases r : a = C.right i
  · exact .inr r
  apply False.elim
  apply s i a
  refine ⟨ha,l,r,?_⟩
  rcases h with h | h
  · exact ⟨C.left i,C.left_mem i,Ne.symm l,(C.head_left i).trans h.symm⟩
  · exact ⟨C.right i,C.right_mem i,Ne.symm r,(C.head_right i).trans h.symm⟩

theorem Simple.bare_small (s : C.Simple) (hn : n ≤ 2) : C.Bare := by
  intro i a ha
  by_cases hloop : C.head i a = some i
  · exact .inr (.inr hloop)
  have hd : C.head i a = leftHead i ∨ C.head i a = rightHead i := by
    cases h : C.head i a with
    | none =>
      by_cases hi : i.val = 0
      · exact .inl (by simp [leftHead, hi])
      · exact .inr (by simp [rightHead, show ¬ i.val + 1 < n by omega])
    | some j =>
      have hne : j.val ≠ i.val := by
        intro hj
        have eq : j = i := Fin.ext hj
        exact hloop (h.trans (congrArg some eq))
      by_cases hj : j.val < i.val
      · left
        simp [leftHead, show 0 < i.val by omega, Fin.ext_iff]
        omega
      · right
        simp [rightHead, show i.val + 1 < n by omega, Fin.ext_iff]
        omega
  rcases s.designated ha hd with h | h
  · exact .inl h
  · exact .inr (.inl h)

end Chain

theorem small_line (n : Nat) (h : n ≤ 2) : H n :=
  Chain.simple_reduction fun C s => C.bare_path (s.bare_small h)

theorem line_zero : H 0 := small_line _ (by decide)
theorem line_one : H 1 := small_line _ (by decide)
theorem line_two : H 2 := small_line _ (by decide)

end Pivot
