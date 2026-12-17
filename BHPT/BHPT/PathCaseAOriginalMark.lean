module
public import BHPT.PathCaseP2CanonicalSpurs

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp Coins Nibble PinMerge PathCase AtomDecomposition
variable {g K w l v c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    (R : (S.trim C high ok).body.Expansion)

/-- The literal marked predicate on sorted ranks is fixed before either
the paint or the observed/censored anchor board exists. -/
noncomputable def pathPreMark (a : Fin (S.trim C high ok).body.jobs.length) (x : Nat) : Bool :=
  if h : x<(R.origin a).sorted.free.length then S.flagged C high ok ⟨a,(R.origin a).down ⟨x,h⟩⟩ else false

theorem path_mark_before_board (B : BulkBoard R v c) (clean : R.clean (S.flagged C high ok))
    (a : Fin (S.trim C high ok).body.jobs.length) (x : Nat) :
    (S.pathChanges C high ok clean B a).marked x=S.pathPreMark C high ok R a x := by
  unfold pathPreMark
  by_cases h : x<(R.origin a).sorted.free.length
  · rw [dite_eq_left h]
    exact S.pathChanges_canonical C high ok clean B a ⟨x,h⟩
  rw [dite_eq_right h]
  exact (S.pathChanges C high ok clean B a).outside _ (Nat.le_of_not_gt h)

end BHPT.AtomPrep.Parity.Program
