module
public import BHPT.PathCaseMultiplicityOrientation
public import BHPT.PathCaseMultiplicityDemandBook
public import BHPT.PathCaseP2CanonicalSpurs

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Coins Nibble Binary Decomp PathCase StageG PinMerge
variable {g K w l v b k c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {J : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (clean : R.clean (S.flagged C high ok))
    (B : BulkBoard R v c)

theorem endpoint_is_original_mark (a : Tip C) :
    B.tagged (S.pathChanges C high ok clean B) (S.locator C high ok a).1
      (S.actualSortedTip C high ok R a)=true := by
  refine (S.pathChanges_canonical C high ok clean B (S.locator C high ok a).1 (S.actualSortedTip C high ok R a)).trans ?_
  change S.flagged C high ok ⟨(S.locator C high ok a).1,
    (R.origin (S.locator C high ok a).1).down ((R.origin (S.locator C high ok a).1).up
      (S.locator C high ok a).2)⟩=true
  rw [OriginalAtom.Origin.down_up]
  exact (S.flags C high ok _).mpr ⟨a,by cases S.locator C high ok a; rfl⟩

noncomputable def orientedOwner (X : List (Ticket C)) (len : X.length=k) (i : Fin (2*k)) :=
  (S.locator C high ok (endpointAt X len i)).1

noncomputable def orientedCoordinate (X : List (Ticket C)) (len : X.length=k) (i : Fin (2*k)) :
    Fin (B.job (S.orientedOwner C high ok X len i)).free :=
  S.actualSortedTip C high ok R (endpointAt X len i)

end BHPT.AtomPrep.Parity.Program
