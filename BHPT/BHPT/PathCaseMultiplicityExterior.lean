module
public import BHPT.PathCaseMultiplicityCropBook
public import BHPT.AtomDecompRegistry

@[expose] public section

/-! Read the literal paid coordinate from the original exterior.
Alignment transports the installed physical template, not the
outcome or its candidate coordinates. -/
namespace BHPT.AtomPrep
open Nibble Binary PathCase Decomp

theorem sorted_pick_transport {v g j : Nat} {F G : Fin j→AtomTemplate v g}
    (h : F=G) (P : PaidOrdinaryAtoms F) (a : Fin j) (x : Fin (F a).free)
    (y : Fin (G a).free) (same : x.val=y.val) :
    ((h ▸ P : PaidOrdinaryAtoms G).pick a).atFree y=(P.pick a).atFree x := by
  subst G
  have e : x=y := Fin.ext same
  cases e
  rfl

namespace Parity.Program
open PinMerge PathCase.StageG
variable {g K w l b c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l (hostOrder b)) {J₀ : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans J₀) (high : 2≤baseCut w K (hostOrder b)) (ok : ∀ i,(S.plans i).Allowed (C i))
    (I : S.D.Installed (hostOrder b))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R (hostOrder b) c)

noncomputable def exterior_from_paid
    (same : B.job=R.table I.label I.slotOK I.edgeOK)
    (P : PaidOrdinaryAtoms B.job) : Exterior C b :=
  let D := S.trim C high ok
  let Q : PaidOrdinaryAtoms (R.table I.label I.slotOK I.edgeOK) := same ▸ P
  D.exterior I (R.pay Q) C (fun _ _=>Iff.rfl) (D.untouched I (R.pay Q))

theorem exterior_from_paid_endpoint
    (same : B.job=R.table I.label I.slotOK I.edgeOK)
    (P : PaidOrdinaryAtoms B.job) (a : Tip C) :
    (S.exterior_from_paid C high ok I B same P).image (site C a).1 (site C a).2=
      (P.pick (S.locator C high ok a).1).atFree (S.actualSortedTip C high ok R a) := by
  have h := S.crop_tip_on_exact_sorted_exterior C high ok I R (same ▸ P) a
  dsimp only at h
  exact h.trans (sorted_pick_transport same P (S.locator C high ok a).1 _ _ rfl)

end Parity.Program
end BHPT.AtomPrep
