module
public import BHPT.AtomDecompPdom

@[expose] public section

/-! A post-selected union of genuine ordinary losses is covered by
prices on a list of original queries known before choosing the crop.
The observed labels are arbitrary. No exceptional set is randomized by
this comparison. -/
namespace BHPT.AtomPrep.AtomDecomposition
variable {g K w N v : Nat} {F : Family g} {D U : AtomDecomposition F K} {L : Fin g→Nat}

noncomputable def testAt (U : AtomDecomposition F K) (i) (p : List Hop)
    (label : Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool) (y : Fin v) :=
  (((U i).anchors.filter fun z => near (label z) y).map (U.fixedTest i p)).sum

noncomputable def chargeAt (U : AtomDecomposition F K) (p : List Hop)
    (label : (i : Fin g)→Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool) (y : Fin v) :=
  ((List.finRange g).map fun i => U.testAt i p (label i) near y).sum

namespace Recrop
variable (H : D.Recrop U)
include H

theorem receipt (B : D.Costed w N L) (R : D.Expansion)
    (i u p) (f : Fin D.jobs.length→Nat) (cap : ∀ a∈D.atGuest i,f a≤D.allowance i a)
    (label : Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool) (y : Fin v) :
    R.seen i u p f label near y ≤ U.testAt i p label near y := by
  unfold Expansion.seen testAt
  rw [H.anchors]
  exact DegreeLedger.sum_map_le _ _ _ (fun z _ => H.single B R i u p f cap z)

open Classical in
theorem capture (B : D.Costed w N L) (R : D.Expansion)
    (i u p) (f : Fin D.jobs.length→Nat) (cap : ∀ a∈D.atGuest i,f a≤D.allowance i a)
    (label : Fin (F i).order→Fin v) (near : Fin v→Fin v→Bool) (y : Fin v)
    (bad : Fin D.jobs.length→Prop)
    (hit : ∀ a∈D.atGuest i,bad a→∃ z∈R.roster i u p a,near (label z) y=true) :
    ((D.atGuest i).map fun a => if bad a then f a else 0).sum ≤
      U.testAt i p label near y :=
  Nat.le_trans (R.loss_to_due B i u p f label (fun x => near x y) bad hit)
    (H.receipt B R i u p f cap label near y)

theorem prior_column (B : D.Costed w N L) (R : D.Expansion)
    (f : Fin D.jobs.length→Nat) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (slot : Fin g→Fin v→Bool) (edge : Edge v→Bool)
    (cap : ∀ a,f a≤(R.table label slot edge a).rowWeight)
    (near : Fin v→Fin v→Bool) (y : Fin v) :
    ((List.finRange g).map fun i => R.lostWeight i f (label i) near y).sum ≤
      U.chargeAt [] label near y + U.chargeAt [.direct] label near y := by
  have q (i a) (m : a∈D.atGuest i) : f a≤D.allowance i a :=
    Nat.le_trans (cap a) (D.allowance_actual R label slot edge m)
  apply Nat.le_trans (R.column_loss B f label near y)
  exact Nat.add_le_add
    (DegreeLedger.sum_map_le _ _ _ (fun i _ => H.receipt B R i .secondary [] f (q i) (label i) near y))
    (DegreeLedger.sum_map_le _ _ _
      (fun i _ => H.receipt B R i .primary [.direct] f (q i) (label i) near y))

end Recrop
end BHPT.AtomPrep.AtomDecomposition
