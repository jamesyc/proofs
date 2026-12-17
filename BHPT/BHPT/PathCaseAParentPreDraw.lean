module
public import BHPT.PathCaseAMarkClosure
public import BHPT.PathCaseAStableTurn

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge PathCase.PTilt
variable {g K w l v c n A : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (Z : SeatPlan R v)
    {H : List (HubPlacement v g)} {b M : Rat} {V : LoadProfile v}

noncomputable def fixedParents (L : RosterJointBook H n A b M V)
    (v0 : 0<v) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (src : Fin (S.trim C high ok).body.jobs.length→Option (Fin v)) : ParentLaws C v where
  law t := L.cutLaw v0 b0 b1 m1 (src (S.locator C high ok t).1)
  secondary t :=
    let a := (S.locator C high ok t).1
    !(Z.side a ((R.origin a).up (S.tip_parent C high ok t)))

theorem fixed_parent_laws (B : BulkBoard R v c)
    (L : RosterJointBook H n A b M V)
    (v0 : 0<v) (b0 : 0<b) (b1 : b≤1) (m1 : 1≤M)
    (src : Fin (S.trim C high ok).body.jobs.length→Option (Fin v)) :
    S.fixedParents C high ok Z L v0 b0 b1 m1 src=
      S.preTiltParents C high ok B L v0 b0 b1 m1 src := by
  have h : (S.fixedParents C high ok Z L v0 b0 b1 m1 src).secondary=
      (S.preTiltParents C high ok B L v0 b0 b1 m1 src).secondary := by
    funext t
    let a := (S.locator C high ok t).1
    let p := (R.origin a).up (S.tip_parent C high ok t)
    change Bool.not (Z.side a p)=Bool.not ((B.cell a).root.polarity (B.cell a).trials p.val)
    apply congrArg Bool.not
    unfold SeatPlan.side
    have e := (R.rooted B.label B.slots B.edges a).polarity_irrel (Z.trials a) (B.cell a).trials p.val
    rw [B.shape]
    exact e
  unfold fixedParents preTiltParents at *
  congr 1

end BHPT.AtomPrep.Parity.Program
