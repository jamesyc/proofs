module
public import BHPT.SmallCoreExceptionalHeavyRoom

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected
open Assisted RegularGreedy
variable {w g : Nat} {T : Tree} {A : Graph w}

/-- The final original partial map is obtained from the same selected
branch that produced the load trace. All live sites, including any
installed auxiliary positions, retain their original actual labels. -/
theorem heavy_original_frame {old : List (Fin T.order)} {P : PartialEmbedding T.graph A old}
    {steps : List (CoreMove T.order)} (R : CoreRun T A old P steps)
    (i : Fin g) (cell : Fin T.order→List (Fin w)) (rate : Fin T.order→Nat)
    (floor : Nat) (pos : 0<floor) (B : HeavyPairBook g (Fin w)) (S : Fin w→Nat)
    (ready : HeavyReady i cell rate floor R B S) :
    ∃ f : PartialEmbedding T.graph A (finalLive old steps),
    ∃ L : List (Move w), ∃ B' : HeavyPairBook g (Fin w),
      (∀ x∈old,f.image x=P.image x) ∧
      (sampled steps).map f.image=L.map Move.host ∧
      Legal S L ∧ L.map Move.weight=(sampled steps).map rate ∧
      HeavyCellMatch cell floor L (sampled steps) ∧
      B'.atGuest i=((sampled steps).map f.image).reverse++B.atGuest i ∧
      B'.selected i=((sampled steps).map f.image).reverse++B.selected i ∧
      ∀ j,j≠i→B'.atGuest j=B.atGuest j ∧ B'.selected j=B.selected j := by
  obtain ⟨L,C,reached,legal,quota,matched,atI,selI,other⟩ :=
    realize_heavy_run R i cell rate floor pos B S ready
  obtain ⟨f,stable,asDrawn⟩ := R.place _ reached
  exact ⟨f,L,C,stable,asDrawn,legal,quota,matched,asDrawn.symm ▸ atI,asDrawn.symm ▸ selI,other⟩

end BHPT.SmallCore.ExceptionalSelected
