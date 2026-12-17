module
public import BHPT.SmallCoreAssistedInterleave

@[expose] public section

namespace BHPT.SmallCore.Assisted.CoreRun

variable {T : Tree} {A : Graph w} {old : List (Fin T.order)}
  {P : PartialEmbedding T.graph A old} {steps : List (CoreMove T.order)}

/-- Count only actual center palettes along the native mixed run.
Deterministic donor moves must still have a real edge payment but do
not enter the denominator or the list of weighted tests. -/
def localStock (Q : List (Fin w)) (floor : Nat) :
    {old : List (Fin T.order)}→{P : PartialEmbedding T.graph A old}→
      {steps : List (CoreMove T.order)}→CoreRun T A old P steps→Prop
  | _, _, _, .finish => True
  | _, _, _, .donor _ _ _ _ _ next => localStock Q floor next
  | _, _, _, .center _ L _ _ _ _ next =>
    floor≤L.length ∧ L⊆Q ∧ ∀ a,localStock Q floor (next a)

theorem stock_of_local (R : CoreRun T A old P steps) (Q : List (Fin w)) (floor : Nat)
    (good : localStock Q floor R) : R.stock Q floor := by
  induction R with
  | finish => exact ⟨trivial,trivial⟩
  | donor _ _ _ _ _ _ ih => exact ih good
  | center _ _ _ _ _ _ _ ih =>
    exact ⟨⟨good.1,fun a => (ih a (good.2.2 a)).1⟩,
      ⟨good.2.1,fun a => (ih a (good.2.2 a)).2⟩⟩

end BHPT.SmallCore.Assisted.CoreRun
