module
public import BHPT.AtomDecompAAprice

@[expose] public section

/-! The old part of a report is a genuine physical debit, and
separate from both deterministic skeleton and new anchors. Equality
on the winning bank suffices for transporting from a precommitted
row to a completed report. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open PinMerge PinSample Nibble
variable {v g K r : Nat} {F : Family g} {U : AtomDecomposition F K}
    (A : U.Scaffold v) {Z : List (Fin v)} (B : FrozenHubCopies A.hub (A.actualPinPool Z r))

def Agrees (b b' : Coefficient F v) : Prop :=
  ∀ h j,∀ t∈(B.fibre h).bank,
    b (A.pinSite h j).1 (A.pinSite h j).2 (B.copyName t).tip=
    b' (A.pinSite h j).1 (A.pinSite h j).2 (B.copyName t).tip

theorem paid_agrees {b b' : Coefficient F v} (same : A.Agrees B b b')
    {J : List (List B.Copy)} (paid : Joint B.stock J) :
    A.paidScore (B.allocation paid) b=A.paidScore (B.allocation paid) b' := by
  unfold paidScore
  apply congrArg List.sum
  apply List.map_congr_left
  intro h _
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  exact same h j _ (B.choice_mem paid h j)

theorem charged_after {b b' : Coefficient F v} (same : A.Agrees B b b')
    {J : List (List B.Copy)} (paid : Joint B.stock J) {z a : Rat}
    (led : -z<A.paidScore (B.allocation paid) b-A.forecast B b ∧
          A.paidScore (B.allocation paid) b-A.forecast B b<z)
    (cap : Box (A.forecast B b) a) :
    Box (A.paidScore (B.allocation paid) b') (z+a) := by
  rw [←A.paid_agrees B same paid]
  have q : Box (A.paidScore (B.allocation paid) b-A.forecast B b+
      A.forecast B b) (z+a) := Box.add ⟨Rat.le_of_lt led.1,Rat.le_of_lt led.2⟩ cap
  rwa [Rat.sub_add_cancel] at q

end BHPT.AtomPrep.AtomDecomposition.Scaffold
