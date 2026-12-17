module
public import BHPT.AtomDecompAEwire

@[expose] public section

/-! A board may use any previously listed survey that realizes these
static fields. The seed and the survey use the same filler-independent
rooted assignment law. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary PinColor BulkPattern
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c)

noncomputable def survey : PinSurvey R B.paint where
  ink := B.ink
  roster := B.bank.roster
  reach := B.reach
  ground := B.sparse.ground B.bank.roster B.reach
  floor := B.floor
  positive := B.bank.positive
  small := B.bank.probability
  supply := B.supply
  p := B.p
  law a := (B.cell a).source
  trials a := (B.cell a).trials
  amp := B.amp
  one := B.window.constant
  bounded := B.rate

variable {H : List (HubPlacement v g)} (h : {h // h∈H})
    {a : Fin D.jobs.length} (T : B.Entry a)

def legalPivot (B : BulkBoard R v c) {a} (T : B.Entry a) (h : HubPlacement v g) :=
  T.pivot∉(B.sparse.ground B.bank.roster B.reach).banned (.inr h.guest)

theorem gate_of_pivot (ok : B.legalPivot T h.val) :
    B.survey.gate h.val a T.pivot T.shape :=
  ⟨T.size,T.few,T.hit,ok⟩

theorem surveyed (ok : B.legalPivot T h.val) :
    T.probe B.supply B.bank.probability h B.amp
      (Rat.le_trans (by decide) B.window.constant) B.rate =
    B.survey.probe h.val a T.pivot T.leading T.shape (B.gate_of_pivot h T ok) := by
  unfold BulkDemand.probe BulkSelection.roleTest
  rw [B.shape]
  rfl

theorem surveyed_mem (X : BulkHubOffer B.paint H) (ok : B.legalPivot T h.val) :
    (T.probe B.supply B.bank.probability h B.amp
      (Rat.le_trans (by decide) B.window.constant) B.rate).column (X.active _ h.property)
       ∈ B.survey.columns X := by
  rw [B.surveyed h T ok]
  exact B.survey.member X h a T.pivot T.leading T.shape (B.gate_of_pivot h T ok)

end BHPT.AtomPrep.PinMerge.BulkBoard
