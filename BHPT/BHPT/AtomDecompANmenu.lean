module
public import BHPT.AtomDecompANedge

@[expose] public section

/-! Both colour menus use the same masks as the ordinary menu;
only the sequence of conditional kernels changes. -/
namespace BHPT.AtomPrep.PinMerge.BulkLocal
open Coins Nibble Binary
variable {v g c K r : Nat} {S : AtomTemplate v g} {P : BulkPaint v g c}
    {I : BulkInk c} {home : Fin g→Fin v→Prop} {p α ρ : Rat}
    (L : BulkLocal S P I home r p ρ) (U : SpurChain L.root)

noncomputable def menu (aux : Bool) : BulkMenu S P :=
  { L.book aux with ideal := U.ideal L.trials L.positive }

theorem marked_fence (aux : Bool) : (L.menu U aux).Static (L.ground.exclusions S) :=
  L.ground.static (fun _ => rfl) L.injective

theorem marked_calibration (aux : Bool) (α1 : 1≤α) (cap : (v:Rat)*p≤α)
    (rank : S.free≤K) : (L.menu U aux).Calibrated K α ρ :=
  (L.menu U aux).calibrated_steps _ L.trials.nonneg (U.actual_length _ L.positive)
    rfl _ _ α1 cap rank Rat.le_refl

def marked_rule (aux : Bool) (cap : (v:Rat)*p≤α) : BulkRules (L.menu U aux) α where
  p := p
  lo := L.trials.nonneg
  cap := cap
  steps := U.actualSteps L.trials
  size := U.actual_length _ L.positive
  prior := rfl

end BHPT.AtomPrep.PinMerge.BulkLocal
