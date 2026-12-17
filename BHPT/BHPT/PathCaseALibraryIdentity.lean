module
public import BHPT.PathCaseANativePinLibrary

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.PinLibrary
open Coins Nibble Binary PinColor BulkPattern
variable {v g c : Nat} {P : BulkPaint v g c}

/-- The later board's static library has no data dependence on its
placement: supply, structural-list validity and positivity are proofs. -/
theorem same_static (A B : PinLibrary P)
    (ink : A.ink=B.ink) (roster : A.roster=B.roster) (reach : A.reach=B.reach)
    (ground : HEq A.ground B.ground) (floor : A.floor=B.floor)
    (p : A.p=B.p) (writers : HEq A.writers B.writers) (amp : A.amp=B.amp) :
    A=B := by
  cases A
  cases B
  dsimp at *
  subst_vars
  rfl

theorem same_static_hetero {Q : BulkPaint v g c} (A : PinLibrary P) (B : PinLibrary Q)
    (paint : P=Q) (ink : A.ink=B.ink) (roster : A.roster=B.roster) (reach : A.reach=B.reach)
    (ground : HEq A.ground B.ground) (floor : A.floor=B.floor)
    (p : A.p=B.p) (writers : HEq A.writers B.writers) (amp : A.amp=B.amp) :
    HEq A B := by
  cases paint
  exact heq_of_eq (same_static A B ink roster reach ground floor p writers amp)

end BHPT.AtomPrep.PinMerge.PinLibrary
