module
public import BHPT.AtomBulkFinishScoreCharge

@[expose] public section

/-! # Paid S scores, grouped by guest or by host -/

namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern Decomp AtomDecomposition
variable {v g c j K : Nat} {S : Fin j→AtomTemplate v g}
    {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}

namespace BulkBoard.Built
variable {B : BulkBoard R v c} {keep : NativePort v g→Bool}
    {tests : List (BulkWatch B.job)} {η : Rat}
    (Q : B.Built B.noChanges keep tests η)
    (q : ScoreTable B.job)

theorem score_close (L : Stripe v g) (support : L.holds q)
    (requested : B.scoreWatch L q∈tests) :
    Box (B.scorePaid Q.paid q-B.scorePrice q) (η*(v:Rat)) := by
  rw [←B.score_mean L q support,←B.score_value L q support]
  exact Q.watch _ requested

theorem score_row (i : Fin g)
    (out : ∀ a x y,(B.job a).guest≠i→q a x y=0)
    (requested : B.scoreWatch (.row i) q∈tests) :
    Box (B.scorePaid Q.paid q-B.scorePrice q) (η*(v:Rat)) := by
  apply Q.score_close q _ _ requested
  exact fun a x y nz => (Stripe.at_row i _).mpr (Classical.byContradiction
    (fun no => nz (out a x y no)))

theorem score_column (z : Fin v)
    (out : ∀ a x y,y≠z→q a x y=0)
    (requested : B.scoreWatch (.column z) q∈tests) :
    Box (B.scorePaid Q.paid q-B.scorePrice q) (η*(v:Rat)) := by
  apply Q.score_close q _ _ requested
  exact fun a x y nz => (Stripe.at_column z _).mpr (Classical.byContradiction
    (fun no => nz (out a x y no)))

end BulkBoard.Built
end BHPT.AtomPrep.PinMerge
