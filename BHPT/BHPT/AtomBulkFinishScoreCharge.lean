module
public import BHPT.AtomBulkFinishScorePayment

@[expose] public section

/-! # From arbitrary entry arrays to outcome and fractional reference -/

namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern Decomp AtomDecomposition
variable {v g c j K : Nat} {S : Fin j→AtomTemplate v g}
    {F : Family g} {D : AtomDecomposition F K} {R : D.Expansion}

namespace BulkBoard
variable (B : BulkBoard R v c)

noncomputable def scoreWatch (L : Stripe v g) (q : ScoreTable B.job) := scored L q

noncomputable def scorePaid (P : PaidOrdinaryAtoms B.job) (q : ScoreTable B.job) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((List.finRange (B.job a).free).map fun x => q a x ((P.pick a).atFree x)).sum).sum

noncomputable def scorePrice (q : ScoreTable B.job) :=
  ((List.finRange g).map fun i =>
    ((List.finRange v).map fun y => B.actual i y (fun a x => q a x y)).sum).sum

theorem score_value (L : Stripe v g) (q : ScoreTable B.job)
    (support : L.holds q) (P : PaidOrdinaryAtoms B.job) :
    (B.scoreWatch L q).cost P.choices=B.scorePaid P q :=
  scored_collected L q support P

theorem score_mean (L : Stripe v g) (q : ScoreTable B.job) (support : L.holds q) :
    B.watchMean B.noChanges (B.scoreWatch L q)=B.scorePrice q := by
  rw [watchMean,B.basic]
  change (scored L q).mean (B.program.live B.status B.tape)
    (B.program.normalized B.status B.tape)=_
  rw [B.program.scored_prediction B.status B.tape L q support,scorePrice,←all_guests]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [rat_sum_map_swap]
  rfl

theorem score_meter_row {u : Rat} (u1 : 1≤u) (i : Fin g)
    (q : ScoreTable B.job) (cap : ∀ a x y,Box (q a x y) 1) :
    BulkMeter B.job u (B.scoreWatch (.row i) q) :=
  score_tariff _ _ _ (by grind) (fun a x y => (cap a x y).weaken u1)

theorem score_meter_column {u : Rat} (u1 : 1≤u) (y : Fin v)
    (q : ScoreTable B.job) (cap : ∀ a x y,Box (q a x y) 1) :
    BulkMeter B.job u (B.scoreWatch (.column y) q) :=
  score_tariff _ _ _ (by grind) (fun a x y => (cap a x y).weaken u1)

end BulkBoard
end BHPT.AtomPrep.PinMerge
