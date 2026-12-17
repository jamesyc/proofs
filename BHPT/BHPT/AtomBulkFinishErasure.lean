module
public import BHPT.AtomBulkFinishTwoWay
public import BHPT.AtomDecompXsparse

@[expose] public section

/-! # The dynamic omission invoice (C)

Assign every affected ordinary site to the original job that was
hit. A single ball test on a later attachment and the true
predecessor ball tests together suffice. The column estimate
charges the actual, uncut occurrence tariff and does not demand
any independence after exposure. -/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

namespace BulkBoard
open AtomDecomposition.Expansion
variable (B : BulkBoard R v c)

def radius := (B.degree+1)^B.reach+B.edits

def Sparse := ∀ u,(B.sparse.forbidden u).length≤B.edits

def Earlier := B.prior=R.prior B.label

noncomputable abbrev ground := B.sparse.ground B.bank.roster B.reach

theorem ball (thin : B.Sparse) (u) : (B.ground.banned u).length≤B.radius := by
  change (bulkBallHosts _ _ _ ++ B.sparse.forbidden _).length≤_
  rw [List.length_append]
  exact Nat.add_le_add (bulk_ball_cap _ _ B.bank.cap _) (thin u)

theorem row_ball (thin : B.Sparse) (u) :
    ((List.finRange v).filter (nearAt B.ground u)).length≤B.radius := by
  apply Nat.le_trans _ (B.ball thin (.inl u))
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro x m
  exact of_decide_eq_true (List.mem_filter.mp m).2

theorem column_ball (thin : B.Sparse) (y) :
    ((List.finRange v).filter fun x => nearAt B.ground x y).length≤B.radius := by
  apply Nat.le_trans _ (B.ball thin (.inl y))
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro x m
  exact B.ground.flip _ _ (of_decide_eq_true (List.mem_filter.mp m).2)

noncomputable def lost (i : Fin g) (y : Fin v) :=
  R.lostWeight i (fun a => (B.job a).rowWeight) (B.label i) (nearAt B.ground) y

theorem loss_entry (early : B.Earlier) (T : BulkReport B i) (y : Fin v)
    (one : T.targets=[y]) : B.volume i T.omitted ≤ B.lost i y := by
  apply DegreeLedger.sum_map_le
  intro a ma
  by_cases gone : R.lost i (B.label i) (nearAt B.ground) y a
  · rw [ite_eq_left gone]
    apply DegreeLedger.sum_map_le
    intro x _
    rw [BulkReport.omitted]
    split
    · exact Nat.zero_le _
    exact T.small _ _
  rw [ite_eq_right gone]
  have gi : (D.job a).1=i := B.here ma
  have zero (x : B.Idx a) : T.omitted a x=0 := by
    rw [BulkReport.omitted]
    split
    · rfl
    rename_i h
    apply Classical.byContradiction
    intro z
    rw [show B.prior=R.prior B.label from early] at h
    obtain ⟨t,m,w⟩ := R.native_miss B.label B.slots B.edges (T.item a x) (B.shape a) h
    rw [(T.caps a x z).1,one,List.mem_singleton] at m
    subst t
    exact gone (gi ▸ w)
  rw [show T.omitted a=(fun _ => 0) from funext zero,DegreeLedger.sum_map_const,Nat.zero_mul]
  exact Nat.le_refl _

theorem loss_row (thin : B.Sparse) (cost : D.Costed w N limit) (i : Fin g)
    (within : (F i).order≤N) :
    ((List.finRange v).map (B.lost i)).sum≤3*(B.radius*(3*N)) :=
  Nat.le_trans (R.row_loss cost i _ (B.label i) _ _ (B.row_ball thin))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (R.total_within B.label B.slots B.edges cost i within)))

theorem loss_column {cap : Nat} (thin : B.Sparse) (cost : D.Costed w N limit)
    (dom : D.Recrop U) (mask : U.SmallCapture B.radius cap B.label) (y : Fin v) :
    ((List.finRange g).map fun i => B.lost i y).sum ≤ 2*cap :=
  mask.bill_union cost dom R _ B.slots B.edges (fun _ => Nat.le_refl _) _ y
    (B.column_ball thin y)

theorem slot_ledger (early : B.Earlier) (cost : D.Costed w N limit)
    (within : (F i).order≤N) (y : Fin v) (q : B.Field Rat) (ok : B.coefficients q) :
    let T := B.census i y q ok
    BulkDeviation ((v:Rat)*B.actual i y q-B.slotPrice i y*(B.ideal i y q+T.delivered))
      (BulkReport.error B*((3*N:Nat):Rat)+T.surcharge*(R.exceptionCost B.label B.slots B.edges i:Rat))
      (T.ticket*(B.lost i y:Rat)) (∀ a∈D.atGuest i,∀ x,0≤q a x) :=
  (B.signed_census i y q ok cost within).weaken Rat.le_refl
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr
      (B.loss_entry early (B.census i y q ok) y rfl)) (B.census i y q ok).ticket0) id

end BulkBoard
end BHPT.AtomPrep.PinMerge
