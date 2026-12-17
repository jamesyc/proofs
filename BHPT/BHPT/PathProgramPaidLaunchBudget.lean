module
public import BHPT.PathProgramOddCropBuild
public import BHPT.PathCaseAScopedExterior
public import BHPT.PathCaseBMaskLedger
public import BHPT.AtomDecompHdebit
public import BHPT.PathCaseBudgetB

@[expose] public section

/-! The actual post-parity C input spends exactly the residual crop
budget. Both masks and actual endpoint positions retain provenance. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG CPanel CPrecharge PinColor PinMerge Coins Nibble
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {ζ ε π : Rat}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (Y : A.S.D.Installed (hostOrder n))
    (B : BulkBoard A.R (hostOrder n) 5) (M : B.Changes)
    {keep : NativePort (hostOrder n) g→Bool} {tests : List (BulkWatch B.job)} {η : Rat}
    (scope : ScopedActivation (B.policyAt M false) (B.policyAt M true) B.status B.tape
      (A.R.table Y.label Y.slotOK Y.edgeOK)) (Q : B.Built M keep tests η)
local notation "E" => (A.S.exterior_from_scoped A.C A.high A.ok Y B M scope Q)
local notation "O" => (A.R.pay (scope.paid Q.paid Q.purchased))
variable (Z : A.deck.batch.Ports
    (A.S.exterior_from_scoped A.C A.high A.ok Y B M scope Q))
    {PC q : Nat} (R : LeafRoster.BReceipt
      (L:=A.deck.batch.roster (A.S.exterior_from_scoped A.C A.high A.ok Y B M scope Q) Z)
      (H:=(A.S.exterior_from_scoped A.C A.high A.ok Y B M scope Q).residual)
      (OddActual.allEnds (A.S.exterior_from_scoped A.C A.high A.ok Y B M scope Q)) PC q)
local notation "J" => (A.deck.batch.after E Z R)

set_option maxHeartbeats 1500000 in
theorem paid_launch_closed (i : Fin g) (x : Fin (A.deck.batch.family i).order)
    (h : ¬(A.C i).cutInterior x) : R.free i ((J).image i x)=false := by
  apply Bool.eq_false_iff.mpr
  intro p
  exact Z.unused i ((J).image i x) ((R.free_iff _ _).mp p).1 x h rfl

theorem paid_launch_budget (s : NormalStock n F) : BudgetB J := by
  have len := A.S.before_parity A.C A.high A.ok Y O s
  have t := OddActual.stageB_budget E R J rfl rfl len
  exact ⟨t.1,t.2⟩

end BHPT.AtomPrep.Parity.PathOpening
