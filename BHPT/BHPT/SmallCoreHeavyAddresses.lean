module
public import BHPT.SmallCoreHeavyFees

@[expose] public section
namespace BHPT.SmallCore.Heavy
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure
open DiffuseOwner DiffuseOwner.SampleSchedule DiffuseOwner.SampleSchedule.Plan Weighted.Hybrid.TinyTape
variable {F : Family b} {T R : Nat} {A : Source F T R}

noncomputable def address (E : State F) (s : Task F 1 4) :=
  (E.placement s.read.guest).image s.original

/-- No charge can move to a different physical host later. This
identity applies to the seed-to-sample and sample-to-end concatenation. -/
theorem at_end {L : List (Task F 1 4)} {xs : List (Fin b)} {S E : Ledger F 4}
    (tr : Trace A.layout .directed S L xs E) (j : Fin 4) (x : Fin b) :
    E.usage j x=S.usage j x+mass L (fun s => if address E.block s=x then s.increment j else 0) := by
  exact native_trace_actual_charge tr j x

namespace Source

noncomputable def childrenOf (A : Source F T R) (s : Task F 1 4) :=
  children (F s.read.guest) (A.root s.read.guest) (A.seed.live s.read.guest) s.original

noncomputable def debit (A : Source F T R) (E : State F) (x : Fin b)
    (s : Task F 1 4) (u : Task F 1 4) : Rat :=
  if address E s=x then localFee s.read.guest (A.childrenOf s) u else 0

theorem debit0 (A : Source F T R) (E : State F) (x : Fin b)
    (s : Task F 1 4) (u : Task F 1 4) : 0≤A.debit E x s u := by
  unfold debit
  split
  · exact fee0 _ _ _
  · exact Rat.le_refl
end Source

namespace Phases
variable (P : Phases A)
theorem debit_sum {S : Ledger F 4} {xs : List (Fin b)}
    (first : Trace A.layout .directed A.start (P.stream true) xs S)
    (H : P.Finished S (P.stream false)) (x : Fin b) :
    rowMass H.entered (fun e => rowMass P.all (fun s => A.debit H.dest.block x s e.step))
      ≤ (H.dest.usage 1 x:Rat) := by
  rw [MaskGram.rowMass_swap,at_end (P.full_log first H) 1 x]
  change _ ≤ ((0+_:Nat):Rat)
  rw [Nat.zero_add,←rowMass_nat]
  apply rowMass_le
  intro s sm
  have map (u : Task F 1 4→Rat) : rowMass H.entered (fun e => u e.step) =
      rowMass (P.stream false) u := by exact (rowMass_map _ Entry.step u).symm.trans (congrArg (fun V => rowMass V u) H.bill)
  rw [map (A.debit H.dest.block x s)]
  unfold Source.debit
  by_cases eq : address H.dest.block s=x
  · simp only [eq,ite_true]
    obtain ⟨tag,i,u,_,rfl⟩ := P.genuine _ sm
    exact P.local_bill i (children _ (A.root i) (A.seed.live i) u) (children_nd _ _ _ _)
  · simp only [eq,ite_false,rowMass_const,Rat.zero_mul,Rat.natCast_ofNat]
    exact Rat.le_refl

theorem seed_sum {S : Ledger F 4}
    (H : P.Finished S (P.stream false)) (x : Fin b) :
    rowMass H.entered (fun e => rowMass (A.seed.usersOf x) (fun i => e.fee.guestFee i))
      ≤ (2*R^2:Nat)*((101:Rat)/100*exactMean F) := by
  rw [MaskGram.rowMass_swap]
  have bound := rowMass_le (A.seed.usersOf x)
    (fun i => rowMass H.entered (fun e => e.fee.guestFee i))
    (fun _ => (101:Rat)/100*exactMean F) (fun i _ => by
      have q := P.guest_bill H i
      rwa [rowMass_map] at q)
  rw [rowMass_const,Rat.mul_comm] at bound
  exact Rat.le_trans bound (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (A.users x))
    (Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt A.t0)))
end Phases
end BHPT.SmallCore.Heavy
