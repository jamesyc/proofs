module
public import BHPT.PathChestSweepBinding

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}

variable {n m t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  (U : Orders c d k)
  (S : Sweep A)
  {D : DBook A L S.remainder (U.middle b) (U.pending b)} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t}
  {J : FProgram (hostOrder b) (U.long b) n}
  {M : Fin (U.middle b) → List (Fin (hostOrder b))}
  {V : LongRows J A}


/-- Single handoff through all the physical receipts C--G.
No hypotheses about lengths, parity or availability at the odd
label are imposed on later stocks. The observations are on the
actual live data, in particular the literal after-D masks. -/
theorem swept_paid_paths_live
    (large : U.threshold ≤ b) (start : BudgetB A)
    (Cpaid : Live L S.remainder) (names : S.distributed D E V)
    (separation : Segregated S D E V)
    (R : PaidOrdinaryAtoms E.roster.templates)
    (jobs : TaskRegister D E J) (ok : ∀ a∈R.choices,E.roster.positionLegal a)
    (paid : ∀ z,E.debit z = targetDiag D E J z)
    (observed : Frequency J L (E.after R) D.pending E.side U.h U.l (U.errors b))
    (physical : Probed L (E.after R) D.pending (afterWalls D P)
      (slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)) (tolerance b U.K))
    (guest : Census L D.pending (afterWalls D P)
      (slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)) (tolerance b U.K)) :
    Nonempty (PaidCrops A) := by
  obtain ⟨_,B⟩ := S.bind names separation
  exact calibrated_paid_paths U large B (afterWalls_carry D P) R (S.stock names start)
    (true_room R jobs ok Cpaid paid (S.parity names start) observed)
    physical guest

theorem swept_paths_live
    (large : U.threshold ≤ b) (start : BudgetB A)
    (Cpaid : Live L S.remainder) (names : S.distributed D E V)
    (separation : Segregated S D E V)
    (R : PaidOrdinaryAtoms E.roster.templates)
    (jobs : TaskRegister D E J) (ok : ∀ a∈R.choices,E.roster.positionLegal a)
    (paid : ∀ z,E.debit z = targetDiag D E J z)
    (observed : Frequency J L (E.after R) D.pending E.side U.h U.l (U.errors b))
    (physical : Probed L (E.after R) D.pending (afterWalls D P)
      (slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)) (tolerance b U.K))
    (guest : Census L D.pending (afterWalls D P)
      (slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)) (tolerance b U.K)) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := swept_paid_paths_live U S large start Cpaid names separation R jobs ok paid observed physical guest
  exact paid.finish

theorem swept_paths
    (large : U.threshold ≤ b) (start : BudgetB A)
    (Cpaid : Sweep.exclusive L A S.W) (names : S.distributed D E V)
    (separation : Segregated S D E V)
    (R : PaidOrdinaryAtoms E.roster.templates)
    (jobs : TaskRegister D E J) (ok : ∀ a∈R.choices,E.roster.positionLegal a)
    (paid : ∀ z,E.debit z = targetDiag D E J z)
    (observed : Frequency J L (E.after R) D.pending E.side U.h U.l (U.errors b))
    (physical : Probed L (E.after R) D.pending (afterWalls D P)
      (slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)) (tolerance b U.K))
    (guest : Census L D.pending (afterWalls D P)
      (slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)) (tolerance b U.K)) :
    Nonempty (Packing b Fam) :=
  swept_paths_live U S large start (S.clean Cpaid) names separation R jobs ok paid observed physical guest

end BHPT.PathCase.StageG
