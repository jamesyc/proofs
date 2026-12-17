module
public import BHPT.PathChestOpeningChoice

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}

variable {n m t : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  (U : Orders c d k)
  {D : DBook A L G (U.middle b) (U.pending b)} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t}
  {J : FProgram (hostOrder b) (U.long b) n}
  {M : Fin (U.middle b) → List (Fin (hostOrder b))}
  {I : Earlier A G} {V : LongRows J A}


/-- The pre-F boundary with one natural-number threshold. The
parameters D, P, E, R are actual job books and paid atom selections;
no shift of j,r,g,d is possible after the tests. -/
theorem calibrated_paid_paths
    (large : U.threshold ≤ b)
    (bind : Bindings I D E V)
    (mask : carries D P M)
    (R : PaidOrdinaryAtoms E.roster.templates)
    (before : G.edges.length =
      11*(U.middle b*U.pending b) + 7*t + 11*n)
    (visible : TrueRoom J L (E.after R) D.pending E.side U.h U.l (U.errors b))
    (physical : Probed L (E.after R) D.pending M
      (slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)) (tolerance b U.K))
    (guest : Census L D.pending M
      (slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)) (tolerance b U.K)) :
    Nonempty (PaidCrops A) :=
  books_to_paid bind mask R
    (visible.menu (U.margins large) D.pending_nodup (seven_debit R before))
    (U.stocks large) (U.runway large) physical guest

theorem calibrated_paths
    (large : U.threshold ≤ b)
    (bind : Bindings I D E V)
    (mask : carries D P M)
    (R : PaidOrdinaryAtoms E.roster.templates)
    (before : G.edges.length =
      11*(U.middle b*U.pending b) + 7*t + 11*n)
    (visible : TrueRoom J L (E.after R) D.pending E.side U.h U.l (U.errors b))
    (physical : Probed L (E.after R) D.pending M
      (slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)) (tolerance b U.K))
    (guest : Census L D.pending M
      (slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)) (tolerance b U.K)) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := calibrated_paid_paths U large bind mask R before visible physical guest
  exact paid.finish

/-- A closed endpoint for the late-stage inequalities, not a
threshold for producing the earlier random sample or menus. -/
def openingThreshold (c d k : Nat) := (standardOrders c d k).threshold

end BHPT.PathCase.StageG
