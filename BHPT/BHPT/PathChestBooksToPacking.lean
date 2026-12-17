module
public import BHPT.PathChestStockAfterBooks

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}


variable {I : Earlier A G} {V : LongRows J A}

variable {u v w d : Nat}

/-- Make a measured readout using the actual row lists of D. -/
theorem readout_books
    (physical : Probed L (E.after R) D.pending M
      (slotRate b q (d+2*q) (hostOrder b)) (tolerance b k))
    (guest : Census L D.pending M
      (slotRate b q (d+2*q) (hostOrder b)) (tolerance b k)) :
    Readout L (E.after R) D.pending M q d k :=
  ⟨true_rowSizes D,physical,guest⟩

/-- The original guest assignment after D and E installation.
All remaining tests are on the actual post-E data. -/
theorem books_to_paid (s : Bindings I D E V) (mask : carries D P M)
    (R : PaidOrdinaryAtoms E.roster.templates)
    (menu : MenuE J L (E.after R) D.pending)
    (stocks : Native b j q g d u v w) (large : launch u v w ≤ b)
    (physical : Probed L (E.after R) D.pending M
      (slotRate b q (d+2*q) (hostOrder b)) (tolerance b (scaleFor u v w)))
    (guest : Census L D.pending M
      (slotRate b q (d+2*q) (hostOrder b)) (tolerance b (scaleFor u v w))) :
    Nonempty (PaidCrops A) :=
  native_paid (join_books s mask R) menu stocks large
    (readout_books physical guest)

theorem books_to_packing (s : Bindings I D E V) (mask : carries D P M)
    (R : PaidOrdinaryAtoms E.roster.templates)
    (menu : MenuE J L (E.after R) D.pending)
    (stocks : Native b j q g d u v w) (large : launch u v w ≤ b)
    (physical : Probed L (E.after R) D.pending M
      (slotRate b q (d+2*q) (hostOrder b)) (tolerance b (scaleFor u v w)))
    (guest : Census L D.pending M
      (slotRate b q (d+2*q) (hostOrder b)) (tolerance b (scaleFor u v w))) :
    Nonempty (Packing b Fam) := by
  obtain ⟨paid⟩ := books_to_paid s mask R menu stocks large physical guest
  exact paid.finish

end BHPT.PathCase.StageG
