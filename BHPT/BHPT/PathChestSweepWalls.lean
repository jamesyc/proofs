module
public import BHPT.PathChestSweepInventory

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  (S : Sweep A)
  {D : DBook A L S.remainder j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

variable {V : LongRows J A}

open CPrecharge


/-- A ban computed solely from paid sites in this guest. Entries
include all fixed sites of C, not just the freely chosen labels. -/
def Sweep.occupied (i : Fin m) (x : Fin (hostOrder b)) :=
  ∃ r∈S.bills,r.job.guest=i ∧ ∃ u,r.walk.site u=x

structure Segregated (S : Sweep A)
    (D : DBook A L S.remainder j q) {P : PaidOrdinaryAtoms D.roster.templates}
    (E : EBook A (D.afterGraph P) t) (V : LongRows J A) : Prop where
  shortLong : ∀ i z, D.guest i ≠ V.owner z
  shortSeven : ∀ i z, D.guest i ≠ (E.origin z).1
  longSeven : ∀ i z, V.owner i ≠ (E.origin z).1
  wallD : ∀ i x, S.occupied (D.guest i) x → D.before i x = false
  wallE : ∀ i x, S.occupied i x → E.free i x = false
  wallF : ∀ i x, S.occupied (V.owner i) x → J.free i x = false

theorem Sweep.from_real :
    ∃ I : Earlier A S.remainder,
      (∀ a,I.early a ↔ ∃ i∈S.W,S.labels.owner i=a) ∧
      ∀ a h x,(I.run a h).interior x → S.occupied a.1 x := by
  obtain ⟨r,domain,_,trace⟩ :=
    CPrecharge.original_trace A S.W S.labels S.bills S.jobs S.distinct S.separate
  refine ⟨paidEarlier r,domain,?_⟩
  intro a h x hp
  obtain ⟨i,hi,e,k,_⟩ := trace a h
  obtain ⟨y,_,_,p⟩ := (k x).mp hp
  exact ⟨i,hi,(S.labels.row i.job (S.listed hi)).trans (congrArg Sigma.fst e),y,p⟩

end BHPT.PathCase.StageG
