module
public import BHPT.PathChestProbeDObservers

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




def Orders.finalRates (b : Nat) :=
  slotRate b (U.pending b) (U.slack b+2*U.pending b) (hostOrder b)

theorem Orders.menuLarge (large : U.threshold ≤ b) :
    16≤hostOrder b := by
  have u := U.constants.2.1
  unfold Orders.threshold at large
  unfold hostOrder
  omega

/-- A pre-sampling E packet. The stock identities and side words
depend on D but not the selected E runs or the graph after E. -/
structure EPacket {n m : Nat} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
    {C : Plans B} {A : Exterior C b}
    (U : Orders c d k) (S : Sweep A)
    (D : DBook A L S.remainder (U.middle b) (U.pending b))
    (P : PaidOrdinaryAtoms D.roster.templates)
    {J : FProgram (hostOrder b) (U.long b) n} (V : LongRows J A) (t : Nat) where
  E : EBook A (D.afterGraph P) t
  names : S.distributed D E V
  separation : Segregated S D E V
  tasks : TaskRegister D E J
  debit : ∀ s,E.debit s=targetDiag D E J s
  Δ : Rat
  menu : MenuPlan E.roster.templates 8 17 Δ
  ok : ∀ x∈menu.T,E.roster.positionLegal x
  stats : EForecast E L J D.pending (afterWalls D P)
    (remain menu.T menu.w) (U.finalRates b) (tolerance b U.K) Δ U.h U.l (U.errors b)

end BHPT.PathCase.StageG
