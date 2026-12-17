module
public import BHPT.PathChestPaidWorking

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


variable {h l r : Nat}

/-- Ordinary job data fixed before the D/E sampling. -/
structure TaskRegister (D : DBook A L G j q) {P : PaidOrdinaryAtoms D.roster.templates}
    (E : EBook A (D.afterGraph P) t) (J : FProgram (hostOrder b) g n) : Prop where
  sl : ∀ i,E.side (L.left.toFun i)=false
  sr : ∀ i,E.side (L.right.toFun i)=true
  ends : ∀ i, (J.ends i).1≠L.special ∧ (J.ends i).2≠L.special
  wall : ∀ a,J.free a L.special=false
  quota : ∀ a,(jobsOf J a).length ≤ g
  lower : ∀ a,g ≤ 2*(jobsOf J a).length

theorem true_room (R : PaidOrdinaryAtoms E.roster.templates) (tasks : TaskRegister D E J)
    (ok : ∀ a∈R.choices,E.roster.positionLegal a)
    (live : Live L G) (paid : ∀ z,E.debit z = targetDiag D E J z)
    (prior : ∀ x,edgeIncidence x G.edges%2 = endIncidence x (beforePairs D E J)%2)
    (obs : Frequency J L (E.after R) D.pending E.side h l r) :
    TrueRoom J L (E.after R) D.pending E.side h l r :=
  ⟨tasks.sl,tasks.sr,(live.two R).active,(live.two R).noMate,
    tasks.ends,tasks.wall,tasks.quota,tasks.lower,obs.menus,obs.common,
    old_parity R prior,target_debited R ok paid,obs.uniform⟩

def paidEarlier (r : CPrecharge.PaidOriginal A G) : Earlier A G :=
  ⟨r.early,r.route,(fun a h => Or.inl ⟨r.start a h,r.finish a h⟩),r.old,
    r.guest,r.physical,r.out⟩

end BHPT.PathCase.StageG
