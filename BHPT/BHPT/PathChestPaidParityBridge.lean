module
public import BHPT.PathChestPaidArms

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


def beforePairs (D : DBook A L G j q) {P : PaidOrdinaryAtoms D.roster.templates}
    (E : EBook A (D.afterGraph P) t) (J : FProgram (hostOrder b) g n) :=
  outerPairs D ++ rosterPairs E.roster ++ requestsOf J

theorem old_parity (R : PaidOrdinaryAtoms E.roster.templates)
    (prior : ∀ x,edgeIncidence x G.edges%2 =
      endIncidence x (beforePairs D E J)%2)
    (x : Fin (hostOrder b)) :
    edgeIncidence x (E.after R).edges%2 =
    (endIncidence x (L.pendingPairs D.pending) + endIncidence x (requestsOf J))%2 := by
  have d := edgeIncidence_perm x (D.exact_graph P)
  have e := edgeIncidence_perm x (E.ledger R)
  rw [edgeIncidence_append] at d e
  have u := arm_parity D P x
  have w : edgeIncidence x (E.paid R)%2 = endIncidence x (rosterPairs E.roster)%2 :=
    roster_parity E.roster R x
  have r := prior x
  rw [beforePairs,ends_concat,ends_concat] at r
  omega

def targetDiag (D : DBook A L G j q) {P : PaidOrdinaryAtoms D.roster.templates}
    (E : EBook A (D.afterGraph P) t) (J : FProgram (hostOrder b) g n) (s : Bool) :=
  edgeDiag E.side (D.afterGraph P).edges s + longDiag J E.side s - ((j:Int)*q + 3*n)

theorem target_debited (R : PaidOrdinaryAtoms E.roster.templates)
    (ok : ∀ a∈R.choices,E.roster.positionLegal a)
    (paid : ∀ z,E.debit z = targetDiag D E J z) (z : Bool) :
    edgeDiag E.side (E.after R).edges z + longDiag J E.side z =
      (D.pending.length:Int)+3*n := by
  have h : edgeDiag E.side (E.after R).edges z + E.debit z =
      edgeDiag E.side (D.afterGraph P).edges z := E.diag_ledger R ok z
  rw [D.pending_length,Int.natCast_mul]
  rw [paid z,targetDiag] at h
  omega

end BHPT.PathCase.StageG
