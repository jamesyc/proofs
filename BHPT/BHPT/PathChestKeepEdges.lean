module
public import BHPT.PathChestPaidStems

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

variable {a c : CropAddress C} {x : Fin (hostOrder b)} {e : Edge (hostOrder b)}

theorem debitedEdge_unique (h : debitedEdge I P R a e)
    (l : debitedEdge I P R c e) : a=c := by
  rcases h with ⟨k,u⟩|⟨i,z,s,rfl,u⟩|⟨i,rfl,u⟩ <;>
    rcases l with ⟨k',w⟩|⟨i',z',s',rfl,w⟩|⟨i',rfl,w⟩
  · exact I.unique _ _ k k' e u w
  · exact False.elim (I.out _ k e u ((D.route P _ _ _).edges_sub w))
  · exact False.elim (I.out _ k e u
      (Hall.mem_without.mp ((E.installed R _).edges_sub w)).1)
  · exact False.elim (I.out _ k' e w ((D.route P _ _ _).edges_sub u))
  · exact stem_unique u w
  · exact False.elim ((Hall.mem_without.mp ((E.installed R _).edges_sub w)).2 (stem_paid u))
  · exact False.elim (I.out _ k' e w
      (Hall.mem_without.mp ((E.installed R _).edges_sub u)).1)
  · exact False.elim ((Hall.mem_without.mp ((E.installed R _).edges_sub u)).2 (stem_paid w))
  · by_cases p : i=i'
    · rw [p]
    · exact False.elim (E.roster.actualEdge_disjoint R p u w)

/-- Record the pre-F role and all older payments of one staged
route. Its job number is the original crop index. -/
structure Recorded (I : Earlier A G) {D : DBook A L G j q}
    (P : PaidOrdinaryAtoms D.roster.templates)
    {E : EBook A (D.afterGraph P) t} (R : PaidOrdinaryAtoms E.roster.templates)
    (V : LongRows J A) (a : CropAddress C)
    (T : Staged J L D.pending M A.residual k) : Prop where
  endpoints : aligned T.first T.last (startAt A a) (stopAt A a)
  job : ∀ u, T.key=some u → planned D V a u
  site : ∀ x, T.stored x → debitedSite I P R a x
  edge : ∀ e, e∈T.storedEdges → debitedEdge I P R a e

def RecordedAt (I : Earlier A G) {D : DBook A L G j q}
    (P : PaidOrdinaryAtoms D.roster.templates)
    {E : EBook A (D.afterGraph P) t} (R : PaidOrdinaryAtoms E.roster.templates)
    (V : LongRows J A) (M : Fin j → List (Fin (hostOrder b))) (a : CropAddress C) : Prop :=
  ∃ T : Staged J L D.pending M A.residual (lengthAt a), Recorded I P R V a T

theorem length_cast {T : Staged J L D.pending M A.residual k} (h : lengthAt a = k)
    (paid : Recorded I P R V a T) : RecordedAt I P R V M a := by
  subst k
  exact ⟨T,paid⟩

end BHPT.PathCase.StageG
