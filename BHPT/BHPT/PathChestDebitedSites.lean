module
public import BHPT.PathChestPaidDouble

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

def debitedSite (I : Earlier A G) {D : DBook A L G j q}
    (P : PaidOrdinaryAtoms D.roster.templates)
    {E : EBook A (D.afterGraph P) t} (R : PaidOrdinaryAtoms E.roster.templates)
    (a : CropAddress C) (x : Fin (hostOrder b)) :=
  (∃ ha, (I.run a ha).interior x) ∨
  (∃ i z, a = pairedAddr D i z ∧ doubleSites D P i z x) ∨
  ∃ i, a = E.origin i ∧ (E.installed R i).interior x


variable {I : Earlier A G} {V : LongRows J A}

variable {a c : CropAddress C} {x : Fin (hostOrder b)} {e : Edge (hostOrder b)}

theorem seven_open {i} (h : (E.installed R i).interior x) :
    E.free (E.origin i).1 x = true :=
  E.roster.preserves_mask R i _ h

theorem debitedSite_out (h : debitedSite I P R a x) {y : Fin (Fam a.1).order}
    (ext : ¬(C a.1).cutInterior y) : x ≠ A.image a.1 y := by
  rintro rfl
  rcases h with ⟨j,p⟩ | ⟨i,z,rfl,p⟩ | ⟨i,rfl,p⟩
  · exact I.old a j _ ext p
  · exact Bool.noConfusion ((double_before p).symm.trans (D.blocked i _ ext))
  · exact Bool.noConfusion ((seven_open p).symm.trans (E.oldForbidden _ _ ext))

theorem debitedSite_unique (s : Bindings I D E V) (same : a.1 = c.1)
    (h : debitedSite I P R a x) (k : debitedSite I P R c x) : a=c := by
  rcases h with ⟨l,p⟩ | ⟨i,z,rfl,p⟩ | ⟨i,rfl,p⟩ <;>
    rcases k with ⟨l',p'⟩ | ⟨i',z',rfl,p'⟩ | ⟨i',rfl,p'⟩
  · exact I.separate _ _ l l' x same p p'
  · exact Bool.noConfusion ((s.closedD _ l i' x same p).symm.trans (double_before p'))
  · have t := s.closedE _ l x p
    rw [same,seven_open p'] at t
    exact Bool.noConfusion t
  · exact Bool.noConfusion ((s.closedD _ l' i x same.symm p').symm.trans (double_before p))
  · obtain rfl := D.guestInj (show D.guest i = D.guest i' from same)
    rw [double_unique p p']
  · exact False.elim (s.shortSeven i i' same)
  · have t := s.closedE _ l' x p'
    rw [← same,seven_open p] at t
    exact Bool.noConfusion t
  · exact False.elim (s.shortSeven i' i same.symm)
  · by_cases ii : i=i'
    · rw [ii]
    · exact False.elim (E.roster.actualSlot_disjoint R ii same p p')

end BHPT.PathCase.StageG
