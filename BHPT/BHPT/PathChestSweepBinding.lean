module
public import BHPT.PathChestSweepWalls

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


theorem Sweep.bind (names : S.distributed D E V) (closed : Segregated S D E V) :
    ∃ I : Earlier A S.remainder, Bindings I D E V := by
  obtain ⟨I,early,kept⟩ := S.from_real
  refine ⟨I,?_,closed.shortLong,closed.shortSeven,closed.longSeven,?_,?_,?_⟩
  · intro a
    rw [early]
    exact S.edition names a
  · intro a h i x eq hx
    apply closed.wallD
    rw [←eq]
    exact kept a h x hx
  · exact fun a h x hx => closed.wallE _ x (kept a h x hx)
  · intro a h i x eq hx
    apply closed.wallF
    rw [←eq]
    exact kept a h x hx

/-- A literal C sweep can be taken straight from the addressable
menu algorithm. No arbitrary choice of an Earlier receipt occurs. -/
theorem Sweep.run {W : List (CWork A)} (names : Binding A W)
    (ignore : List (Fin (hostOrder b))) (r f d rows hot maxLen : Nat)
    (H : Work.Input W ignore r f d rows hot maxLen) :
    ∃ S : Sweep A, S.W = W ∧ S.before=W.map names.owner ∧
      ∀ x,column (visits (Work.entries S.bills)) x≤r+column (Work.plannedSites W) x := by
  obtain ⟨bills,ordered,clean,sep,planned,bound⟩ :=
    Work.sweep W ignore r f d rows hot maxLen H
  exact ⟨⟨W,names,bills,ordered,clean,sep,planned⟩,rfl,rfl,bound⟩

end BHPT.PathCase.StageG
