module
public import BHPT.PathChestKeepSites

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {b j q n m g t k : Nat} {L : SideLayout b}
  {G : Graph (hostOrder b)} {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {A : Exterior C b}
  {D : DBook A L G j q} {P : PaidOrdinaryAtoms D.roster.templates}
  {E : EBook A (D.afterGraph P) t} {R : PaidOrdinaryAtoms E.roster.templates}
  {J : FProgram (hostOrder b) g n} {M : Fin j → List (Fin (hostOrder b))}

theorem stem_paid {i z s e} (h : e∈(D.route P i z s).edges) :
    e∈D.paidEdges P := by
  let k := DBook.ord ((i,z),s)
  refine List.mem_flatMap.mpr ⟨⟨k,P.pick k⟩,P.pick_mem k,?_⟩
  change e∈(P.pick k).edges
  rw [← D.roster.actualEdges]
  exact h

theorem stem_unique {i z s a c l e}
    (h : e∈(D.route P i z s).edges) (k : e∈(D.route P a c l).edges) :
    pairedAddr D i z = pairedAddr D a c := by
  by_cases w : DBook.ord ((i,z),s) = DBook.ord ((a,c),l)
  · have eq := DBook.ord_inj w
    exact congrArg (fun p => pairedAddr D p.1.1 p.1.2) eq
  · exact False.elim (D.roster.actualEdge_disjoint P w h k)

theorem seven_paid {i e} (h : e∈(E.installed R i).edges) : e∈E.paid R := by
  refine List.mem_flatMap.mpr ⟨⟨i,R.pick i⟩,R.pick_mem i,?_⟩
  change e∈(R.pick i).edges
  rw [← E.roster.actualEdges]
  exact h

def debitedEdge (I : Earlier A G) {D : DBook A L G j q}
    (P : PaidOrdinaryAtoms D.roster.templates)
    {E : EBook A (D.afterGraph P) t} (R : PaidOrdinaryAtoms E.roster.templates)
    (a : CropAddress C) (e : Edge (hostOrder b)) :=
  (∃ ha, e∈(I.run a ha).edges) ∨
  (∃ i z s, a = pairedAddr D i z ∧ e∈(D.route P i z s).edges) ∨
  ∃ i, a = E.origin i ∧ e∈(E.installed R i).edges



variable {I : Earlier A G} {V : LongRows J A}

variable {a c : CropAddress C} {x : Fin (hostOrder b)} {e : Edge (hostOrder b)}

theorem debitedEdge_absent (h : debitedEdge I P R a e) : e∉(E.after R).edges := by
  intro present
  obtain ⟨m,out⟩ := Hall.mem_without.mp present
  obtain ⟨m',out'⟩ := Hall.mem_without.mp m
  rcases h with ⟨ha,h⟩|⟨_,_,_,_,h⟩|⟨_,_,h⟩
  · exact I.out a ha e h m'
  · exact out' (stem_paid h)
  · exact out (seven_paid h)

end BHPT.PathCase.StageG
