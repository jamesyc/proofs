module
public import BHPT.PathChestSweepTransfer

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

open CPrecharge

namespace Sweep
variable (S : Sweep A)


/-- Exact inventory split, before any edge of D, E or F is chosen. -/
def distributed (D : DBook A L G j q) {P : PaidOrdinaryAtoms D.roster.templates}
    (E : EBook A (D.afterGraph P) t) (V : LongRows J A) :=
  (S.before ++ nextJobs D E V).Perm (realAddresses C)

theorem edition (names : S.distributed D E V) (r : CropAddress C) :
    (∃ i∈S.W,S.labels.owner i=r) ∨ (∃ i z, r=pairedAddr D i z) ∨
      (∃ i,r=E.origin i) ∨ ∃ i,r=V.addr i := by
  have p := names.symm.subset (real_mem r)
  rcases List.mem_append.mp p with h|h
  · exact .inl (List.mem_map.mp h)
  right
  unfold nextJobs at h
  rcases List.mem_append.mp h with e|e
  · rcases List.mem_append.mp e with w|w
    · obtain ⟨⟨a,i⟩,_,rfl⟩ := List.mem_map.mp w
      exact .inl ⟨a,i,rfl⟩
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp w
      exact .inr (.inl ⟨i,rfl⟩)
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact .inr (.inr ⟨i,rfl⟩)

theorem stock (names : S.distributed D E V) (start : BudgetB A) :
    S.remainder.edges.length = 11*(j*q) + 7*t + 11*n := by
  have w := S.ledger.length_eq
  rw [List.length_append,S.cost,start.cost,← demand_perm names] at w
  have z : demand (S.before ++ nextJobs D E V) =
      demand S.before + demand (nextJobs D E V) := by
    rw [demand,List.map_append,List.sum_append];rfl
  rw [z,next_cost] at w
  exact Nat.add_left_cancel w

theorem parity (names : S.distributed D E V) (start : BudgetB A)
    (x : Fin (hostOrder b)) :
    edgeIncidence x S.remainder.edges%2 = endIncidence x (beforePairs D E J)%2 := by
  have z := edgeIncidence_perm x S.ledger
  rw [edgeIncidence_append] at z
  have w := start.parity x
  have a := ends_permute x (List.Perm.map (endsAt A) names)
  rw [List.map_append,ends_concat] at a
  have q := next_points (D:=D) (E:=E) V x
  have p := S.debit x
  unfold endpointsOf at q p w
  omega

end Sweep

end BHPT.PathCase.StageG
