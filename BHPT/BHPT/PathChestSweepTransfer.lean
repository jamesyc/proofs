module
public import BHPT.PathChestInitialSweep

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


theorem debit (x : Fin (hostOrder b)) :
    edgeIncidence x S.edges%2 = endIncidence x (endpointsOf A S.before)%2 := by
  have p := ends_permute x ((S.jobs.map S.labels.owner).map (endsAt A))
  rw [List.map_map,List.map_map] at p
  rw [S.true_charge]
  refine Eq.trans ?_ (congrArg (· % 2) p)
  apply flat_debit
  intro i hi
  have m := S.listed hi
  have z := run_parity i.walk x
  rw [i.fixed _ (S.labels.left _ m).1,(S.labels.left _ m).2,
      i.fixed _ (S.labels.right _ m).1,(S.labels.right _ m).2] at z
  exact z

def exclusive (L : SideLayout b) (A : Exterior C b) (W : List (CWork A)) : Prop :=
  ∀ e∈A.residual.edges,
    e.low=L.special ∨ e.high=L.special ∨ (∃ i,e=L.arc (i,i)) →
      e∈Work.plannedEdges W

theorem clean (paid : exclusive L A S.W) : Live L S.remainder := by
  have p := Work.residual_edges S.bills S.paid
    (fun e => e.low=L.special ∨ e.high=L.special ∨ (∃ i,e=L.arc (i,i))) paid
  refine ⟨fun e he => ⟨fun q => p e he (.inl q),fun q => p e he (.inr (.inl q))⟩,
    fun a h => p _ h (.inr (.inr ⟨a,rfl⟩))⟩

end Sweep

end BHPT.PathCase.StageG
