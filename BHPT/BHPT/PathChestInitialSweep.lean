module
public import BHPT.PathChestOriginalDebits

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

abbrev SweepBill (A : Exterior C b) := Work.Bill (G:=A.residual) (g:=m)


/-- All the statements about the initial sweep use the same list
of selected routes, and a single immutable matching of those routes
to original crop addresses. -/
structure Sweep (A : Exterior C b) where
  W : List (CWork A)
  labels : Binding A W
  bills : List (SweepBill A)
  jobs : (bills.map Work.Bill.job).Perm W
  distinct : (physical (Work.entries bills)).Nodup
  separate : bills.Pairwise Work.Bill.separate
  paid : Work.plannedEdges W ⊆ physical (Work.entries bills)

namespace Sweep
variable (S : Sweep A)

def before := S.W.map S.labels.owner
def edges := physical (Work.entries S.bills)
def remainder := GraphRemainder A.residual S.edges

theorem listed {i : SweepBill A} (h : i∈S.bills) : i.job∈S.W :=
  S.jobs.subset (List.mem_map.mpr ⟨i,h,rfl⟩)

theorem true_charge : S.edges = S.bills.flatMap (fun p => p.walk.edges) := by
  simp [edges,physical,Work.entries,Work.Bill.entry,List.flatMap_map]

theorem ledger : (S.edges ++ S.remainder.edges).Perm A.residual.edges := by
  refine Hall.perm_without A.residual.nodup S.distinct ?_
  intro e he
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact p.route.edge_mem_graph a

theorem cost : S.edges.length = demand S.before := by
  have p := demand_perm (S.jobs.map S.labels.owner)
  refine Eq.trans ?_ p
  rw [S.true_charge,List.length_flatMap]
  unfold demand
  rw [List.map_map,List.map_map]
  apply congrArg List.sum
  exact List.map_congr_left fun i hi => (Run.edges_length i.walk).trans
    (S.labels.length i.job (S.listed hi))

end Sweep

end BHPT.PathCase.StageG
