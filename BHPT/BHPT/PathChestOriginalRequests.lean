module
public import BHPT.PathChestPaidJobs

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


def realAddresses (C : Plans B) : List (CropAddress C) :=
  (List.finRange m).flatMap fun i => (List.finRange (C i).count).map (Sigma.mk i)

theorem real_mem (a : CropAddress C) : a∈realAddresses C := by
  obtain ⟨i,x⟩ := a
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,
    List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩⟩

def endsAt (A : Exterior C b) (a : CropAddress C) := (startAt A a,stopAt A a)

def demand (Y : List (CropAddress C)) := (Y.map lengthAt).sum
def endpointsOf (A : Exterior C b) (Y : List (CropAddress C)) := Y.map (endsAt A)

structure BudgetB (A : Exterior C b) : Prop where
  cost : A.residual.edges.length = demand (realAddresses C)
  parity : ∀ x,edgeIncidence x A.residual.edges % 2 =
    endIncidence x (endpointsOf A (realAddresses C))%2

theorem demand_perm {Y Z : List (CropAddress C)} (p : Y.Perm Z) : demand Y=demand Z := by
  unfold demand
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b L => simp [Nat.add_left_comm]
  | trans _ _ ih kh => exact ih.trans kh

def nextJobs (D : DBook A L G j q) {P : PaidOrdinaryAtoms D.roster.templates}
    (E : EBook A (D.afterGraph P) t) (V : LongRows J A) :=
  ((DPair.addresses j q).map fun z => pairedAddr D z.1 z.2) ++
    (List.finRange t).map E.origin ++ (List.finRange n).map V.addr

end BHPT.PathCase.StageG
