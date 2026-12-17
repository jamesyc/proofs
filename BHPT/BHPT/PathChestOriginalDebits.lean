module
public import BHPT.PathChestOriginalRequests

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


theorem next_cost (V : LongRows J A) :
    demand (nextJobs D E V)=11*(j*q)+7*t+11*n := by
  have p : ((DPair.addresses j q).map
      fun z => lengthAt (pairedAddr D z.1 z.2)) =
      (DPair.addresses j q).map (fun _ => 11) :=
    List.map_congr_left fun z _ => D.eleven z.1 z.2
  have r : ((List.finRange t).map (lengthAt ∘ E.origin)) =
      (List.finRange t).map (fun _ => 7) :=
    List.map_congr_left fun a _ => E.seven a
  have s : ((List.finRange n).map (lengthAt ∘ V.addr)) =
      (List.finRange n).map (fun _ => 11) :=
    List.map_congr_left fun a _ => V.eleven a
  have z : (DPair.addresses j q).length=j*q := by
    simp [DPair.addresses,List.length_flatMap,DegreeLedger.sum_map_const,Nat.mul_comm]
  unfold demand nextJobs
  simp only [List.map_append,List.sum_append,List.map_map]
  rw [show (lengthAt ∘ (fun z : Fin j × Fin q => pairedAddr D z.1 z.2)) =
      (fun z => lengthAt (pairedAddr D z.1 z.2)) from rfl,p,r,s,
    DegreeLedger.sum_map_const,DegreeLedger.sum_map_const,DegreeLedger.sum_map_const,
    z,List.length_finRange,List.length_finRange]

theorem long_points (V : LongRows J A) (x : Fin (hostOrder b)) :
    endIncidence x (endpointsOf A ((List.finRange n).map V.addr)) =
    endIncidence x (requestsOf J) := by
  simp only [endpointsOf,requestsOf,endIncidence,List.map_map]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro i _
  change point x (startAt A (V.addr i)) + point x (stopAt A (V.addr i)) =
    point x (J.ends i).1 + point x (J.ends i).2
  rcases V.ends i with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,Nat.add_comm]

theorem next_points (V : LongRows J A) (x : Fin (hostOrder b)) :
    endIncidence x (endpointsOf A (nextJobs D E V)) =
      endIncidence x (beforePairs D E J) := by
  unfold nextJobs beforePairs endpointsOf
  simp only [List.map_append,ends_concat]
  have h := long_points V x
  unfold endpointsOf at h
  rw [h]
  simp only [rosterPairs,outerPairs,List.map_map]
  rfl

end BHPT.PathCase.StageG
