module
public import BHPT.PathChestSlotJoin

@[expose] public section

/-! Exact unweighted guest columns underlying the E word tests.
In particular, a vertex that is an endpoint of a dormant crop
does not count as an endpoint of an E job. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble BHPT.Binary PathEnumeration NativeSplit Engine EFlip RoleFrame Wire

variable {b m t : Nat} {G : Graph (hostOrder b)}
  {Fam : Family m} {B : (i : Fin m) → BarePacking (Fam i)}
  {C : Plans B} {I : Exterior C b} (E : EBook I G t)


theorem job_mem (a : Fin t) (s : Fin m) : a∈jobsAt E s ↔ (E.origin a).1=s := by
  simp [jobsAt]

theorem regroup_jobs (f : Fin t → Rat) :
    ((List.finRange t).map f).sum =
      ((List.finRange m).map fun s => ((jobsAt E s).map f).sum).sum := by
  simp only [jobsAt,sum_filter_as_ite]
  rw [rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have e : ((List.finRange m).filter fun s => (E.origin a).1==s)=[(E.origin a).1] := by
    apply List.perm_singleton.mp
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro x
    simp only [List.mem_filter,List.mem_finRange,true_and,beq_iff_eq,List.mem_singleton]
    exact eq_comm
  rw [←sum_filter_as_ite _ _ (fun _ => f a),e]
  simp [Rat.add_zero]

def anchorGuests (x y : Fin (hostOrder b)) :=
  (List.finRange m).filter fun s => ((jobsAt E s).any fun a => atEnd E a x) && E.free s y

def bothAllowed (e : Edge (hostOrder b)) (s : Fin m) :=
  E.free s e.low && E.free s e.high

def pairGuests (e : Edge (hostOrder b)) :=
  (List.finRange m).filter fun s => bothAllowed E e s && !(jobsAt E s).isEmpty

theorem pair_guests_iff (e : Edge (hostOrder b)) (s : Fin m) :
    s ∈ pairGuests E e ↔ E.free s e.low=true ∧ E.free s e.high=true ∧ jobsAt E s≠[] := by
  simp [pairGuests,bothAllowed,and_assoc]

theorem in_pairs (e : Edge (hostOrder b)) (f : Fin t → Rat) :
    ((List.finRange t).map fun a => if bothAllowed E e (E.origin a).1 then f a else 0).sum =
      ((pairGuests E e).map fun s => ((jobsAt E s).map f).sum).sum := by
  rw [regroup_jobs E,pairGuests,sum_filter_as_ite]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  by_cases empty : jobsAt E s=[]
  · simp [empty]
  cases u : bothAllowed E e s
  · simp only [Bool.false_and,Bool.false_eq_true,ite_false]
    suffices ((jobsAt E s).map fun a => if bothAllowed E e (E.origin a).1 then f a else 0) =
        (jobsAt E s).map fun _ => (0:Rat) by rw [this,rat_sum_const,Rat.mul_zero]
    apply List.map_congr_left
    intro a ha
    simp [(job_mem E a s).mp ha,u]
  · simp only [Bool.true_and,Bool.not_eq_true',List.isEmpty_eq_false_iff.mpr empty,ite_true]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    simp [(job_mem E a s).mp ha,u]

end BHPT.PathCase.StageG
