module
public import BHPT.PathCaseMultiplicityOrdinaryDates
public import BHPT.PathCaseMultiplicityBackupPlan
public import BHPT.PathCaseMultiplicityChoose

@[expose] public section

/-! Chronological splice of the live ordinary draw and its actual
reserve completion. The reserve row is allowed to depend on the full
ordinary outcome. Rejected histories get weight zero, not a separate
resampling or a change to the law. -/
namespace BHPT.PathCase
open Coins Nibble AtomPrep
variable {S Q : Type} {R : S→Type}

def weightedEvent (A : List (S×Rat)) (ok : S→Bool) : Rat :=
  (A.map fun z=>z.2*indicator (ok z.1)).sum

def bindOutcomes (A : List (S×Rat)) (B : ∀ z : S,List (R z×Rat)) : List ((Σ z,R z)×Rat) :=
  A.flatMap (fun a=>(B a.1).map fun b=>(⟨a.1,b.1⟩,a.2*b.2))

theorem bind_event (A : List (S×Rat)) (B : ∀ z : S,List (R z×Rat)) (ok : S→Bool) (hit : ∀ z,R z→Bool) :
    weightedEvent (bindOutcomes A B) (fun z=>ok z.1 && hit z.1 z.2)=
      (A.map fun a=>a.2*(if ok a.1 then weightedEvent (B a.1) (hit a.1) else 0)).sum := by
  unfold weightedEvent bindOutcomes
  rw [bulk_sum_flat]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a aa
  rw [List.map_map]
  cases e : ok a.1
  · simp [Function.comp_def,e,indicator,Rat.mul_zero,rat_sum_const]
  · simp only [Function.comp_def,e,Bool.true_and,ite_true,Rat.mul_assoc,rat_sum_map_scale]

theorem bind_event_capped (A : List (S×Rat)) (B : ∀ z : S,List (R z×Rat))
    (nonnegative : ∀ a∈A,0≤a.2) (ok : S→Bool) (hit : ∀ z,R z→Bool)
    (b : Rat) (cap : ∀ a∈A,ok a.1=true→weightedEvent (B a.1) (hit a.1)≤b) :
    weightedEvent (bindOutcomes A B) (fun z=>ok z.1&&hit z.1 z.2)≤b*weightedEvent A ok := by
  rw [bind_event,weightedEvent,←rat_sum_map_scale]
  apply rat_sum_map_le
  intro a ha
  rw [←Rat.mul_assoc,Rat.mul_comm b a.2,Rat.mul_assoc]
  apply Rat.mul_le_mul_of_nonneg_left _ (nonnegative a ha)
  cases e : ok a.1
  · simp [indicator,Rat.mul_zero]
  · simpa only [e,ite_true,indicator,Rat.mul_one] using cap a ha e

theorem bind_event_good (A : List (S×Rat)) (B : ∀ z : S,List (R z×Rat))
    (ok : S→Bool) (hit : ∀ z,R z→Bool)
    (full : ∀ a∈A,ok a.1=true→weightedEvent (B a.1) (hit a.1)=1) :
    weightedEvent (bindOutcomes A B) (fun z=>ok z.1&&hit z.1 z.2)=weightedEvent A ok := by
  rw [bind_event,weightedEvent]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  cases e : ok a.1
  · simp [indicator]
  · simp [indicator,full a ha e]

theorem bind_nonnegative (A : List (S×Rat)) (B : ∀ z : S,List (R z×Rat))
    (a0 : ∀ a∈A,0≤a.2) (b0 : ∀ a∈A,∀ b∈B a.1,0≤b.2) :
    ∀ a∈bindOutcomes A B,0≤a.2 := by
  intro a ha
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact Rat.mul_nonneg (a0 i hi) (b0 i hi j hj)

theorem weighted_event_mono (A : List (S×Rat)) (a0 : ∀ a∈A,0≤a.2)
    (ok k : S→Bool) (sub : ∀ a∈A,ok a.1=true→k a.1=true) :
    weightedEvent A ok≤weightedEvent A k := by
  unfold weightedEvent
  apply rat_sum_map_le
  intro a ha
  apply Rat.mul_le_mul_of_nonneg_left _ (a0 a ha)
  cases h : ok a.1
  · cases k a.1 <;> decide
  · rw [sub a ha h]
    exact Rat.le_refl

theorem weighted_event_union (A : List (S×Rat)) (a0 : ∀ a∈A,0≤a.2)
    (L : List Q) (hit : Q→S→Bool) :
    weightedEvent A (fun a=>L.any (fun q=>hit q a))≤
      (L.map fun q=>weightedEvent A (hit q)).sum := by
  unfold weightedEvent
  rw [rat_sum_map_swap]
  apply rat_sum_map_le
  intro a ha
  rw [rat_sum_map_scale]
  apply Rat.mul_le_mul_of_nonneg_left _ (a0 a ha)
  induction L with
  | nil => exact Rat.le_refl
  | cons q L ih =>
    cases h : hit q a.1
    · simp only [List.any_cons,h,Bool.false_or,List.map_cons,List.sum_cons,indicator,
        Bool.false_eq_true,ite_false,Rat.zero_add]
      exact ih
    · have pos := sum_nonneg L (fun q=>indicator (hit q a.1)) (fun q _=>by cases hit q a.1 <;> decide)
      simp only [List.any_cons,h,Bool.true_or,List.map_cons,List.sum_cons]
      change 1≤1+(L.map (fun q=>indicator (hit q a.1))).sum
      have e : (1:Rat)+0≤1+(L.map (fun q=>indicator (hit q a.1))).sum :=
        Rat.add_le_add_left.mpr pos
      rwa [Rat.add_zero] at e

variable {U : List S→Type}

def jointOutcomes (O : List (S→List (S×Rat))) (s : S)
    (B : ∀ z : List S,List (U z→List (U z×Rat))) (u : ∀ z,U z) : List ((Σ z : List S,List (U z))×Rat) :=
  bindOutcomes (histories O s) (fun z=>histories (B z) (u z))

set_option maxHeartbeats 1000000 in
theorem actual_joint_completion_mass
    (ord : List (BoundedStep S)) (s : S)
    (reserve : ∀ z : List S,List (BoundedStep (U z))) (u : ∀ z,U z)
    (full : ∀ z∈histories (ord.map BoundedStep.trial) s,
      passes (ord.map BoundedStep.guard) z.1=true→survivingMass (reserve z.1) (u z.1)=1) :
    weightedEvent (jointOutcomes (ord.map BoundedStep.trial) s
      (fun z=>(reserve z).map BoundedStep.trial) u)
      (fun z=>passes (ord.map BoundedStep.guard) z.1 &&
        passes ((reserve z.1).map BoundedStep.guard) z.2)=survivingMass ord s := by
  unfold jointOutcomes
  have e := bind_event_good
    (histories (ord.map BoundedStep.trial) s)
    (fun z=>histories ((reserve z).map BoundedStep.trial) (u z))
    (passes (ord.map BoundedStep.guard))
    (fun z=>passes ((reserve z).map BoundedStep.guard))
    (fun z hz ok=>by
      unfold weightedEvent
      rw [charge_history]
      exact full z hz ok)
  unfold weightedEvent at e
  rwa [charge_history] at e

end BHPT.PathCase
