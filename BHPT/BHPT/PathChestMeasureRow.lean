module
public import BHPT.PathChestMarkedRay

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

theorem scan (f : Trio b → Bool) (e : EdgeRef b) (nd : (D.flatMap refs).Nodup) :
    indicator ((Cue.mk e false f).read D) =
      total D (fun d => indicator (onWire e f d)) := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨_,rest,dis⟩ := List.nodup_append.mp nd
    have sum : total (d::D) (fun a => indicator (onWire e f a)) =
        indicator (onWire e f d) + total D (fun a => indicator (onWire e f a)) :=
      by rw [total,List.map_cons,List.sum_cons];rfl
    rw [sum]
    by_cases r : e ∈ refs d
    · have rem : total D (fun a => indicator (onWire e f a)) = 0 := by
        refine total_zero ?_
        intro a ha
        have absent : e ∉ refs a := fun h => dis e r e (List.mem_flatMap.mpr ⟨a,ha,h⟩) rfl
        simp [onWire,absent,indicator]
      rw [rem,Rat.add_zero]
      simp [Cue.read,r,onWire]
    · have eq : (Cue.mk e false f).read (d::D) = (Cue.mk e false f).read D := by
        simp [Cue.read,r] <;> rfl
      have z : indicator (onWire e f d) = 0 := by simp [onWire,r,indicator]
      rw [eq,z,Rat.zero_add,ih rest]

theorem once (f : Trio b → Bool) (d : Trio b) :
    total (List.finRange b) (fun y => indicator (onWire (c,x,y) f d)) =
      indicator (rootFlag c x f d) := by
  by_cases p : Round.corner d c = x ∧ f d = true
  · have h : (fun y => onWire (c,x,y) f d) = (· == Round.corner d c.next) := by
      funext y
      apply Bool.eq_iff_iff.mpr
      simp [onWire,p.1,p.2,ref_mem,arm] <;> grind
    rw [show total (List.finRange b) (fun y => indicator (onWire (c,x,y) f d)) =
      ((List.finRange b).countP (fun y => onWire (c,x,y) f d):Rat) from sum_events _ _,
      h,←List.count_eq_countP,(List.nodup_finRange _).count_of_mem (by simp)]
    simp [rootFlag,p.1,p.2,indicator]
  · have q : rootFlag c x f d = false := by
      apply Bool.eq_false_iff.mpr
      simpa [rootFlag] using p
    rw [q]
    apply total_zero
    intro y _
    have no : onWire (c,x,y) f d = false := by
      apply Bool.eq_false_iff.mpr
      simp [onWire,ref_mem,arm]
      grind
    rw [no];rfl

theorem known_row (f : Trio b → Bool) (nd : (D.flatMap refs).Nodup) :
    recorded D (row c x f) = (D.countP (rootFlag c x f):Rat) := by
  rw [measured_row]
  have eq := total_eq (S:=List.finRange b) (fun y _ => scan f (c,x,y) nd)
  refine eq.trans ?_
  rw [swap_total (List.finRange b) D
    (fun y d => indicator (onWire (c,x,y) f d))]
  exact (total_eq fun d _ => once f d).trans (sum_events _ _)

theorem exact_row (f : Trio b → Bool) (nd : (bill D).Nodup) :
    recorded D (row c x f) = (D.countP (rootFlag c x f):Rat) :=
  known_row f (nodup_of_key (k:=real) nd)

end BHPT.PathCase.Engine.Measure
