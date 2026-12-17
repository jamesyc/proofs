module
public import BHPT.PathChestRents

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Vacancy Round Linear
variable {b k n u a : Nat} {ε g d : Rat} {L K : List (Fin b)} {M : Fin b → Fin b → Bool}
  {v : Data b} {Y R : ArcStock b} {D : List (Trio b)} {Z : List (Fin b)} {x y : Site b} 

def protectedCut (Z : List (Fin b)) (x y : Fin b) := decide (x ∈ Z ∧ y ∈ Z)

/-- Every earlier payment is visible when deciding the next step.
No future row is used to define an admissible edge. -/
def legal (Z : List (Fin b)) (R : ArcStock b) (u : Site b) (a b' : Fin b) :=
  !protectedCut Z a b' && decide (middle u (a,b') ∉ R)

def offer (v : Data b) (Z : List (Fin b)) (R : ArcStock b) (x : Site b) :=
  survives (across v.E x) (legal Z R x)

def question (r : Bool) (x y : Fin b) := if r then (x,y) else (y,x)

theorem question_axis (r : Bool) (x y : Fin b) :
    axis r (question r x y) = x ∧ axis (!r) (question r x y) = y := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem hidden {r : Bool} {z w : Fin b} {I : List (Fin b)}
    (vis : w ∈ wing Y I x (!r)) (used : middle x (question r z w) ∈ R) :
    middle x (question r z w) ∈ R.filter (watch Y I (x,r,z)) := by
  apply List.mem_filter.mpr
  refine ⟨used,?_⟩
  have a := question_axis r z w
  exact decide_eq_true ⟨rfl,a.1,a.2.symm ▸ vis⟩

theorem price_used {r : Bool} {z : Fin b} (n : L.Nodup) :
    (wing Y L x (!r)).countP (fun w => decide (middle x (question r z w) ∈ R)) ≤
      R.countP (watch Y L (x,r,z)) := by
  let T := (wing Y L x (!r)).filter (fun w => decide (middle x (question r z w) ∈ R))
  let f := fun w => middle x (question r z w)
  have nd : (T.map f).Nodup := by
    apply nodup_key ((n.filter _).filter _)
    intro w _ e _ h
    have e' : question r z w = question r z e := congrArg label h
    exact (question_axis r z w).2.symm.trans
      ((congrArg (axis (!r)) e').trans (question_axis r z e).2)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,←List.length_map (f:=f)]
  apply nd.length_le_of_subset
  intro k hk
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
  exact hidden (List.mem_filter.mp hw).1 (of_decide_eq_true (List.mem_filter.mp hw).2)

def bank (v : Data b) (Z : List (Fin b)) (ε g : Rat) :=
  whole (v.ρ*mass Z+(ε+mass Z*g))

theorem cut_price (p : Cleared v D ε Y) (a : Sweep v Z ε g D)
    (rate : 0 ≤ v.ρ) (hx : x ∈ sites v.O) (s : Split v) (sub : Z ⊆ v.I) (r : Bool) :
    (wing Y v.I x r).countP (fun z => decide (z ∈ Z)) ≤ bank v Z ε g := by
  have n := (List.nodup_append.mp s.simple).1
  have core : x ∈ sites (domain v) := at_site.mpr (List.mem_append_right _ (at_site.mp hx))
  have hi := a.lone rate (opposite_side r x) core (next_sample v Z)
    (fun _ h => .inl ⟨sub h,at_site.mp hx⟩)
  have m := Rat.le_trans (neighbours_mono p.sub _ _ _) hi
  have l := Rat.le_trans m (ceil_above _)
  apply Nat.le_trans _ (Rat.natCast_le_natCast.mp l)
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset ((n.filter _).filter _)
  intro z hz
  exact List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp hz).2,
    (List.mem_filter.mp (List.mem_filter.mp hz).1).2⟩

end BHPT.PathCase.Engine.Clear
