module
public import BHPT.PathChestRimFans

@[expose] public section

namespace BHPT.PathCase.Engine.Clear
open Linear Vacancy Round
variable {b : Nat} {I O Z L : List (Fin b)} {E X Y : ArcStock b} {v : Data b}
  {A : ArcStock b} {u : Site b} {D : List (Trio b)} {ε g d : Rat} 

def exposed (v : Data b) (Y : ArcStock b) (u : Site b) (r : Bool) (F : List (Site b)) :=
  ((wing Y v.I u r).countP (canSee v.E (sector r u) F) : Rat)

theorem exposed_eq (v : Data b) (Y : ArcStock b) (u : Site b) (r : Bool)
    (F : List (Site b)) :
    exposed v Y u r F = Round.neighbours Y (sector r u) (focus v (sector r u) F) [u] := by
  unfold exposed Round.neighbours wing focus
  rw [List.countP_filter,List.countP_filter]
  exact congrArg (fun p => (List.countP p v.I : Rat)) (funext fun _ => Bool.and_comm ..)

def debitSize (v : Data b) (ε g d : Rat) := ε+ε+(ε+mass v.I*g+v.ρ*(d*mass v.I))

def regularSlice (v : Data b) (Y : ArcStock b) (u : Site b) (r : Bool) (δ : Rat) :=
  ∀ F : List (Site b), F.length ≤ 2 → Admissible (sector r u) (u::F) →
    F ⊆ sites (domain v) →
    Near (exposed v Y u r F) (v.ρ*(v.p^(F.length+1)*mass v.I)) δ

theorem Cleared.slice (q : Cleared v D ε Y) (s : Split v) (a : Sweep v Z ε g D)
    (reg : Regular v.E (domain v) v.I v.p d)
    (rate : 0 ≤ v.ρ) (g0 : 0 ≤ g) (hu : u ∈ sites v.O) (r) :
    regularSlice v Y u r (debitSize v ε g d) := by
  intro F sm al sub
  rw [exposed_eq]
  exact q.inherited s a reg rate g0 hu sm al sub

/-- For a given outer vertex the entries in a matching run from
its next class to its predecessor class. Only the intact graph
on inner sites is probed here. -/
def across (E : ArcStock b) (u : Site b) (x y : Fin b) :=
  linked E (u.1.next,x) (u.1.prev,y)

theorem across_arc {x y : Fin b} (ok : Valid E) :
    across E u x y ↔ ((u.1.next,x),(u.1.prev,y)) ∈ E :=
  directed_link ok rfl

theorem slot_raw (v : Data b) (Y : ArcStock b) (u : Site b) (r : Bool) :
    mass (wing Y v.I u r) = exposed v Y u r [] := by
  change mass (wing Y v.I u r) = ((wing Y v.I u r).countP (fun _ => true) : Rat)
  simp [mass]

theorem across_raw (v : Data b) (Y : ArcStock b) (u : Site b) (x : Fin b) :
    ((wing Y v.I u false).countP (across v.E u x) : Rat) =
    exposed v Y u false [(u.1.next,x)] := by
  have e : canSee v.E (sector false u) [(u.1.next,x)] = across v.E u x := by
    funext y
    simp only [canSee,List.all_cons,List.all_nil,Bool.and_true]
    exact symm_link .. 
  rw [exposed,e]

theorem across_raw' (v : Data b) (Y : ArcStock b) (u : Site b) (y : Fin b) :
    ((wing Y v.I u true).countP (fun x => across v.E u x y) : Rat) =
    exposed v Y u true [(u.1.prev,y)] := by
  have e : canSee v.E (sector true u) [(u.1.prev,y)] = (fun x => across v.E u x y) := by
    funext x
    simp only [canSee,List.all_cons,List.all_nil,Bool.and_true]
    rfl
  rw [exposed,e]

theorem across_join (v : Data b) (Y : ArcStock b) (u : Site b) (x z : Fin b) :
    (Rect.overlap (across v.E u) (wing Y v.I u false) x z : Rat) =
    exposed v Y u false [(u.1.next,x),(u.1.next,z)] := by
  have e : canSee v.E (sector false u) [(u.1.next,x),(u.1.next,z)] =
      (fun y => across v.E u x y && across v.E u z y) := by
    funext y
    simp only [canSee,List.all_cons,List.all_nil,Bool.and_true,across]
    rw [symm_link v.E _ (u.1.next,x), symm_link v.E _ (u.1.next,z)]
    rfl
  rw [exposed,e]
  rfl

end BHPT.PathCase.Engine.Clear
