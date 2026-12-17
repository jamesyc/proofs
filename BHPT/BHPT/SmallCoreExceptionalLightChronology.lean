module
public import BHPT.SmallCoreExceptionalSelectedFinish
public import BHPT.SmallCoreWeightedTiny

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSelected.Light
open Assisted

abbrev Book (w : Nat) := List (Fin w × Nat)

/-- Auxiliary names enter the same row before selected names, with
zero selected weight. They still participate in the occupancy test. -/
def planted (A : Book w) (x : Fin w) : Prop := x∈A.map Prod.fst

instance (A : Book w) (x : Fin w) : Decidable (planted A x) :=
  inferInstanceAs (Decidable (x∈A.map Prod.fst))

def load (A : Book w) (x : Fin w) : Nat :=
  mass A (fun row => if row.1=x then row.2 else 0)

def overlap (A : Book w) (x y : Fin w) : Nat :=
  if planted A y then load A x else 0

/-- The directional score adds the weight at `x` when the second
endpoint arrives. It is not the weight of the last inserted site if
that site is the head `y`. -/
def increment (A : Book w) (x y z : Fin w) (u : Nat) : Nat :=
  if z=x then (if planted A y then u else 0)
  else if z=y ∧ ¬planted A y then load A x else 0

@[simp] theorem planted_cons (A : Book w) (z x : Fin w) (u : Nat) :
    planted ((z,u)::A) x ↔ z=x ∨ planted A x := by
  simp [planted,eq_comm]

@[simp] theorem load_cons (A : Book w) (x z : Fin w) (u : Nat) :
    load ((z,u)::A) x = (if z=x then u else 0)+load A x := by
  simp [load,mass]

/-- Exact increment identity on every actual lower-level branch
and for either direction of every pair of distinct host labels. -/
theorem overlap_cons (A : Book w) (x y z : Fin w) (u : Nat) (apart : x≠y) :
    overlap ((z,u)::A) x y=increment A x y z u+overlap A x y := by
  by_cases a : z=x <;> by_cases b : z=y <;> by_cases h : planted A y
  all_goals try simp [overlap,increment,a,b,h,apart,Ne.symm apart]
  all_goals try exact (apart (a.symm.trans b)).elim

theorem increment_cap (A : Book w) (x y z : Fin w) (u B : Nat)
    (upper : u≤B) (prior : load A x≤B) : increment A x y z u≤B := by
  unfold increment
  split <;> split <;> omega

/-- The already placed genuine auxiliary names provide occupancy,
but no initial selected load or overlap. -/
theorem auxiliary_zero (L : List (Fin w)) (x y : Fin w) :
    overlap (L.map (fun z=>(z,0))) x y=0 := by
  have h : load (L.map (fun z=>(z,0))) x=0 := by
    induction L with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.map_cons,load_cons,ih]
      split <;> rfl
  simp [overlap,h]

/-- Weighted selected supports have one image per guest. Hence a
previously observed load at x is at most a single original jump. -/
theorem load_single (A : Book w) (x : Fin w) (B : Nat) (nd : (A.map Prod.fst).Nodup)
    (bound : ∀ row∈A,row.2≤B) : load A x≤B := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons row A ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases row with ⟨label,weight⟩
    rw [load_cons]
    split
    next eq =>
      have away (r : Fin w×Nat) (hr : r∈A) : r.1≠x := by
        intro hx
        exact nd.1 (List.mem_map.mpr ⟨r,hr,hx.trans eq.symm⟩)
      have j : load A x=0 := by
        unfold load
        rw [show mass A (fun r => if r.1=x then r.2 else 0)=mass A (fun _ => 0) from by
          unfold mass
          congr 1
          exact List.map_congr_left (fun r hr => by simp [away r hr])]
        simp [mass_const]
      rw [j,Nat.add_zero]
      exact bound (label,weight) List.mem_cons_self
    next _ =>
      simpa only [Nat.zero_add] using ih nd.2 (fun r h=>bound r (List.mem_cons_of_mem _ h))

end BHPT.SmallCore.ExceptionalSelected.Light
