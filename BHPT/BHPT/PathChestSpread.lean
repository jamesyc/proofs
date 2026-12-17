module
public import BHPT.PathChestErrors

@[expose] public section

/-! Per-triangle magnitudes. The base rate dominates each signed
correction, and no nontriangle ever receives positive weight. -/
namespace BHPT.PathCase.Engine.Vacancy
open Linear
variable {b : Nat} {v : Data b} {M : List (Fin b)} {u d k e : Rat}

/-- This definition is pointwise; in particular it applies
after arbitrary restrictions to tests involving guest masks. -/
structure AtRate (v : Data b) (k e : Rat) (s : Bool) (on : Bool) (w : Rat) : Prop where
  absent : on ≠ true → w = 0
  close : on → Small e (mass v.O*(w-raw v s))
  inside : on → 0 < w ∧ mass v.O*w ≤ k+e

theorem AtRate.nonneg {s on : Bool} {w : Rat} (a : AtRate v k e s on w) :
    0 ≤ w := by
  by_cases h : on
  · exact Rat.le_of_lt (a.inside h).1
  · rw [a.absent h];exact Rat.le_refl

theorem AtRate.bound {s on : Bool} {w : Rat} (a : AtRate v k e s on w)
    (z : 0 ≤ k+e) : mass v.O*w ≤ k+e := by
  by_cases h : on
  · exact (a.inside h).2
  · rw [a.absent h,Rat.mul_zero];exact z

theorem within (p : Rates v k) (q : Adequate v M u d) (low : 2*e < 1)
    {c : Role} {x y z : Fin b} {h : Rat}
    (off : boundary v.E c x y z ≠ true → h = 0)
    (small : Small e (mass v.O*h)) (s : Bool) :
    AtRate v k e s (boundary v.E c x y z) (sheet v.E (raw v s) c x y z+h) := by
  constructor
  · intro no;rw [sheet,ite_eq_right no,off no,Rat.add_zero]
  · intro on
    rw [sheet,ite_eq_left on,show raw v s + h - raw v s = h by grind]
    exact small
  · intro on
    have hl := (p.centre q s).1
    have hu := (p.centre q s).2
    have ho := small.lo;have hi := small.hi
    rw [sheet,ite_eq_left on]
    constructor
    · apply Rat.lt_of_mul_lt_mul_left _ (mass0 v.O)
      rw [Rat.mul_zero,Rat.mul_add];grind
    · rw [Rat.mul_add];grind

theorem star_nonneg {x u : Rat} (a : 0 ≤ x) (m : 0 ≤ u) :
    0 ≤ starRate x u := Rat.mul_nonneg
      (Rat.mul_nonneg (by decide) (Rat.mul_nonneg m a)) (Rat.mul_nonneg m m)

theorem cone_nonneg {x u : Rat} (a : 0 ≤ x) (m : 0 ≤ u) :
    0 ≤ coneRate x u := by
  have b := Rat.mul_nonneg (Rat.mul_nonneg a m) m
  have c := Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0:Rat) ≤ 2) b) m
  exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.add_nonneg b c)) m

theorem last_nonneg {x u : Rat} (a : 0 ≤ x) (m : 0 ≤ u) :
    0 ≤ lastRate x u := by
  have b := Rat.add_nonneg a (star_nonneg a m)
  have c := star_nonneg b m
  exact Rat.add_nonneg c (cone_nonneg (Rat.add_nonneg b c) m)

def finalRate (e u : Rat) := starRate e u + lastRate e u

theorem final_nonneg (a : 0 ≤ e) (m : 0 ≤ u) : 0 ≤ finalRate e u :=
  Rat.add_nonneg (star_nonneg a m) (last_nonneg a m)

theorem present_iff (E : ArcStock b) (x y z : Fin b) :
    boundary E .x x y z ↔ present E x y z := by
  rw [boundary_eq,show Role.x.next = Role.y from rfl,
    show Role.x.prev = Role.z from rfl,across E .z .x]
  simp [present,and_comm]

end BHPT.PathCase.Engine.Vacancy
