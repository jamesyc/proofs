module
public import BHPT.PathChestCentres

@[expose] public section

/-! Deterministic incidence estimates for the initial weights on
the support that is actually present. A two-word envelope suffices. -/
namespace BHPT.PathCase.Engine.Vacancy
open Linear

variable {b : Nat} {v : Data b} {M X : List (Fin b)} {u d k : Rat}

theorem raw_OO (v : Data b) (c : Role) (x y : Fin b) :
    fibreOO v.I v.O (baseIn v) (baseOut v) c x y =
    total v.O (sheet v.E (raw v false) c x y) +
    total v.I (sheet v.E (raw v true) c x y) := by
  unfold fibreOO baseIn baseOut
  have e : spin (sheet v.E (raw v false) .x) c x y = sheet v.E (raw v false) c x y := by
    funext z;exact sheet_spin _ _ _ _ _ _
  rw [e]
  apply congrArg (_+·)
  apply total_eq
  intro z _
  rw [←sheet_turn _ _ c.prev z x y,c.prev_next]

theorem raw_IO (v : Data b) (c : Role) (z x : Fin b) :
    fibreIO v.O (baseIn v) c z x = total v.O (sheet v.E (raw v true) c z x) := rfl

theorem raw_OI (v : Data b) (c : Role) (z y : Fin b) :
    fibreOI v.O (baseIn v) c z y = total v.O (sheet v.E (raw v true) c.prev y z) := by
  unfold fibreOI baseIn
  apply total_eq
  intro x _
  rw [←sheet_turn _ _ c.prev y z x,c.prev_next]

theorem side_on {E : ArcStock b} {c : Role} {x y : Fin b}
    (on : contact E c c.next x y = true) : sideValue E c x y = 1 := by
  simp [sideValue,on,Coins.indicator]

theorem side_off {E : ArcStock b} {c : Role} {x y : Fin b}
    (off : contact E c c.next x y ≠ true) : sideValue E c x y = 0 := by
  simp [sideValue,off,Coins.indicator]

theorem sheet_empty {E : ArcStock b} {c : Role} {x y : Fin b}
    (off : contact E c c.next x y ≠ true) (X : List (Fin b)) (r : Rat) :
    total X (sheet E r c x y) = 0 := total_zero (fun z _ => sheet_zero off _ z)

namespace Rates
variable (p : Rates v k) (q : Adequate v M u d)
include p q

theorem initial {x y : Fin b} (hx : x ∈ M) (hy : y ∈ M) {c : Role}
    (on : contact v.E c c.next x y = true)
    (density : Regular v.E M X v.p d) (few : mass X ≤ mass v.O) (s : Bool) :
    Small (d*k) (total X (sheet v.E (raw v s) c x y) - v.p*v.p*mass X*raw v s) := by
  rw [sheet_sum on]
  have z := third_accuracy q.legal density hx hy on
  have z0 := Rat.le_of_lt (p.raw_pos q s)
  have a := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right few z0) (p.centre q s).2
  have h := (z.weigh z0 Rat.le_refl).absorb
    (Rat.le_trans (show d*mass X*raw v s ≤ d*(mass X*raw v s) by rw [Rat.mul_assoc];exact Rat.le_refl)
      (Rat.mul_le_mul_of_nonneg_left a q.budget))
  rw [spread_sub'] at h;exact h

theorem first {x y : Fin b} (hx : x ∈ M) (hy : y ∈ M) {c : Role}
    (on : contact v.E c c.next x y = true) :
    Small (d*k) (total v.O (sheet v.E (raw v true) c x y) - (1-v.ρ)) := by
  have h := p.initial q hx hy on q.degreeO Rat.le_refl true
  rw [p.exact_cross q] at h;exact h

theorem centre_error {x y : Fin b} (hx : x ∈ v.O) (hy : y ∈ v.O) (c : Role)
    (on : contact v.E c c.next x y = true) :
    Small (2*(d*k)) (sideValue v.E c x y - fibreOO v.I v.O (baseIn v) (baseOut v) c x y) := by
  have w := p.initial q (q.o hx) (q.o hy) on q.degreeO Rat.le_refl false
  have a := p.initial q (q.o hx) (q.o hy) on q.degreeI q.half true
  have eq := p.exact_outer q
  rw [side_on on,raw_OO]
  have hi := w.hi;have lo := w.lo;have l := a.lo;have h := a.hi
  constructor <;> grind

end Rates
end BHPT.PathCase.Engine.Vacancy
