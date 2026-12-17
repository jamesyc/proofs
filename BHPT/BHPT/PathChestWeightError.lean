module
public import BHPT.PathChestOuterCells

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

variable {a l u : Rat} {v : Data b} {IO OI : Sheets b} {U : Pages b} {W : Volume b}

theorem Exposure.outer (e : Exposure v a l) {w : Rat} {r on : Bool}
    (k : AtRate v u l r on w) (h : on) :
    Small 5 (a*(v.p*v.p*mass v.O*w-1)) := by
  have a0 : 0 ≤ a := by have := e.base;grind
  have pq := Rat.mul_pos e.pay e.pay
  have b := multiply e.unit e.unit (Rat.le_of_lt e.pay) (show (0:Rat) ≤ 1 by decide)
  have y := (k.close h).scale a0
  have t := (y.absorb e.fee).scale (Rat.le_of_lt pq)
  have j := t.absorb (show v.p*v.p*1 ≤ 1 by grind only)
  have eq : v.p*v.p*(a*(mass v.O*(w-raw v r))) =
      a*(v.p*v.p*mass v.O*w-1)+a*offset v r := by
    have nt : v.p*v.p*mass v.O*raw v r = 1-offset v r := by
      rw [raw,Rat.mul_comm (_*mass v.O),
        Rat.div_mul_cancel (Rat.ne_of_gt (Rat.mul_pos pq e.op))]
    rw [scale_permute,←Rat.mul_assoc _ (mass v.O),spread_sub,nt]
    grind only
  rw [eq] at j
  have lo := j.lo
  have hi := j.hi
  have ofst := e.off r
  constructor <;> grind only

theorem Exposure.local_cost (e : Exposure v a l) {w : Rat} {r on : Bool}
    (k : AtRate v u l r on w) :
    Small 13 (a*(v.p*v.p*(b:Rat)*w - indicator on)) := by
  by_cases h : on = true
  · have z := e.outer k h
    have hi := z.hi
    have lo := z.lo
    have u := e.base
    have up : v.p*v.p*mass v.O*w ≤ 2 := by
      apply Rat.le_of_mul_le_mul_left _ (show 0 < a by grind only)
      grind only
    have add := rt e.part (Rat.mul_nonneg
      (Rat.le_of_lt (Rat.mul_pos e.pay e.pay)) k.nonneg)
    have q := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ a by grind only)
      (mass0 v.I)) (Rat.mul_nonneg (Rat.le_of_lt (Rat.mul_pos e.pay e.pay)) k.nonneg)
    rw [←e.all,show indicator on = 1 by simp [indicator,h]]
    constructor <;> grind only
  · rw [k.absent h,show indicator on = 0 by simp [indicator,h]]
    simp only [Rat.mul_zero,sub_nil]
    exact Small.zero (by decide)


end BHPT.PathCase.Engine.Measure
