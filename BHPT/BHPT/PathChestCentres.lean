module
public import BHPT.PathChestTrianglesAt

@[expose] public section

/-! Two constants for the initial triangle densities, one for
triples in the outer layer and one for triples with an inner role.
A scalar identity cancels the entire leading outer bias, rather
than treating the crossing load as a perturbation. -/

namespace BHPT.PathCase.Engine.Vacancy
open Linear
variable {b : Nat} {v : Data b} {M : List (Fin b)} {u d k : Rat}

def share (v : Data b) := mass v.I / mass v.O

def offset (v : Data b) : Bool → Rat
  | true => v.ρ
  | false => (1-v.ρ)*share v

def raw (v : Data b) (s : Bool) :=
  (1-offset v s) / (v.p*v.p*mass v.O)

def baseIn (v : Data b) := sheet v.E (raw v true)
def baseOut (v : Data b) := sheet v.E (raw v false) .x

structure Rates (v : Data b) (k : Rat) : Prop where
  pay : 0 < v.p
  unit : v.p ≤ 1
  reciprocal : 1 ≤ k*(v.p*v.p)
  small : 2*mass v.I ≤ mass v.O
  reserve : 2*v.ρ ≤ 1

namespace Rates
variable (p : Rates v k) (q : Adequate v M u d)
include p
theorem pos : 0 < k := by
  have a := p.reciprocal
  have z := Rat.mul_pos p.pay p.pay
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt z)
  rw [Rat.mul_zero,Rat.mul_comm]
  grind

include q

theorem product : 0 < v.p*v.p*mass v.O :=
  Rat.mul_pos (Rat.mul_pos p.pay p.pay) q.op

theorem share_size : 0 ≤ share v ∧ 2*share v ≤ 1 := by
  have h : mass v.O * share v = mass v.I := anchored v.O q.op _
  constructor
  · apply Rat.le_of_mul_le_mul_left _ q.op
    rw [Rat.mul_zero,h];exact mass0 _
  · apply Rat.le_of_mul_le_mul_left _ q.op
    rw [scale_permute,h,Rat.mul_one];exact p.small

theorem offset_size (s : Bool) :
    0 ≤ offset v s ∧ 2*offset v s ≤ 1 := by
  have a := q.rate.1
  have b := q.rate.2
  cases s
  · have z := p.share_size q
    have l := Rat.mul_nonneg (show 0 ≤ 1-v.ρ by grind) z.1
    have r := Rat.mul_le_mul_of_nonneg_right (show 1-v.ρ ≤ 1 by grind) z.1
    rw [Rat.one_mul] at r
    unfold offset;grind
  · exact ⟨a,p.reserve⟩

theorem clean (s : Bool) :
    v.p*v.p*(mass v.O*raw v s) = 1-offset v s := by
  rw [←Rat.mul_assoc,raw,Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (p.product q))]

theorem centre (s : Bool) :
    1 ≤ 2*(mass v.O*raw v s) ∧ mass v.O*raw v s ≤ k := by
  have a := p.offset_size q s
  have b := p.clean q s
  have c := p.reciprocal
  have z := Rat.mul_pos p.pay p.pay
  constructor
  · have low : v.p*v.p ≤ 1 := by
      have e := Rat.mul_le_mul_of_nonneg_right p.unit (Rat.le_of_lt p.pay)
      rw [Rat.one_mul] at e
      exact Rat.le_trans e p.unit
    apply Rat.le_of_mul_le_mul_left _ z
    rw [scale_permute,b,Rat.mul_one];grind
  · apply Rat.le_of_mul_le_mul_left _ z
    rw [b,Rat.mul_comm];grind

theorem raw_pos (s : Bool) : 0 < raw v s := by
  apply Rat.lt_of_mul_lt_mul_left _ (mass0 v.O)
  rw [Rat.mul_zero]
  have h := (p.centre q s).1;grind

theorem exact_cross :
    v.p*v.p*mass v.O*raw v true = 1-v.ρ := by
  rw [Rat.mul_assoc,p.clean q];rfl

theorem exact_outer :
    v.p*v.p*mass v.O*raw v false + v.p*v.p*mass v.I*raw v true = 1 := by
  have eq : v.p*v.p*mass v.I*raw v true = (1-v.ρ)*share v := by
    rw [←p.exact_cross q]
    have h : mass v.O * share v = mass v.I := anchored v.O q.op _
    calc
      _ = v.p*v.p*(mass v.O*share v)*raw v true := by rw [h]
      _ = _ := by grind
  rw [eq,Rat.mul_assoc (v.p*v.p),p.clean q]
  unfold offset;grind

end Rates
end BHPT.PathCase.Engine.Vacancy
