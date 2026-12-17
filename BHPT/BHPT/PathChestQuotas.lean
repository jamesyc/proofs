module
public import BHPT.PathChestMargins

@[expose] public section

/-! Cyclic quota identities. At an outer site give equal
incoming/outgoing margins. At each inner site fix the outgoing
margin first and take the unique incoming margin that balances
the untouched internal edges. The cyclic shift in pot guarantees
matching totals on every rectangle. -/
namespace BHPT.PathCase.Engine.Vacancy
open Linear
variable {b : Nat}

structure Data (b : Nat) where
  E : ArcStock b
  I : List (Fin b)
  O : List (Fin b)
  p : Rat
  ρ : Rat

variable (v : Data b)

def pot (c : Role) :=
  v.ρ*(v.p*mass v.I)*mass v.O +
    (weight v.E v.I c.next - mass v.I*(v.p*mass v.I))

def outer (c : Role) (_ : Fin b) := pot v c / mass v.O
def leave (c : Role) (_ : Fin b) := pot v c.next / mass v.I
def enter (c : Role) (x : Fin b) :=
  leave v c x + (degreeOut v.E v.I c x - degreeIn v.E v.I c x)

theorem balanced (c : Role) (x : Fin b) :
    degreeOut v.E v.I c x + leave v c x = degreeIn v.E v.I c x + enter v c x := by
  rw [enter];grind

theorem outer_sum (o : 0 < mass v.O) (c : Role) : total v.O (outer v c) = pot v c := by
  unfold outer;rw [constant,anchored v.O o]

theorem leave_sum (i : 0 < mass v.I) (c : Role) : total v.I (leave v c) = pot v c.next := by
  unfold leave;rw [constant,anchored v.I i]

theorem enter_sum (i : 0 < mass v.I) (c : Role) : total v.I (enter v c) = pot v c.prev := by
  unfold enter
  rw [add_total,sub_total,leave_sum v i,weight_in]
  change pot v c.next + (weight v.E v.I c - weight v.E v.I c.prev) = _
  rw [pot,pot,c.prev_next]
  unfold Role.prev
  grind

theorem inner_to_outer (i : 0 < mass v.I) (o : 0 < mass v.O) (c : Role) :
    total v.I (leave v c) = total v.O (outer v c.next) := by
  rw [leave_sum v i,outer_sum v o]

theorem outer_to_inner (i : 0 < mass v.I) (o : 0 < mass v.O) (c : Role) :
    total v.O (outer v c) = total v.I (enter v c.next) := by
  rw [outer_sum v o,enter_sum v i,c.next_prev]

structure Adequate (v : Data b) (M : List (Fin b)) (u d : Rat) : Prop where
  legal : Valid v.E
  i : v.I ⊆ M
  o : v.O ⊆ M
  ip : 0 < mass v.I
  op : 0 < mass v.O
  half : mass v.I ≤ mass v.O
  degreeI : Regular v.E M v.I v.p d
  degreeO : Regular v.E M v.O v.p d
  richI : Rich v.E M v.I u
  richO : Rich v.E M v.O u
  budget : 0 ≤ d
  density : 0 ≤ u
  rate : 0 ≤ v.ρ ∧ v.ρ ≤ 1

namespace Adequate
variable {v} {M : List (Fin b)} {u d : Rat} (q : Adequate v M u d)
include q

theorem outer_small (c : Role) (x : Fin b) :
    Small (d*mass v.I) (outer v c x - v.ρ*(v.p*mass v.I)) := by
  apply Small.cancel _ q.op
  have eq : mass v.O*(outer v c x-v.ρ*(v.p*mass v.I)) =
      weight v.E v.I c.next - mass v.I*(v.p*mass v.I) := by
    have e : mass v.O*outer v c x = pot v c := anchored _ q.op _
    calc
      _ = mass v.O*outer v c x - mass v.O*(v.ρ*(v.p*mass v.I)) := by grind
      _ = _ := by rw [e,pot];grind
  rw [eq]
  exact (regular_weight q.degreeI q.i c.next).absorb
    (Rat.mul_le_mul_of_nonneg_right q.half (Rat.mul_nonneg q.budget (mass0 _)))

theorem leave_small (c : Role) (x : Fin b) :
    Small (d*mass v.O) (leave v c x - v.ρ*(v.p*mass v.O)) := by
  apply Small.cancel _ q.ip
  have eq : mass v.I*(leave v c x-v.ρ*(v.p*mass v.O)) =
      weight v.E v.I c.next.next - mass v.I*(v.p*mass v.I) := by
    have e : mass v.I*leave v c x = pot v c.next := anchored _ q.ip _
    calc
      _ = mass v.I*leave v c x - mass v.I*(v.ρ*(v.p*mass v.O)) := by grind
      _ = _ := by rw [e,pot];grind
  rw [eq]
  exact (regular_weight q.degreeI q.i c.next.next).absorb
    (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left q.half q.budget) (mass0 _))

theorem enter_small (c : Role) (x : Fin b) (hx : x ∈ v.I) :
    Small (3*d*mass v.O) (enter v c x - v.ρ*(v.p*mass v.O)) := by
  have h := regular_out q.degreeI (q.i hx) c
  have g := regular_in q.degreeI (q.i hx) c
  have z := Rat.mul_le_mul_of_nonneg_left q.half q.budget
  have r := (q.leave_small c x).add ((h.absorb z).sub (g.absorb z))
  have eq : enter v c x - v.ρ*(v.p*mass v.O) =
      (leave v c x - v.ρ*(v.p*mass v.O)) +
      ((degreeOut v.E v.I c x - v.p*mass v.I) - (degreeIn v.E v.I c x - v.p*mass v.I)) :=
    by rw [enter];grind
  rw [eq,show 3*d*mass v.O = d*mass v.O + (d*mass v.O + d*mass v.O) by grind]
  exact r

end Adequate
end BHPT.PathCase.Engine.Vacancy
