module
public import BHPT.PathChestDamping

@[expose] public section

/-! Exact crossing quotas with a relative price error. -/
namespace BHPT.PathCase.Engine.Vacancy
open Linear
variable {b : Nat} {v : Data b} {M : List (Fin b)} {u d : Rat}

theorem Precise.forward (q : Precise v M u d) (c : Role) :
    ∃ W, Offset v.I v.O (contact v.E c c.next) (leave v c) (outer v c.next)
      v.ρ (36*(v.ρ*d)*(u*u)) W := by
  apply scaled_offset (p:=v.p) q.ip q.op (Rat.mul_nonneg q.density q.density)
    (q.toAdequate.cross c).1 q.rate (inner_to_outer v q.ip q.op c)
  · intro x hx;exact regular_out q.degreeO (q.i hx) c
  · intro y hy
    have h := regular_in q.degreeI (q.o hy) c.next
    rw [degreeIn,c.next_prev] at h;exact h
  · intro x _;exact triple_error (q.leave_small c x) q.innerBudget (mass0 _)
  · intro y _;exact triple_error (q.outer_small c.next y) q.innerBudget (mass0 _)

theorem Precise.backward (q : Precise v M u d) (c : Role) :
    ∃ W, Offset v.O v.I (contact v.E c c.next) (outer v c) (enter v c.next)
      v.ρ (36*(v.ρ*d)*(u*u)) W := by
  apply scaled_offset (p:=v.p) q.op q.ip (Rat.mul_nonneg q.density q.density)
    (q.toAdequate.cross c).2 q.rate (outer_to_inner v q.ip q.op c)
  · intro x hx;exact regular_out q.degreeI (q.o hx) c
  · intro y hy
    have h := regular_in q.degreeO (q.i hy) c.next
    rw [degreeIn,c.next_prev] at h;exact h
  · intro x _;exact triple_error (q.outer_small c x) q.innerBudget (mass0 _)
  · intro y hy;exact q.enter_small c.next y hy

theorem Precise.correct (q : Precise v M u d) :
    ∃ IO OI, Corrected v (36*(v.ρ*d)*(u*u)) IO OI := by
  exact ⟨fun c => Classical.choose (q.forward c),fun c => Classical.choose (q.backward c),
    fun c => Classical.choose_spec (q.forward c), fun c => Classical.choose_spec (q.backward c)⟩

theorem Precise.scaled (q : Precise v M u d) :
    ∃ IO OI, Corrected v (v.ρ*gap d u) IO OI := by
  rw [show v.ρ*gap d u = 36*(v.ρ*d)*(u*u) by unfold gap;grind]
  exact q.correct

theorem Precise.broad (q : Precise v M u d) {IO OI}
    (h : Corrected v (v.ρ*gap d u) IO OI) : Corrected v (gap d u) IO OI := by
  have le := Rat.mul_le_mul_of_nonneg_right q.rate.2 (gap_zero q.budget q.density)
  rw [Rat.one_mul] at le
  exact ⟨fun c => (h.first c).absorb le,fun c => (h.second c).absorb le⟩

end BHPT.PathCase.Engine.Vacancy
