module
public import BHPT.PathChestAlarms
public import BHPT.PathChestRuns

@[expose] public section

/-! Finite fourth-role theorem. Each alarm refers to a true row
or demand of the original untrimmed network. The constant 4000
is only a rounding unit, not a cutoff for the whole conjecture. -/

namespace BHPT.PathCase
open SmallCore
variable {b j u : Nat}

/-- A closed sufficient threshold when a positive lower bound on
the common degree floor is given reciprocally. -/
def assignmentCutoff (inverse : Nat) := (8000*inverse)^2

theorem assignment_width {k D b : Nat} (pos : 0 < k)
    (large : assignmentCutoff k ≤ b) (dense : b ≤ D*k) :
    0 < D/4000 ∧ b ≤ (D/4000)*(D/4000) := by
  let a := 8000*k
  let t := D/4000
  have p : 0 < a := by unfold a; omega
  have h : a*a ≤ b := by simpa [assignmentCutoff,Nat.pow_two,a] using large
  have a₂ : 8000*8000*k ≤ D := by
    apply Nat.le_of_mul_le_mul_right _ pos
    have eq : 8000*8000*k*k = a*a := by unfold a; ac_rfl
    exact Nat.le_trans (Nat.le_of_eq eq) (Nat.le_trans h dense)
  have b₁ : D ≤ 8000*t := by unfold t; omega
  have b₂ : 8000*k ≤ t := by unfold t; omega
  refine ⟨by omega,?_⟩
  have c := Nat.le_trans dense (Nat.mul_le_mul_right k b₁)
  rw [Nat.mul_right_comm] at c
  exact Nat.le_trans c (Nat.mul_le_mul_right t b₂)

theorem count_pending (C : Chest b j) : C.pending.length ≤ b*b := by
  let W := List.finRange b
  have sub : C.cross ⊆ Rect.links (fun _ _ => true) W W := by
    intro e _
    exact Rect.mem_links.mpr ⟨List.mem_finRange _,List.mem_finRange _,rfl⟩
  have h := C.cross_nodup.length_le_of_subset sub
  rw [C.total,Rect.length] at h
  have all : (W.filter (fun _ => true)) = W := List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [List.countP_eq_length_filter,all,mass_const] at h
  simpa [W] using h

theorem alarm_capacity (C : Chest b j) (pos : 0 < u) (width : b ≤ u*u) :
    3^(180*u) * (4*C.pending.length) < 2^(300*u) := by
  have bound : u ≤ 2^u := Nat.le_of_lt Nat.lt_two_pow_self
  have b₁ := Nat.le_trans width (Nat.mul_le_mul bound bound)
  have b₂ := Nat.le_trans (count_pending C) (Nat.mul_le_mul b₁ b₁)
  have h : 4*C.pending.length ≤ 2^(6*u) := by
    apply Nat.le_trans (Nat.mul_le_mul_left 4 b₂)
    rw [show 4 = 2^2 from rfl,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
  rw [show 180*u = 30*(6*u) by omega,show 300*u = 50*(6*u) by omega,
      Nat.pow_mul 3 30,Nat.pow_mul 2 50,←Nat.mul_pow]
  exact Nat.pow_lt_pow_left (by decide) (by omega)

theorem Chest.Projected.solve {C : Chest b j} {A : C.AlarmTests u}
    {L : List (Triangle b)} (G : Projected A L) : C.Solved := by
  have eq : 2000*u = 8*(250*u) := by omega
  exact solve_of_static G.physical eq (by have := A.positive; omega)
    G.quota (alarm_capacity C A.positive A.width) G.initial_room

/-- The realized chest consumes all three edge blocks, in their
original graph, and charges both real interior positions to their
actual original guest key. -/
theorem FStock.projected_runs {n : Nat} {S : SideLayout n} (F : FStock S j)
    {A : F.chest.AlarmTests u} {L : List (Triangle n)}
    (P : Chest.Projected A L) : Nonempty F.PaidRuns :=
  F.realize P.solve

end BHPT.PathCase
