module
public import BHPT.PathChestCensusBands

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

/-! The only G-specific choices offered to E are:
  * one inverse lower bound t for the rates j/b, r/b, (W/N)^2,
  * one explicit minimum order,
  * one precision and a small bound on the number of J1 rows.
There is no threshold universally quantified over later F routings.
-/

structure Tallies (b j r W N t : Nat) : Prop where
  positive : 0 < t
  free : 0 < W
  full : W ≤ N
  guests : j ≤ b
  paid : r ≤ b
  per_guest : b ≤ t*j
  per_row : b ≤ t*r
  per_slot : N*N ≤ t*(W*W)
  scarce : 48*(N*N)*r ≤ (W*W)*b

theorem residual_profile (q : Tallies b j r W N t) (n : cutoff t ≤ b) :
    ChestProfile b j r (W*W) (N*N) (pEdge b j r) (slotRate b r W N) := by
  have large : chestCutoff t ≤ b := Nat.le_trans (Nat.le_max_left ..) n
  have floor := (chestThresholds (Nat.le_refl _) large).2.2
  exact supplied_profile (by omega) (Nat.lt_of_lt_of_le q.free q.full) q.full q.paid

theorem residual_bounds (q : Tallies b j r W N t) (n : cutoff t ≤ b) :
    Bounds t (W*W) (N*N) b j r (chestPrecision t) := by
  have large : chestCutoff t ≤ b := Nat.le_trans (Nat.le_max_left ..) n
  have f := chestThresholds (Nat.le_refl _) large
  have pos := Nat.lt_of_lt_of_le q.free q.full
  exact ⟨q.positive,Nat.mul_pos q.free q.free,Nat.mul_pos pos pos,q.guests,q.per_guest,
    q.per_row,q.per_slot,q.scarce,f.2.1,f.1⟩

/-- Two lists of quantitative observations at E, both computable
from the data that exist before F makes its first decision. -/
structure Prepared (t : Nat) (L : SideLayout b) (G : Graph (hostOrder b))
    (S : List (Fin j × Fin b)) (M : Fin j → List (Fin (hostOrder b)))
    (r W N : Nat) : Prop where
  schedule : rowSize S r
  feasible : Tallies b j r W N t
  measured : Probed L G S M (slotRate b r W N) (tolerance b t)
  masks : Census L S M (slotRate b r W N) (tolerance b t)

end BHPT.PathCase.StageG
