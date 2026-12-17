module
public import BHPT.PathChestOpeningPlan

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore BHPT.AtomPrep

variable {c d k b : Nat}

namespace Orders

variable (U : Orders c d k)


theorem menu_value : 0 < U.h ∧ 0 < U.l := by
  obtain ⟨up,vp,wp,_⟩ := U.positive
  have a : 0 < 8*U.v*U.w := Nat.mul_pos (Nat.mul_pos (by decide) vp) wp
  have m : 0 < 2*U.u := Nat.mul_pos (by decide) up
  exact ⟨Nat.mul_pos m (Nat.mul_pos a a), Nat.mul_pos (by decide) (Nat.mul_pos m m)⟩

variable (large : U.threshold ≤ b)
include large

theorem runway : launch (2*U.u) (2*U.v) (2*U.w) ≤ b :=
  Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_left ..)
    (Nat.le_trans (Nat.le_max_left ..) large))

theorem stocks :
    Native b (U.middle b) (U.pending b) (U.long b) (U.slack b)
      (2*U.u) (2*U.v) (2*U.w) := by
  have p := U.constants
  have q := U.monotone
  exact floor_native (by omega) U.rare (by omega)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) U.separated))
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_left ..) large))

theorem margins :
    RoutingMargins (hostOrder b) (U.long b) U.h U.l U.f (U.errors b) := by
  have a : U.z ≤ b := Nat.le_trans (Nat.le_max_right ..)
    (Nat.le_trans (Nat.le_max_left ..) large)
  exact routing_floor U.menu_value.1 U.menu_value.2
    (Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) U.separated))
    (Nat.le_trans (Nat.le_max_left ..) U.accurate)
    (by unfold hostOrder;omega)

end Orders

end BHPT.PathCase.StageG
