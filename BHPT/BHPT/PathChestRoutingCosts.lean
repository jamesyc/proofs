module
public import BHPT.PathChestRoutingMargins

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {v g t h f l m : Nat} {J : FProgram v g t} {G : Graph v}
  {side : Fin v → Bool} {P3 : List (Fin v × Fin v)}

namespace RoutingMargins
variable (u : RoutingMargins v g h l f m)
include u

theorem blocked :
    v*m + 2*(24*h*m+2*m)*g ≤ 53*h*m*v := by
  have q := u.fpos
  have w := u.visible
  have r : g ≤ v := Nat.le_trans (Nat.le_mul_of_pos_left _ q) u.upper
  have p : 24*h*m + 2*m ≤ 26*h*m := by
    rw [Nat.mul_assoc,Nat.mul_assoc 26]
    have t : m ≤ h*m := Nat.le_mul_of_pos_left _ w
    omega
  calc
    _ ≤ v*m + 2*(26*h*m)*v :=
      Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 p) r)
    _ ≤ h*m*v + 2*(26*h*m)*v :=
      Nat.add_le_add (by rw [Nat.mul_comm v];exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ w)) (Nat.le_refl _)
    _ = _ := by
      rw [show 2*(26*h*m)*v=52*(h*m*v) by rw [show (52:Nat)=2*26 by decide];ac_rfl,
        show 53*h*m*v=53*(h*m*v) by ac_rfl]
      omega

theorem pairs : 2*l*(v*m + 2*(24*h*m+2*m)*g) < g*g := by
  let z := v*m + 2*(24*h*m+2*m)*g
  have cap : 4*(f*f)*(2*l*z) < 4*(f*f)*(g*g) := by
    calc
      _ ≤ 4*(f*f)*(2*l*(53*h*m*v)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u.blocked)
      _ = 424*(h*l*(f*f)*m*v) := by
        rw [show (424:Nat)=4*2*53 by decide];ac_rfl
      _ < 1000*(h*l*(f*f)*m*v) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos u.visible u.common)
            (Nat.mul_pos u.fpos u.fpos)) u.large) u.vpos)
      _ = (routeDenom h l f*m)*v := by unfold routeDenom;ac_rfl
      _ ≤ v*v := Nat.mul_le_mul_right _ u.debt
      _ ≤ 2*f*g*(2*f*g) := Nat.mul_le_mul u.lower u.lower
      _ = _ := by rw [show (4:Nat)=2*2 by decide];ac_rfl
  exact Nat.lt_of_mul_lt_mul_left cap

end RoutingMargins

end BHPT.PathCase.StageG
