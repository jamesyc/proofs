module
public import BHPT.PathChestBooksToPacking

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {v g t h f l m : Nat} {J : FProgram v g t} {G : Graph v}
  {side : Fin v → Bool} {P3 : List (Fin v × Fin v)}

/-! Integer-only F budgets. The first "size" v is the actual host
order; f bounds the inverse row density, h the inverse one/two
edge menu scale, l the inverse two-free-slot frequency, and m
is the initial discrepancy scale in numbers of incidents. -/

def routeDenom (h l f : Nat) := 1000*h*l*(f*f)

structure RoutingMargins (v g h l f m : Nat) : Prop where
  visible : 0 < h
  common : 0 < l
  large : 0 < m
  separated : 100*h ≤ f
  lower : v ≤ 2*f*g
  upper : f*g ≤ v
  debt : routeDenom h l f * m ≤ v

namespace RoutingMargins
variable (u : RoutingMargins v g h l f m)
include u

theorem fpos : 0 < f := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) u.visible) u.separated

theorem vpos : 0 < v :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) u.visible) u.common)
    (Nat.mul_pos u.fpos u.fpos)) u.large) u.debt

theorem gpos : 0 < g := by
  have e := u.lower
  have a := u.vpos
  cases g with
  | zero => rw [Nat.mul_zero] at e; omega
  | succ => omega

theorem room : 12 + 12*g + 4*g + v/h < 4*(v/h) := by
  have p : 100*g ≤ v/h := by
    apply (Nat.le_div_iff_mul_le u.visible).mpr
    calc
      _ = 100*h*g := by ac_rfl
      _ ≤ f*g := Nat.mul_le_mul_right g u.separated
      _ ≤ _ := u.upper
  have q := u.gpos
  omega

theorem saturation : 12*(v*m) < (v/h+1)*(24*h*m) := by
  have p : v < (v/h+1)*h := by
    have q := Nat.mod_add_div v h
    have r := Nat.mod_lt v u.visible
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (v/h)]
    omega
  calc
    _ ≤ 24*(v*m) := by omega
    _ < 24*((v/h+1)*h*m) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right p u.large) (by decide)
    _ = _ := by ac_rfl

end RoutingMargins

end BHPT.PathCase.StageG
