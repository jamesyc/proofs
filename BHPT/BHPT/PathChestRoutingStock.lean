module
public import BHPT.PathChestRoutingInitial

@[expose] public section

namespace BHPT.PathCase.StageG
open BHPT.SmallCore

variable {v g t h f l m : Nat} {J : FProgram v g t} {G : Graph v}
  {side : Fin v → Bool} {P3 : List (Fin v × Fin v)}

theorem ForecastF.route {o : Fin v}
    (a : ForecastF J G side P3 o h l m)
    (margins : RoutingMargins v g h l f m) :
    J.CorrectionStock G side P3 g (v/h) (24*h*m) (2*m) (v*m) := by
  refine ⟨⟨a.quota,?_⟩,a.even,a.balanced,?_,routingDebt a.close,
    margins.saturation,?_⟩
  · intro i c Y d y clean
    exact Nat.lt_of_lt_of_le margins.room
      (a.menus (J.guest i) c Y d y (fun hy => a.admissible i o (clean o hy) rfl))
  · intro x
    change (initialRow J G side P3 x).natAbs ≤ _
    have enough := a.close x
    omega
  · intro x y ne zx zy
    exact margins.opportunities x y a.lower
      (a.slots x y ne (fun e => zx (e.symm ▸ a.center)) (fun e => zy (e.symm ▸ a.center)))

/-- floor order estimate for the actual number of J1 rows and
the chosen signed-error margin. -/
theorem routing_floor {z : Nat} (hp : 0 < h) (lp : 0 < l)
    (separated : 100*h ≤ f) (accurate : routeDenom h l f ≤ z)
    (large : z ≤ v) : RoutingMargins v (v/f) h l f (v/z) := by
  have fp : 0 < f := Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) hp) separated
  have zp : 0 < z := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (by decide) hp) lp) (Nat.mul_pos fp fp)) accurate
  have ff : f ≤ z := by
    apply Nat.le_trans _ accurate
    exact Nat.le_trans (Nat.le_mul_of_pos_left f fp)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide) hp) lp))
  exact ⟨hp,lp,(Nat.le_div_iff_mul_le zp).mpr (by rwa [Nat.one_mul]),separated,
    floor_twice fp (Nat.le_trans ff large),Nat.mul_div_le ..,
    Nat.le_trans (Nat.mul_le_mul_right _ accurate) (Nat.mul_div_le ..)⟩

end BHPT.PathCase.StageG
