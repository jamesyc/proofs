module
public import BHPT.PathCOddHallBudget

@[expose] public section

/-! A single scalar Cauchy--Schwarz margin pays every large Hall
subset. The dependence on q+1 is the actual smallest large set. -/
namespace BHPT.PathCase.OddRow
open BHPT.SmallCore BHPT.Coins BHPT.Nibble
variable {g : Nat} (J : OddRow g)

theorem hall_scalar (w : Fin g→Rat) (δ ell upper cap ξ : Rat)
    (δ0 : 0<δ) (ξ0 : 0≤ξ) (weight : ∀ a,δ≤w a) (q s : Nat)
    (reserve : 2*cap≤ξ*δ*(δ*((q+1:Nat):Rat)))
    (strict : ((J.roles.length-s:Nat):Rat)*(upper+ξ)<ell*ell)
    (X : List J.Role) (large : q<X.length) :
    ((J.roles.length-s:Nat):Rat)*
      (upper*J.HallVolume w X*J.HallVolume w X+(X.length:Rat)*(2*cap)) <
      (ell*J.HallVolume w X)*(ell*J.HallVolume w X) := by
  let Z := J.HallVolume w X
  have x0 : 0<(X.length:Rat) := Rat.natCast_pos.mpr (by omega)
  have lb : (X.length:Rat)*δ≤Z := by
    have p := rat_sum_map_le X (fun _ => δ) (fun i => w (J.roleGuest i)) (fun i _ => weight _)
    rw [rat_sum_const] at p
    exact p
  have zLower := Rat.mul_pos x0 δ0
  have z0 : 0<Z := by grind
  have a : (((q+1:Nat):Rat))*δ≤Z := Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (by omega)) (Rat.le_of_lt δ0)) lb
  have b : 2*cap≤ξ*δ*Z :=
    Rat.le_trans reserve (Rat.mul_le_mul_of_nonneg_left (by simpa [Rat.mul_comm] using a)
      (Rat.mul_nonneg ξ0 (Rat.le_of_lt δ0)))
  have exc : (X.length:Rat)*(2*cap)≤ξ*Z*Z := by
    calc
      _ ≤ (X.length:Rat)*(ξ*δ*Z) := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt x0)
      _ = ξ*((X.length:Rat)*δ)*Z := by
        rw [←Rat.mul_assoc (X.length:Rat) (ξ*δ) Z,←Rat.mul_assoc (X.length:Rat) ξ δ,
          Rat.mul_comm (X.length:Rat) ξ,Rat.mul_assoc ξ (X.length:Rat) δ]
      _ ≤ ξ*Z*Z := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left lb ξ0) (Rat.le_of_lt z0)
  let S : Rat := ((J.roles.length-s:Nat):Rat)
  have bound : upper*Z*Z+(X.length:Rat)*(2*cap)≤(upper+ξ)*Z*Z := by
    rw [Rat.add_mul,Rat.add_mul]
    exact Rat.add_le_add_left.mpr exc
  have x : S*(upper*Z*Z+(X.length:Rat)*(2*cap))≤ S*((upper+ξ)*Z*Z) :=
    Rat.mul_le_mul_of_nonneg_left bound Rat.natCast_nonneg
  have y : S*((upper+ξ)*Z*Z)<(ell*Z)*(ell*Z) := by
    rw [←Rat.mul_assoc S _ Z,←Rat.mul_assoc S (upper+ξ) Z,←Rat.mul_assoc (ell*Z) ell Z,
      Rat.mul_comm ell Z,Rat.mul_assoc Z ell ell,Rat.mul_comm Z (ell*ell)]
    exact Rat.mul_lt_mul_of_pos_right (Rat.mul_lt_mul_of_pos_right strict z0) z0
  change S*(upper*Z*Z+(X.length:Rat)*(2*cap))<(ell*Z)*(ell*Z)
  grind

end BHPT.PathCase.OddRow
