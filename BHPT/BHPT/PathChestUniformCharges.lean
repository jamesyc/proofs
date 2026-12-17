module
public import BHPT.PathChestLeaseExponent

@[expose] public section

namespace BHPT.PathCase.Engine.Cascade
open Linear Round Vacancy Clear
variable {b k : Nat} {v : Data b} {I O Z : List (Fin b)} {p e d g r n m L a u f : Rat} {s : Scale}

/-! Reduction of the size-dependent charges to one list of
parameter-only inequalities. -/

structure Plain (s : Scale) (p : Rat) : Prop extends Tariff s.k s.a s.R p where
  base6 : 6 ≤ s.a
  positive_m : 0 < s.m
  precision_t : precision s.k s.R ≤ s.t
  sweep : sweepCut s.k s.η ≤ s.m
  rpos : 0 < s.ρ
  cost : 0 < s.η
  first : s.first ≤ s.tol
  deep : s.fine ≤ s.ρ*s.tol
  charge : (s.R:Rat)*s.ρ + s.fine ≤ s.tol
  rare : (s.R:Rat)*s.ρ ≤ 1
  fine_gap : 0 ≤ s.price
  fine_tol : 0 ≤ s.tol
  low : (s.R:Rat) ≤ s.ρ*(s.ρ*s.m)
  count : (s.R:Rat)*s.η*(2*(s.a:Rat)) ≤ s.ρ*s.ρ
  gaps : (s.R:Rat)*s.price ≤ s.ρ
  tolerance : (s.R:Rat)*s.tol ≤ 1

namespace Plain
variable (h : Plain s p)
include h

theorem amounts (w : s.WideEnough I O) : Amounts s.k s.a s.R p s.ρ
    (mass I) (mass O) (s.billSize I O) s.price s.tol := by
  have j : 0 ≤ s.ρ := Rat.le_of_lt h.rpos
  have v := Rat.natCast_le_natCast.mpr w.size
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at v
  have q := Rat.natCast_nonneg (a:=I.length)
  have z := Rat.le_of_lt h.cost
  have r := h.toTariff.L0
  refine ⟨h.toTariff,h.rpos,h.rare,
    Rat.le_trans h.low (lt_scale (lt_scale (Rat.natCast_le_natCast.mpr w.lo) j) j),
    ?_,mass0 _,mass0 _,Rat.mul_nonneg z (mass0 _),h.fine_gap,h.fine_tol,
    ?_,h.gaps,h.tolerance⟩
  · unfold mass;grind only
  · rw [Scale.billSize,rat_append]
    have x := lt_scale v (Rat.mul_nonneg r z)
    have y := rt h.count q
    unfold mass
    grind only

theorem margin : s.fine ≤ s.tol := by
  have j := Rat.mul_nonneg h.toTariff.L0 (Rat.le_of_lt h.rpos)
  have c := h.charge
  grind only

theorem two : 2*s.ρ ≤ 1 := by
  have z := rt h.toTariff.big (Rat.le_of_lt h.rpos)
  have x := h.rare
  have c := h.rpos
  grind only

theorem checked (E : ArcStock b) (w : s.WideEnough I O) (small : SmallPart s.a I Z) :
    s.Checked (s.view E I O p) Z := by
  have sz : (s.a:Rat)*mass Z ≤ 2*mass I := by
    have t := Rat.natCast_le_natCast.mpr small.small
    rwa [Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at t
  have q := h.amounts w
  exact ⟨Amounts.supply (v:=s.view E I O p) q small.sub sz,
    q.inner_room,q.carry h.charge,h.margin⟩

theorem calibrate : s.Calibrated p :=
  ⟨h.base6,h.positive_m,h.precision_t,h.sweep,h.density,h.thick,
    h.rpos,h.two,h.cost,h.fine_gap,h.first,h.deep,fun {_} E {_ _ _} w q => h.checked E w q⟩

end Plain

end BHPT.PathCase.Engine.Cascade
