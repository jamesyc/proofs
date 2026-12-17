module
public import BHPT.PathDRawFloor

@[expose] public section

namespace BHPT.PathCase.StageG.CPanel
open BHPT.SmallCore BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine

private theorem unit_power_near {x y e : Rat} (xu : 0≤x ∧ x≤1) (yu : 0≤y ∧ y≤1)
    (h : Near x y e) (k : Nat) : Near (x^k) (y^k) ((k:Rat)*e) := by
  have e0 : 0≤e := by have a:=h.up; have b:=h.down; grind only
  induction k with
  | zero => simpa only [Rat.pow_zero,Rat.natCast_ofNat,Rat.zero_mul] using Near.refl 1
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ,Rat.natCast_add,Rat.natCast_ofNat]
    have k0 : 0≤(k:Rat)*e := Rat.mul_nonneg Rat.natCast_nonneg e0
    have u := ih.scale xu.1
    have v := h.scale (CPanel.unit_pow yu k).1
    rw [Rat.mul_comm x (x^k),Rat.mul_comm x (y^k)] at u
    have w := u.combine v
    have m := Rat.mul_le_mul_of_nonneg_right xu.2 k0
    have n := Rat.mul_le_mul_of_nonneg_right (CPanel.unit_pow yu k).2 e0
    exact w.grow (by rw [Rat.add_mul,Rat.one_mul] at *; grind only)

private theorem near_shift {x y r S : Rat} (h : Near x y r) (r0 : 0≤r)
    (S0 : 0≤S) (S1 : S≤1) : Near (S*x) (S*y) r :=
  (h.scale S0).grow (by simpa only [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right S1 r0)

variable {b j q : Nat}
local notation "V" => Fin (hostOrder b)

/-- Recenter the original B tests before C samples. An additive
constant 100 suffices for every query; degree and pin counts are
charged separately, and the graph law is unchanged. -/
theorem RawDTests.recenter {A : List V} {o : V} {H : Graph (hostOrder b)}
    {free : Fin j→V→Bool} {pins : Fin j→List V}
    {F₀ F d ξ g₀ g : Rat}
    (R : RawDTests A o H free pins (q+1) F₀ d ξ g₀)
    (Amax : A.length≤hostOrder b) (jm : j≤hostOrder b)
    (Funit : 0≤F ∧ F≤1) (F₀unit : 0≤F₀ ∧ F₀≤1) (dunit : 0≤d ∧ d≤1)
    (Fnear : Near F₀ F (10/(hostOrder b:Rat))) (gnear : Near g₀ g 2)
    (g₀0 : 0≤g₀) (g₀m : g₀≤(hostOrder b:Rat)) :
    RawDTests A o H free pins q F d (ξ+100) g := by
  let N := (hostOrder b:Rat)
  let E := 10/N
  have np : 0<N := Rat.natCast_pos.mpr (by unfold hostOrder; omega)
  have E0 : 0≤E := Rat.mul_nonneg (by decide +kernel) (Rat.le_of_lt (Rat.inv_pos.mpr np))
  have EN : E*N=10 := Rat.div_mul_cancel (Rat.ne_of_gt np)
  have AL : (A.length:Rat)≤N := Rat.natCast_le_natCast.mpr Amax
  have J : (j:Rat)≤N := Rat.natCast_le_natCast.mpr jm
  refine ⟨⟨R.graph.unit,fun X nd sz away => (R.graph.count X nd sz away).grow ?_⟩,?_,?_,?_,?_⟩
  · grind only
  · intro i
    refine ⟨Funit, fun X nd sz away => ?_⟩
    have D0 := CPanel.unit_pow dunit X.length
    have h := (near_shift Fnear E0 D0.1 D0.2).scale (Rat.natCast_nonneg (a:=A.length))
    have h' : Near (F₀*d^X.length*(A.length:Rat)) (F*d^X.length*(A.length:Rat)) ((A.length:Rat)*E) := by
      simpa only [Rat.mul_comm,Rat.mul_assoc] using h
    have m := Rat.mul_le_mul_of_nonneg_right AL E0
    exact ((R.guest i).count X nd sz away |>.combine h').grow (by grind only)
  · intro X nd sz away
    have p := (unit_power_near F₀unit Funit Fnear X.length).scale (Rat.natCast_nonneg (a:=j))
    have h : Near (F₀^X.length*(j:Rat)) (F^X.length*(j:Rat)) ((X.length:Rat)*((j:Rat)*E)) := by
      have eq : (j:Rat)*((X.length:Rat)*E)=(X.length:Rat)*((j:Rat)*E) := by grind only
      rw [Rat.mul_comm (F₀^X.length) (j:Rat),Rat.mul_comm (F^X.length) (j:Rat),←eq]
      exact p
    have x : (X.length:Rat)≤8 := Rat.natCast_le_natCast.mpr sz
    have y := Rat.mul_le_mul_of_nonneg_right J E0
    rw [Rat.mul_comm N E,EN] at y
    have z := Rat.mul_le_mul_of_nonneg_left y (Rat.natCast_nonneg (a:=X.length))
    have zz := Rat.mul_le_mul_of_nonneg_right x (by decide +kernel : (0:Rat)≤10)
    exact ((R.test2 X nd sz away).combine h).grow (by grind only)
  · intro i x out hx
    have y := Rat.mul_le_mul_of_nonneg_left dunit.2 (by decide +kernel : (0:Rat)≤2)
    have h : Near (2*((q+1:Nat):Rat)*d) (2*(q:Rat)*d) 2 := by
      simp only [Rat.natCast_add,Rat.natCast_ofNat]
      constructor <;> grind only
    exact ((R.test3 i x out hx).combine h).grow (by grind only)
  · intro x out X nd sz away ax
    have p := (unit_power_near F₀unit Funit Fnear X.length).scale g₀0
    have l : Near (F₀^X.length*g₀) (F^X.length*g₀) ((X.length:Rat)*(g₀*E)) := by
      have eq : g₀*((X.length:Rat)*E)=(X.length:Rat)*(g₀*E) := by grind only
      rw [Rat.mul_comm (F₀^X.length) g₀,Rat.mul_comm (F^X.length) g₀,←eq]
      exact p
    have u := CPanel.unit_pow Funit X.length
    have h := l.combine (near_shift gnear (by decide +kernel) u.1 u.2)
    have z := Rat.mul_le_mul_of_nonneg_right g₀m E0
    rw [Rat.mul_comm (hostOrder b:Rat) E,EN] at z
    have zy := Rat.mul_le_mul_of_nonneg_left z (Rat.natCast_nonneg (a:=X.length))
    have xlen : (X.length:Rat)≤2 := Rat.natCast_le_natCast.mpr sz
    have zz := Rat.mul_le_mul_of_nonneg_right xlen (by decide +kernel : (0:Rat)≤10)
    exact ((R.test4 x out X nd sz away ax).combine h).grow (by grind only)

end BHPT.PathCase.StageG.CPanel
