module
public import BHPT.PathChestWedgeForecast

@[expose] public section

namespace BHPT.PathCase.Engine.Measure
open Linear Round Vacancy Cascade Coins
variable {b j k : Nat} {C : Chest b j} {A : Direction b} {p h : Rat} {δ : Role → Rat}
  {E R : ArcStock b} {M I O : List (Fin b)} {c : Role} {x y z : Fin b}
  {D : List (Trio b)} {L K : List (Triangle b)} {g : Option (Fin j)}

variable {a l u : Rat} {v : Data b} {IO OI : Sheets b} {U : Pages b} {W : Volume b}

/-! At the first sweep the two non-fixed positions are restricted
to O. The remaining one can be in either part of the split. -/

structure Exposure (v : Data b) (a l : Rat) : Prop where
  base : 6 ≤ a
  op : 0 < mass v.O
  pay : 0 < v.p
  unit : v.p ≤ 1
  all : mass v.I + mass v.O = (b:Rat)
  part : a*mass v.I ≤ 4*mass v.O
  fee : a*l ≤ 1
  rare : a*v.ρ ≤ 1
  rare0 : 0 ≤ v.ρ

theorem outer_price (s : Split v) (f : Fractional v u l IO OI U W)
    (h : x ∈ v.I ++ v.O) (j : y ∈ v.O) (m : z ∈ v.O) (c : Role) :
    ∃ r, AtRate v u l r (boundary v.E c x y z)
      ((Round.sheet s f).pay (rotate c x y z)) := by
  change ∃ r, AtRate v u l r (boundary v.E c x y z)
    (payment v.I U W (rotate c x y z))
  rcases List.mem_append.mp h with inside|outside
  · rw [inside_payment s inside j m]
    exact ⟨true,f.crossing c x inside y j z m⟩
  rw [outside_payment s outside j m]
  refine ⟨false,?_⟩
  cases c with
  | x => exact f.outside x outside y j z m
  | y =>
    rw [←show Role.x.next = .y from rfl,boundary_turn]
    exact f.outside z m x outside y j
  | z =>
    rw [←show Role.y.next = .z from rfl,boundary_turn,
      ←show Role.x.next = .y from rfl,boundary_turn]
    exact f.outside y j z m x outside

theorem Exposure.off (e : Exposure v a l) (r : Bool) :
    0 ≤ a*offset v r ∧ a*offset v r ≤ 4 := by
  have a0 : 0 ≤ a := by have := e.base; grind
  have z := e.rare0
  have h := e.rare
  cases r with
  | true => exact ⟨Rat.mul_nonneg a0 z,by change a*v.ρ ≤ 4;grind only⟩
  | false =>
    have g := rt e.base z
    have u : 0 ≤ 1-v.ρ := by grind only
    have m : 0 ≤ share v := by
      rw [share,Rat.div_def]
      exact Rat.mul_nonneg (mass0 _) (Rat.le_of_lt (Rat.inv_pos.mpr e.op))
    refine ⟨Rat.mul_nonneg a0 (Rat.mul_nonneg u m),?_⟩
    change a*((1-v.ρ)*share v) ≤ 4
    have b := lt_scale (rt (show 1-v.ρ ≤ 1 by grind only) m) a0
    have bound : a*share v ≤ 4 := by
      apply Rat.le_of_mul_le_mul_left _ e.op
      rw [scale_permute,share,anchored _ e.op,Rat.mul_comm _ 4]
      exact e.part
    grind only


end BHPT.PathCase.Engine.Measure
