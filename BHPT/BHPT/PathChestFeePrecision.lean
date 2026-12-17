module
public import BHPT.PathChestAccuracy

@[expose] public section

namespace BHPT.PathCase.StageG
open Engine Engine.Linear Engine.Cascade
variable {b j r g n t H P Q W N : Nat} {L : SideLayout b} {G : Graph (hostOrder b)}
  {S : List (Fin j × Fin b)} {F : FStock L j} {M : Fin j → List (Fin (hostOrder b))}
  {J : FProgram (hostOrder b) g n} {p : Rat}

def spent (b g t : Nat) := damagedBudget g (tolerance b t)

theorem paid (m : permitted b g t) :
    (strength t:Rat) * (spent b g t + 4) ≤ b := by
  have e := afford m
  have g0 := Rat.natCast_nonneg (a:=g)
  have aug : spent b g t + 4 ≤ 10000*tolerance b t := by
    unfold spent damagedBudget;grind only
  have c := lt_scale aug (Rat.natCast_nonneg (a:=strength t))
  have d := tolerance_buy b t
  rw [precisionE,Rat.natCast_mul,Rat.natCast_ofNat] at d
  grind only

theorem stageGPositive (t : Nat) : 0 < chestTests t := by
  have h : 6 ≤ chestA t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  exact Nat.mul_pos (Price.wp _ _) (Price.denom_pos _ h)

theorem links_afforded (m : permitted b g t) :
    spent b g t ≤ ((2*chestTests t:Nat):Rat)⁻¹*b := by
  have cost := paid m
  have count := afford m
  have g0 := Rat.natCast_nonneg (a:=g)
  have z : 0 ≤ spent b g t := by unfold spent damagedBudget;grind only
  have pos := Rat.natCast_pos.mpr (Nat.mul_pos (show 0 < 2 by decide) (stageGPositive t))
  have hr : ((2*chestTests t:Nat):Rat) ≤ strength t :=
    (width_pay t _ _).2
  apply Rat.le_of_mul_le_mul_left _ pos
  rw [←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt pos),Rat.one_mul]
  have le := rt hr z
  have u := Rat.natCast_nonneg (a:=strength t)
  grind only

structure Adequacy (t H b : Nat) (z : Rat) : Prop where
  covers : (H:Rat)*fourth t*z ≤ b

theorem final_margin (m : permitted b g t) :
    Adequacy t (chestPrecision t) b (spent b g t+4) := by
  have e := afford m
  have g0 := Rat.natCast_nonneg (a:=g)
  have z : 0 ≤ spent b g t+4 := by unfold spent damagedBudget;grind only
  exact ⟨Rat.le_trans (rt (width_pay _ _ _).1 z) (paid m)⟩

theorem input_margin (m : permitted b g t) : tolerance b t ≤ spent b g t+4 := by
  unfold spent damagedBudget
  have := afford m
  have := Rat.natCast_nonneg (a:=g)
  grind only

end BHPT.PathCase.StageG
