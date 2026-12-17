module
public import BHPT.PathChestThreshold

@[expose] public section

namespace BHPT.PathCase
open Engine Linear Engine.Cascade Engine.Measure
variable {b j t P Q r H k a : Nat} {C : Chest b j} {p : Rat} {δ : Role → Rat}
  {L : List (Triangle b)}

/-! Exact final rejoin. Physical ingredients and guest slots
are checked against the *same* F boundary: three separately
prescribed edge stocks, two legal internal sites per request,
and a fixed paired start/end. -/

/-- Stage G from numerical tests, with no orientation, reserved
edges, fractional solution or triangle design supplied as input. -/
theorem stage_g (M : MaskCounts C t P Q r H) (pairs : SidePairs C H r)
    (h : ChestProfile b j r P Q p δ)
    (base : RawLinks C p (chestTests t)) (mixed : MixedLinks C p δ (chestTests t))
    (high : chestPrecision t ≤ H) (big : chestCutoff t ≤ b) :
    C.Solved := by
  obtain ⟨_,bill⟩ := chestLitmus M pairs h base mixed high big
  exact fourth_role M bill

/-- The finite-inventory form has exactly the same conclusion. -/
theorem stage_g_inventory (M : MaskCounts C t P Q r H) (pairs : SidePairs C H r)
    (h : ChestProfile b j r P Q p δ)
    (tests : ∀ w ∈ inventory b j, initialTest C p δ (chestTests t) w)
    (high : chestPrecision t ≤ H) (big : chestCutoff t ≤ b) :
    C.Solved := by
  have hr := inventory_exact.mp tests
  exact stage_g M pairs h hr.1 hr.2 high big

/-- Produce real three-edge runs on the full residual graph, not
merely triples or copies on an auxiliary set of labels. -/
theorem FStock.stage_g {S : SideLayout b} (F : FStock S j)
    (M : MaskCounts F.chest t P Q r H) (pairs : SidePairs F.chest H r)
    (h : ChestProfile b j r P Q p δ)
    (base : RawLinks F.chest p (chestTests t)) (mixed : MixedLinks F.chest p δ (chestTests t))
    (high : chestPrecision t ≤ H) (big : chestCutoff t ≤ b) :
    Nonempty F.PaidRuns :=
  F.realize (BHPT.PathCase.stage_g M pairs h base mixed high big)

end BHPT.PathCase
