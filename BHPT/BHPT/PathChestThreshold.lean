module
public import BHPT.PathChestTriangleRates

@[expose] public section

namespace BHPT.PathCase
open Engine Linear Engine.Cascade Engine.Measure
variable {b j t P Q r H k a : Nat} {C : Chest b j} {p : Rat} {δ : Role → Rat}
  {L : List (Triangle b)}

/-! Every threshold below is a closed natural expression in the
single inverse-density parameter t. Even though no attempt is made
to minimize them, none is selected from an eventuality assertion. -/

def chestK (t : Nat) := t*t

def chestA (t : Nat) :=
  let k := chestK t
  max (max 6 (12000*k*k*k)) (max (4*(2*k^8)) (chestSlope k t))

def chestTests (t : Nat) := Price.initial (chestK t) (chestA t)

def chestPrecision (t : Nat) :=
  max (maskPrecision t) (physicalPrecision t (chestK t) (chestA t))

def chestCutoff (t : Nat) :=
  max (max 10 (maskCutoff t)) (physicalCut t (chestK t) (chestA t))

theorem chestScale (tp : 0 < t) : Magnitude (chestK t) (chestA t) := by
  refine ⟨Nat.mul_pos tp tp,?_,?_,?_⟩
  · exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  · exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  · exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)

theorem chestLevel (t : Nat) : chestSlope (chestK t) t ≤ chestA t :=
  Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)

theorem chestThresholds (h : chestPrecision t ≤ H) (n : chestCutoff t ≤ b) :
    maskPrecision t ≤ H ∧ maskCutoff t ≤ b ∧ 10 ≤ b :=
  ⟨Nat.le_trans (Nat.le_max_left ..) h,
    Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_left ..) n),
    Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_left ..) n)⟩

theorem chestLitmus (M : MaskCounts C t P Q r H) (pairs : SidePairs C H r)
    (h : ChestProfile b j r P Q p δ)
    (base : RawLinks C p (chestTests t)) (mixed : MixedLinks C p δ (chestTests t))
    (high : chestPrecision t ≤ H) (big : chestCutoff t ≤ b) :
    ∃ L : List (Triangle b), Rated C L P Q r :=
  rate_supply M pairs h (chestScale M.hierarchy.tpos) (h.thick M.hierarchy)
    (chestLevel t) base mixed (Nat.le_trans (Nat.le_max_right ..) high)
    (Nat.le_trans (Nat.le_max_right ..) big) (chestThresholds high big).2.2

end BHPT.PathCase
