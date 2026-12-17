module
public import BHPT.PathChestTaskPrices

@[expose] public section

namespace BHPT.PathCase
open Engine Linear Engine.Cascade Engine.Measure
variable {b j t P Q r H k a : Nat} {C : Chest b j} {p : Rat} {δ : Role → Rat}
  {L : List (Triangle b)}

theorem ChestProfile.rate_tasks
    (h : ChestProfile b j r P Q p δ) (s : Bounds t P Q b j r H)
    (wide : 1 ≤ (k:Rat)*p) (level : chestSlope k t ≤ a) (base : 0 < a)
    (physical : C.Physical L)
    (marks : CalibratedMarks C p δ a ((k:Rat)*k) L) : Rated C L P Q r := by
  have p0 := (h.density s).1
  have f0 := Rat.mul_nonneg p0 (Rat.mul_nonneg (h.bounds .x).1 (h.bounds .y).1)
  have m0 := Rat.mul_nonneg p0 (h.bounds .z).1
  refine ⟨physical,?_,?_⟩
  · rintro ⟨g,z⟩ _
    have hit := marks (some g) .z z
    rw [marked_task] at hit
    exact h.task_cast (amplify_task (mixed_floor wide (h.free_floor s)) f0 level base
      (b:=b) (m:=((C.eligible L (g,z)).length:Rat)) hit)
  intro w g x
  have m := amplify_side (mixed_floor wide (h.pending_floor s)) m0 level base
    (marks (some g) (side w) x) (h.side_limit s g w)
  have sub := Rat.natCast_le_natCast.mpr (marked_side C L g x w)
  apply h.projected_cast
  exact Rat.le_trans (lt_scale sub (by decide)) m

theorem rate_supply (M : MaskCounts C t P Q r H) (pairs : SidePairs C H r)
    (h : ChestProfile b j r P Q p δ) (scale : Magnitude k a) (wide : 1 ≤ k*p)
    (level : chestSlope k t ≤ a)
    (links : RawLinks C p (Price.initial k a)) (mixed : MixedLinks C p δ (Price.initial k a))
    (prec : physicalPrecision t k a ≤ H) (big : physicalCut t k a ≤ b) (floor : 10 ≤ b) :
    ∃ L : List (Triangle b), Rated C L P Q r := by
  obtain ⟨L,e,rates⟩ := calibrated_supply M h.r_small pairs (h.density M.hierarchy)
      scale wide h.bounds links mixed prec big floor
  have ap : 0 < a := Nat.lt_of_lt_of_le (by decide) scale.base
  exact ⟨L,h.rate_tasks M.hierarchy wide level ap e rates⟩

end BHPT.PathCase
