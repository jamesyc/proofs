module
public import BHPT.AtomStockPaintP
public import BHPT.AtomBulkFinishTicket

@[expose] public section

/-! Literal P3 normal-buy headroom, including both protected and absent
colors: the count's opening indicator is at most one, not assumed one.
P's corrected normal mass reaches the same target with explicit slack. -/
namespace BHPT.AtomPrep.PinMerge.PColorTargets
open Coins Nibble PinColor
variable {v g : Nat} {B : NativeBank v g} {C : PColorScale} (T : PColorTargets B C)
    (n : Nat) (scale : B.scale=inflationPair C.physicalKeep C.slotKeep C.ζ)
    (st : BulkStatus v g) (σ : BulkTape v g 5)

private theorem color_price_budget {x a h L : Rat} (indicator : h≤1) (L0 : 0≤L) (x0 : 0≤x)
    (pos : 0<x+a) :
    (h/(x+a))*(L*x)≤L*(1-a/(x+a)) := by
  have r := Rat.inv_pos.mpr pos
  have cap := Rat.mul_le_mul_of_nonneg_right indicator (Rat.le_of_lt r)
  rw [Rat.one_mul] at cap
  have result := Rat.mul_le_mul_of_nonneg_right cap (Rat.mul_nonneg L0 x0)
  have id := Rat.mul_inv_cancel (x+a) (Rat.ne_of_gt pos)
  simp only [Rat.div_def]
  grind

theorem path_normal_physical_headroom (f : Edge v) :
    let x := T.remainder f.low f.high-C.path
    edgeFactor (T.bulkPaint n scale) st σ SColorScale.ink.ordinaryEdge f.low f.high*((v:Rat)^2*x)≤
      (v:Rat)^2*(1-C.slack/(x+C.slack)) := by
  let x := T.remainder f.low f.high-C.path
  have x0 : 0≤x := by
    unfold x
    have p := C.margin
    have q := (T.remainderRoom f.low f.high).1
    have d := C.δ0
    grind
  have half := Rat.mul_pos C.δ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<2))
  have pos : 0<x+C.slack := Rat.not_le.mp (fun h=>Rat.not_le.mpr half
    (Rat.le_trans (T.normal_edge_floor f.low f.high) h))
  change edgeFactor _ _ _ _ _ _ * ((v:Rat)^2*x)≤_
  rw [edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high,f.canonical_low_high,rawFactor,T.color_density,T.physical_colors]
  change (_/(x+C.slack))*((v:Rat)^2*x)≤_
  exact color_price_budget (finite_color_term_unit _ _ _ _).2 (Rat.pow_nonneg Rat.natCast_nonneg) x0 pos

theorem path_normal_site_headroom (i : Fin g) (y : Fin v) :
    let x := T.ordinary i y
    slotFactor (T.bulkPaint n scale) st σ SColorScale.ink.ordinarySlot i y*((v:Rat)*x)≤
      (v:Rat)*(1-(C.κ/20)/(x+C.κ/20)) := by
  let x := T.ordinary i y
  have x0 : 0≤x := T.ordinary_nonneg i y
  have a := Rat.mul_pos C.κ0 (Rat.inv_pos.mpr (by decide : (0:Rat)<20))
  have pos : 0<x+C.κ/20 := by simp only [Rat.div_def]; grind
  change slotFactor _ _ _ _ _ _ * ((v:Rat)*x)≤_
  rw [slotFactor,rawFactor,T.color_density,T.slot_colors]
  change (_/(x+C.κ/20))*((v:Rat)*x)≤_
  exact color_price_budget (finite_color_term_unit _ _ _ _).2 Rat.natCast_nonneg x0 pos

end BHPT.AtomPrep.PinMerge.PColorTargets
