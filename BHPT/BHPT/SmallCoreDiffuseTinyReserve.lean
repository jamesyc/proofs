module
public import BHPT.SmallCoreDiffuseLeastSpread

@[expose] public section

/-! The provisional-split branch at tiny ordinary threshold. This theorem
has no hypothesis on the disposition of any core or ticket, on a passing
mask, on trajectory weights, or on the leftover graph. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}
theorem tiny_capacity {δ t : Rat} {n : Nat}
    (t0 : 0<t) (ρ0 : 0<ρ) (small : ρ≤precision R) (big : 1000000≤R)
    (zsmall : z≤precision R) (scale : 300000*precision R≤δ)
    (mean : (n:Rat)/2≤t) (block : (b:Rat)≤ρ*(n:Rat)) (core : T≤b) :
    ρ*(n:Rat)+(T:Rat)+(b:Rat)≤δ*t ∧
    totalError T R ρ t (priceSpread R t z (13000*precision R*t))+
      adverse ρ t R+(b:Rat)≤δ*t := by
  have p := Rat.le_of_lt t0
  have room := Rat.mul_le_mul_of_nonneg_right scale p
  have cheap := Rat.mul_le_mul_of_nonneg_right (outlier_tenth big) p
  have ordinary := Rat.mul_le_mul_of_nonneg_right zsmall p
  have narrow := Rat.mul_le_mul_of_nonneg_right small p
  have ratio := Rat.mul_le_mul_of_nonneg_left mean (Rat.le_of_lt ρ0)
  have cost := Rat.natCast_le_natCast.mpr core
  have pos := Rat.mul_pos ρ0 t0
  unfold totalError priceSpread adverse
  simp only [outlierScale,Rat.div_def] at cheap ⊢
  grind

theorem tiny_block_reserve {n Q k N K : Nat} {key : Int} {δ : Rat}
    (s : BlockStock F ρ T R)
    (nums : TinyNumerics C T R d z n Q k N K)
    (many : 1≤(b:Rat)*ρ) (w0 : 0<ρ*(n:Rat)) (classify : ∀ i,sizeClass F ρ n i=key)
    (mean : (n:Rat)/2≤exactMean F) (block : (b:Rat)≤ρ*(n:Rat))
    (small : ρ≤precision R) (zsmall : z≤precision R)
    (scale : 300000*precision R≤δ) (budget : 125*δ≤sampleAlpha) :
    ∃ W : Accepted C T R d z,
      W.remaining.DegreeBand (exactMean F) (δ*exactMean F) ∧
      Nonempty (W.remaining.Reserve (reserveSize (exactMean F))) := by
  obtain ⟨W,test⟩ := accepted_suffix s nums
  have fine : Fine ρ b T R d := ⟨small,nums.d0,nums.room,nums.eps,nums.micro⟩
  have p0 := Rat.le_of_lt (precision_pos s.big)
  have δ0 := Rat.le_trans (Rat.mul_nonneg (by decide +kernel) p0) scale
  have v0 := Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat)≤13000 by decide +kernel) p0)
    (Rat.le_of_lt s.t0)
  have Tfit : T≤b := by
    have h : 0<R := by have hh := s.big; omega
    have m : 0<1000*R^100 := Nat.mul_pos (by decide) (Nat.pow_pos h)
    exact Nat.le_trans (Nat.le_mul_of_pos_left T m) (Nat.le_trans (nums.micro 0) (cell_upper _ _))
  obtain ⟨width,capacity⟩ :=
    tiny_capacity s.t0 s.ρ0 small s.big zsmall scale mean block Tfit
  exact ⟨W,W.reserve many w0 classify δ0 v0 (Rat.le_of_lt nums.z0) budget width capacity
    (W.other_spread fine test)⟩

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
