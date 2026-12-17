module
public import BHPT.SmallCoreDiffuseBothTypes

@[expose] public section

/-! Non-tiny threshold. Both types are controlled on the very same word;
its measured sample, owners and exceptional arcs are charged only once. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}
open Internal
variable {n Q : Nat} {δ : Rat}

theorem joint_capacity {t : Rat} (p : BlockParameters b n Q T R δ)
    (t0 : 0<t) (scale : 600000*precision R≤δ) (mean : (n:Rat)/2≤t) :
    precision R*(n:Rat)+(T:Rat)+(b:Rat)≤δ*t ∧
    totalError T R (precision R) t (26000*precision R*t)+
      adverse (precision R) t R+(b:Rat)≤δ*t := by
  have a := precision_pos p.big
  have room := Rat.mul_le_mul_of_nonneg_right scale (Rat.le_of_lt t0)
  have cheap := Rat.mul_le_mul_of_nonneg_right (outlier_tenth p.big) (Rat.le_of_lt t0)
  have ratio := Rat.mul_le_mul_of_nonneg_left mean (Rat.le_of_lt a)
  have cost := Rat.natCast_le_natCast.mpr p.bounds.1
  have pos := Rat.mul_pos a t0
  have block := p.short
  unfold totalError adverse
  simp only [outlierScale,Rat.div_def] at cheap ⊢
  grind

theorem BlockParameters.fine (p : BlockParameters b n Q T R δ) :
    Fine (precision R) b T R (maskDen R) :=
  ⟨Rat.le_refl,(maskDen_valid p.big).1,fun j => mask_room p.positive p.big (p.micro j),
    (maskDen_valid p.big).2,p.micro⟩

theorem Bench.settle {P : Prepared F (exactMean F) (precision R)} (W : Bench P T R (maskDen R))
    (off : W.tiny=false) (p : BlockParameters b n Q T R δ)
    (test : ∀ tag,(W.retag off tag).Test) (scale : 600000*precision R≤δ)
    (mean : (n:Rat)/2≤exactMean F) (w0 : 0<precision R*(n:Rat))
    (same : ∃ key,∀ i,sizeClass F (precision R) n i=key)
    (pass : ((1:Rat)/20*exactMean F)*(b:Rat)≤aboveTotal F P.threshold)
    (balanced : ∀ i j,PoolBound (ρ:=precision R) W.plan.pool i j (W.plan.goodList i))
    (inter : ∀ I : List (Fin b),I.length=Moments.rank ((P.threshold:Rat)/exactMean F)→I.Nodup→
      MaskCoins.Wide.commonCount I W.mask≤2*(b:Rat)*sigma^Moments.rank ((P.threshold:Rat)/exactMean F))
    (expand : ∀ I Y : List (Fin b),I.Nodup→Y.Nodup→I.length=Y.length→I.length≤b/2→
      (1:Rat)/5*expansionMass (precision R)*(I.length:Rat)≤
        (SampleFactorial.originalHits (W.plan.scaledReads W.stock.ρ0) W.st I
          (SampleFactorial.complementary Y)).sum) :
    Nonempty (PaidBlock F T R δ) := by
  obtain ⟨spread,band⟩ := W.both off p.fine test p.small
  obtain ⟨pt,post,full,users⟩ := W.finish
  let s := W.stock
  let h : FullCore (W.D.walk.realized W.word).block := ⟨s.sizes,full⟩
  have t0 := s.t0
  have τ0 : 0<(P.threshold:Rat)/exactMean F :=
    Rat.mul_pos (Rat.natCast_pos.mpr P.positive) (Rat.inv_pos.mpr t0)
  have tau : (P.threshold:Rat)/exactMean F≤(1:Rat)/1000 := by
    apply SafePairs.div_le_from_mul t0
    apply Rat.le_trans P.thresholdCap
    exact Rat.mul_le_mul_of_nonneg_right (by have a := s.ρfew;unfold sampleAlpha at a;grind)
      (Rat.le_of_lt t0)
  have micro := Nat.le_trans (p.micro 0) (cell_upper _ _)
  have upper := fun i => (s.near i).2
  obtain ⟨paid,pay⟩ := W.plan.compiled_nontiny_internal_payment W.ip h W.enough W.mask
    W.sample post t0 s.ρ0 (Rat.le_trans s.ρfew (by decide +kernel)) upper s.tip s.within
    s.big micro users τ0 tau (fun I nd len => inter I len nd) band
    (fun i j => (W.joint.1 j).2.2 i) expand
  have pp := Rat.le_of_lt s.ρ0
  have δ0 := Rat.le_trans (Rat.mul_nonneg (by decide +kernel) pp) scale
  have u0 := Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat)≤26000 by decide +kernel) pp)
    (Rat.le_of_lt t0)
  obtain ⟨width,capacity⟩ := joint_capacity p t0 scale mean
  obtain ⟨key,cl⟩ := same
  obtain ⟨deg,⟨factor⟩⟩ := W.plan.reserve_of_cell_spread W.ip pay W.sample post rfl rfl
    W.joint balanced W.enough (Rat.le_of_lt t0) pp p.many upper s.core s.tip W.initialBad
    n w0 key cl δ _ δ0 u0 p.budget width capacity spread
  exact ⟨⟨P,pass,W.plan,W.D.walk.realized W.word,h,paid,pay,deg,factor⟩⟩

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
