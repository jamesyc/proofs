module
public import BHPT.SmallCoreDiffuseRawScales

@[expose] public section

/-! VL §1–4 on original diffuse guests: the threshold is selected by
weight, not supplied, and the regular factor sits on exactly the residual
original tickets left after paying the whole internal clique. -/
namespace BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
open SafePairs BlockEligibility Chronology SiteInventory LoadCaps PaperPressure SampleFactorial.Tickets
open Weighted Weighted.Hybrid Weighted.Hybrid.TinyTape TinyMeans
open MaskCoins MaskCoins.Wide MaskCoins.GlobalPools MaskCoins.GlobalPools.CyclicCells MaskGram
open RegularGreedy
variable {F : Family b} {ρ z : Rat} {C : Prepared F (exactMean F) ρ} {T R d : Nat}
variable {n Q : Nat} {δ : Rat}

structure Homogeneous (F : Family b) (n T R : Nat) : Prop where
  lower : ∀ i,(n:Rat)/2≤((F i).size:Rat)
  upper : ∀ i,(F i).size≤2*n
  same : ∃ key,∀ i,sizeClass F (precision R) n i=key
  cores : ∀ i,(F i).coreCount≤T
  diffuse : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤precision R*(n:Rat)

/-- Test on original weights alone. No ownership, placement or ordering
choice enters the branch condition. -/
def LightThreshold (F : Family b) (n : Nat) : Prop :=
  ∀ k, ((1:Rat)/20*exactMean F)*(b:Rat)≤aboveTotal F k →
    (k:Rat)/exactMean F≤1/(n.log2:Rat)^3

/-- Both branches target exactly the same residual graph interface. -/
structure PaidBlock (F : Family b) (T R : Nat) (δ : Rat) where
  C : Prepared F (exactMean F) (precision R)
  threshold : ((1:Rat)/20*exactMean F)*(b:Rat)≤aboveTotal F C.threshold
  A : Plan C 21 T R
  E : Ledger F 3
  h : FullCore E.block
  paid : List (Copy h.frames × Fin b)
  internal : A.InternalPaid h paid
  degree : (residualGraph h.frames (paid.map Prod.fst)).DegreeBand
    (exactMean F) (δ*exactMean F)
  factor : (residualGraph h.frames (paid.map Prod.fst)).Reserve (reserveSize (exactMean F))

theorem raw_stock (p : BlockParameters b n Q T R δ) (G : Homogeneous F n T R) :
    (n:Rat)/2≤exactMean F ∧ 0<precision R*(n:Rat) ∧ BlockStock F (precision R) T R ∧
    ∃ C : Prepared F (exactMean F) (precision R),
      ((1:Rat)/20*exactMean F)*(b:Rat)≤aboveTotal F C.threshold := by
  obtain ⟨Tb,bc,_,_,n4⟩ := p.bounds
  have bp : 1000000≤b := by unfold ownerCutoff at bc;omega
  have b0 : 0<b := by omega
  have n4' := Rat.natCast_le_natCast.mpr n4
  rw [Rat.natCast_ofNat] at n4'
  have n0 : 0<(n:Rat) := by grind
  have mean := exactMean_ge F b0 _ G.lower
  have t0 : 0<exactMean F := by grind
  have a := precision_pos p.big
  have tiny : precision R≤(1:Rat)/400000 := Rat.le_trans p.small (by decide +kernel)
  have cost := Rat.mul_le_mul_of_nonneg_right tiny (Rat.le_of_lt n0)
  have Tn := Rat.le_trans (Rat.natCast_le_natCast.mpr Tb) p.short
  have width := Rat.mul_pos a n0
  obtain ⟨key,classify⟩ := G.same
  have classfit := size_near_exactMean F _ n b0 width key classify
  refine ⟨mean,width,⟨t0,a,p.small,bp,p.positive,by grind,p.big,?_,?_,G.cores,?_,?_⟩,?_⟩
  · intro i
    apply Rat.natCast_le_natCast.mp
    have g := G.lower i
    rw [Rat.natCast_ofNat]
    grind
  · intro i
    obtain ⟨lo,hi⟩ := classfit i
    grind
  · intro i u um
    have h := G.diffuse i u um
    have g := Rat.mul_le_mul_of_nonneg_left mean (Rat.le_of_lt a)
    grind
  · have h := p.short
    grind
  · refine prepare_threshold_of_size_class F n _ key n4 a tiny bc classify G.lower G.upper ?_ G.diffuse
    intro i
    have bound := Rat.natCast_le_natCast.mpr (G.cores i)
    grind

theorem paid_tiny (p : BlockParameters b n Q T R δ) (G : Homogeneous F n T R)
    (light : LightThreshold F n) : Nonempty (PaidBlock F T R δ) := by
  obtain ⟨mean,width,s,C,pass⟩ := raw_stock p G
  obtain ⟨key,classify⟩ := G.same
  obtain ⟨W,deg,⟨factor⟩⟩ := tiny_block_reserve s (p.numerics C (light _ pass))
    p.many width classify mean p.short Rat.le_refl Rat.le_refl p.scale p.budget
  exact ⟨⟨C,pass,W.plan,W.D.walk.realized W.word,W.h,W.paid,W.pay,deg,factor⟩⟩
/-- Reciprocal linear bound on the core count. The factor 22 converts the
physical block order to the smallest of the 21 cyclic cells. -/
def coreDen (Q R : Nat) : Nat := 22000*R^100*Q

def tinyDiffuseCutoff (Q R : Nat) : Nat := max (diffuseOrder Q R) (coreDen Q R)

theorem block_parameters (big : 1000000≤R) (groups : R≤Q)
    (scale : 300000*precision R≤δ) (budget : 125*δ≤sampleAlpha)
    (large : tinyDiffuseCutoff Q R≤n) :
    BlockParameters (evenBlock Q n) n Q (n/coreDen Q R) R δ := by
  have Q0 : 0<Q := by omega
  have c0 : 0<coreDen Q R := Nat.mul_pos (Nat.mul_pos (by decide)
    (Nat.pow_pos (by omega))) Q0
  have order := Nat.le_trans (Nat.le_max_left _ _) large
  have size := Nat.le_trans (Nat.le_max_right _ _) large
  let L := n/coreDen Q R
  have ok : coreDen Q R*L≤n := Nat.mul_div_le n _
  have fact : 11000*R^100*L*(2*Q)≤n := by
    rw [show 11000*R^100*L*(2*Q)=coreDen Q R*L by
      unfold coreDen
      rw [show 22000=11000*2 by decide]
      ac_rfl]
    exact ok
  have half := (Nat.le_div_iff_mul_le (show 0<2*Q by omega)).mpr fact
  refine ⟨big,groups,rfl,order,Nat.div_pos size c0,?_,scale,budget⟩
  rw [show 22000=2*11000 by decide,Nat.mul_assoc,Nat.mul_assoc]
  rw [Nat.mul_assoc] at half
  exact Nat.mul_le_mul_left 2 half

/-- Tiny branch of the diffuse block lemma from raw tree hypotheses.
A common cutoff works for every original block of the prescribed size. -/
theorem paid_tiny_even (big : 1000000≤R) (groups : R≤Q)
    (scale : 300000*precision R≤δ) (budget : 125*δ≤sampleAlpha)
    (large : tinyDiffuseCutoff Q R≤n)
    (F : Family (evenBlock Q n))
    (lower : ∀ i,(n:Rat)/2≤((F i).size:Rat)) (upper : ∀ i,(F i).size≤2*n)
    (same : ∃ key,∀ i,sizeClass F (precision R) n i=key)
    (cores : ∀ i,(F i).coreCount≤n/coreDen Q R)
    (diffuse : ∀ i u,u∈(F i).coreLabels→(tipCount (F i) u:Rat)≤precision R*(n:Rat))
    (light : LightThreshold F n) :
    Nonempty (PaidBlock F (n/coreDen Q R) R δ) :=
  paid_tiny (block_parameters big groups scale budget large)
    ⟨lower,upper,same,cores,diffuse⟩ light

end BHPT.SmallCore.DiffuseOwner.SampleSchedule.Plan
