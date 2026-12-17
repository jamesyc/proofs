module
public import BHPT.SmallCoreExceptionalSpreadSample

@[expose] public section

namespace BHPT.SmallCore.ExceptionalSpread

/-- The .19 whole-cut expansion from the actual weighted sample
still yields p genuinely integral layers. The only altered constant
is alpha=.0019 instead of .002 in the paper reserve test. -/
theorem spread_reserve_relaxed (G : BipartiteCopies d d c) (d2 : 2≤d) (p : Nat)
    (bands : G.DegreeBand (100*(p:Rat)) ((p:Rat)/1000))
    (sample : G.BalancedExpansion ((19:Rat)/100*(p:Rat))) :
    Nonempty (G.Reserve p) := by
  have eb : (1/100000:Rat)*(100*(p:Rat))=(p:Rat)/1000 := by
    rw [←Rat.mul_assoc,show (1/100000:Rat)*100=1/1000 by decide +kernel]
    simp [Rat.mul_comm,Rat.div_def]
  have es : (19/10000:Rat)*(100*(p:Rat))=19/100*(p:Rat) := by
    rw [←Rat.mul_assoc,show (19/10000:Rat)*100=19/100 by decide +kernel]
  have t0 : 0≤100*(p:Rat) := Rat.mul_nonneg (by decide +kernel) Rat.natCast_nonneg
  have point : (p:Rat)≤(1/100:Rat)*(100*(p:Rat)) := by
    rw [←Rat.mul_assoc,show (1/100:Rat)*100=1 by decide +kernel,Rat.one_mul]
    exact Rat.le_refl
  exact G.paper_reserve d2 (100*(p:Rat)) (1/100000) (19/10000) (1/100) (1/1000) p t0
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) point
    (by decide +kernel) (by decide +kernel) (eb.symm ▸ bands) (es.symm ▸ sample)

end BHPT.SmallCore.ExceptionalSpread
