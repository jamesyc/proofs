module
public import BHPT.SmallCoreSelectedActualSingleton

@[expose] public section
namespace BHPT.SmallCore.Regular.Layout
open ExceptionalSelected

theorem light_market_cast {K μ ν : Nat} {α : Type} {Q : List α} {loads : α→Nat}
    (big : 1000000≤K) (split : 10000*K≤μ+ν ∧ μ+ν≤10009*K)
    (old : ∀ x∈Q, μ-10*K≤loads x ∧ loads x≤μ+22*K) :
    ∃ r : Nat,0<r ∧ r^100≤K ∧ K<(r+1)^100 ∧
    0≤1/(11000*(r:Rat)) ∧
    10000*(K:Rat)≤(μ:Rat)+(ν:Rat) ∧ (μ:Rat)+(ν:Rat)≤10009*(K:Rat) ∧
    (∀ x∈Q,(μ:Rat)-10*(K:Rat)≤(loads x:Rat)) ∧
    (∀ x∈Q,(loads x:Rat)≤(μ:Rat)+22*(K:Rat)) := by
  obtain ⟨r,lo,hi⟩ := hundredth_bracket K
  have pos : 0<r := by
    by_cases h : r=0
    · subst r; simp at hi;omega
    omega
  have scale : 0≤1/(11000*(r:Rat)) := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr pos)))
  refine ⟨r,pos,lo,hi,scale,?_,?_,?_,?_⟩
  · simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr split.1
  · simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr split.2
  · intro x xm
    apply (Rat.add_le_add_right (c:=10*(K:Rat))).mp
    rw [Rat.sub_eq_add_neg,Rat.add_assoc,Rat.neg_add_cancel,Rat.add_zero]
    have low := (old x xm).1
    simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr (show μ≤loads x+10*K by omega)
  intro x xm
  simpa only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr (old x xm).2
end BHPT.SmallCore.Regular.Layout
