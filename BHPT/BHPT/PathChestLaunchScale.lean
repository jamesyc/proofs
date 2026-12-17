module
public import BHPT.PathChestLaunchInventory

@[expose] public section

/-! Numeric inequalities for the E launch. None refers to a D
realization, a post-D graph, or an unknown placement. In particular the
two tilt parameters range over the *calibrated* square, not the
much larger square of admissible probability tables. Ignoring the
small negative J0 shift there can consume the residual stock. -/
namespace BHPT.PathCase.StageG
open BHPT.AtomPrep BHPT.Coins BHPT.Nibble Engine EFlip Wire

structure EScale (b j q n m t : Nat) where
  initial : Rat
  d : Rat
  l : Rat
  h : Rat
  w : Rat
  oldErr : Rat
  α : Rat
  β : Rat
  ΔD : Rat
  Δ : Rat
  τ : Rat
  η : Rat
  z : Rat
  γ : Rat
  ε : Rat
  jerr : Rat
  long : Rat
  Q : GuestScale
  N : Nat
  K : Nat
  r : Nat
  U : Rat
  V : Rat
  clip : Rat
  scatter : Nat
  amplification : Rat

variable {b j q n m t : Nat}
def EScale.central (s : EScale b j q n m t) (f : Rat) :=
  Near (f*t) (5*(t:Rat)/4-((j:Rat)*q)/4) ((b:Rat)*s.z+s.γ/2+s.ε)

structure EScale.Permitted (s : EScale b j q n m t) : Prop where
  positive : 0<t
  d1 : s.d≤1
  z0 : 0≤s.z
  η0 : 0≤s.η
  rates : RateMargins (hostOrder b) s.initial s.d s.w s.l s.h s.oldErr s.α s.β s.ΔD s.Q
  tilt : (b:Rat)*s.z+s.γ/2+s.ε+((j:Rat)*q)/4≤(t:Rat)/50
  n0 : 0<s.N
  nu : (s.N:Rat)≤s.U
  nv : (s.N:Rat)≤s.V
  small : s.Q.window.anchors+s.Q.window.anchorErr≤s.U
  large : (t:Rat)≤s.V
  clip0 : 0<s.clip
  big : pressureCut s.K s.clip≤s.N
  many : 3*(7*t+3*(j*q)+11*n)+10≤s.N^s.K
  budget : s.clip*s.V+1≤(s.r:Rat)
  supply : (s.r:Rat)+s.clip*s.V<(t:Rat)/10
  room : Nonempty (SampleRoom (hostOrder b) m t s.scatter s.amplification s.τ s.Δ)
  floor : (((hostOrder b)^6:Nat):Rat)≤s.amplification*(s.l^6*(s.w^6*s.d^7))
  scatter0 : 1≤s.scatter
  slots : slotCost s.w s.d s.l s.h s.Q.cost (s.Q.touches s.d)≤1-s.τ
  physical : ∀ fm fp : Rat,s.central fm → s.central fp →
    ∀ k,let p := s.Q.window.price fm fp (s.clip*s.U) (s.clip*s.V) s.r k
        p.upper s.w s.d s.l s.h≤1-s.τ ∧ p.width s.w s.d s.l s.h≤s.η

theorem Orders.market_rates {c d k : Nat} (U : Orders c d k) (large : U.threshold≤b) :
    1<b ∧ ∀ a,0≤U.finalRates b a ∧ U.finalRates b a≤1 := by
  have t := U.slots large
  have u := U.menuLarge large
  unfold hostOrder at u
  have bound : U.slack b+2*U.pending b ≤ hostOrder b := by unfold hostOrder Orders.pending; omega
  have paid : U.pending b ≤ b := by unfold Orders.pending; omega
  refine ⟨by omega,?_⟩
  intro a
  cases a
  · exact ratio_one (by unfold hostOrder;omega) bound
  · exact ratio_one (by unfold hostOrder;omega) bound
  · exact ratio_one (by omega) paid

end BHPT.PathCase.StageG
