module
public import BHPT.AtomDecompADentry

@[expose] public section

/-! One price for every registered source. The comparison may vary
by occurrence or job; its receipt and the profile surcharge travel
together, so there is no uncharged post-selection change in measure. -/
namespace BHPT.AtomPrep.PinMerge.BulkReport
open Coins Nibble Binary BulkPattern AtomDecomposition
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g→Nat}
    {B : BulkBoard R v c} (T : BulkReport B i)
    (A : U.Scaffold v) {X : BulkHubOffer B.paint A.hub}
    (M : BulkSelection X)
    (hs : B.status=BulkGauge.state B.paint M.d M.k M.ω)
    (ht : B.tape=M.σ) (P δ e ε : Rat)

def Tested : Prop :=
  ∀ h j w,A.pinSite h j=⟨i,w⟩ →
    ∀ a∈D.atGuest i,w∈R.roster i .primary [] a → ∀ x,T.width a x≠0 →
      (T.item a x).live (R.ExceptionalPrimary a) → 0<(B.job a).fixed →
      (T.item a x).past (B.prior a) →
        (T.item a x).Revised B.supply B.bank.probability M h
          (Rat.le_trans (by decide) B.window.constant) B.rate P δ e ε

theorem prior_tests (q : T.Prototype A M P δ e ε) : T.Tested A M P δ e ε :=
  fun h j t id a m p x y f g k =>
    BulkDemand.Evidence.revised _ _ _ _ _ _ _ _ _ _ _ (q h j t id a m p x y f g k)

variable (p0 : 0≤P) (profile : ∀ h : A.HostHub,∀ u,Box (X.profile h.val.site u) P)
    (e0 : 0≤e) (eps : 0≤ε) (cost : D.Costed w N limit)
    (crop : D.Recrop U) (tests : T.Tested A M P δ e ε)

include p0 profile hs ht e0 eps cost crop tests in
theorem measured_test (h : A.HostHub) (j : Fin h.val.pins) (a)
    (id : A.pinSite h j=⟨i,a⟩) :
    Box (M.mean h (T.post a)) ((U.fixedTest i [] a:Rat)*ε) := by
  apply R.read_sitePost B.label B.slots B.edges M h cost crop i .primary [] T.payload a ε eps
  intro b m p x
  change Box (M.mean h (T.correction b x)) (((B.job b).siteWeight x:Rat)*ε)
  unfold correction
  rw [M.mean_scale]
  by_cases nil : T.width b x=0
  · rw [T.zero nil,Rat.zero_mul]
    have q := Rat.mul_nonneg (Rat.natCast_nonneg (a := (B.job b).siteWeight x)) eps
    exact ⟨by grind,q⟩
  have v := (T.item b x).signed_change B.supply B.bank.probability M h hs ht
    (Rat.le_trans (by decide) B.window.constant) B.rate P δ e ε p0 (profile h) e0 eps
    (B.prior b) (R.ExceptionalPrimary b) (tests h j a id b m p x nil)
  exact ((T.bounded b x).mul v).weaken (Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (T.small b x)) eps)

end BHPT.AtomPrep.PinMerge.BulkReport
