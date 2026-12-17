module
public import BHPT.OldGateLink
public import BHPT.AtomDecompAArate

@[expose] public section

/-! For a pin predecessor the entire signed direct row can be priced
by *one* test per active guest and destination. The coefficients
may depend on every colour, but not on the selected ordering. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot
variable {v g K c t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {L : Fin g→Nat} (base : U.Costed t v L) (dom : D.Recrop U) (X : U.Scaffold v)
    {B : BulkPaint v g c} {P : NativeAnchorPaint v g c} {ink : Fin c}
    {a C s u E δ e ε : Rat} (J : BulkSnapshot B P ink s C a)
    (cap : a≤1) {A : BulkHubOffer B X.hub} (M : BulkSelection A)
    (h : X.HostHub) (z : Fin v) (i : Fin g) (x : Fin (F i).order)
    (T : AnchorTags v g)

private theorem zero_fare {f : SourceFare F} (off : T.slot i z=0) :
    directFare D T z f i x=0 := by
  unfold directFare
  rw [Tariff.signed_at]
  simp only [baseFare,off,Rat.mul_zero,Rat.zero_mul,ite_self,rat_sum_const]

theorem mean_direct (f : SourceFare F) :
    M.mean h (directFareRead D T z f i x)=
      directFare D T z f i x*(M.mean h (fun y=>T.direct y z)-1) := by
  rw [show directFareRead D T z f i x=
      (fun y=>directFare D T z f i x*(T.direct y z-1)) from
      funext (fun _=>Rat.mul_comm _ _),
    M.mean_scale,M.mean_sub,M.mean_const]

variable {C' : Rat} (bound : ((aux P).tags (BulkGauge.state B M.d M.k M.ω) M.σ).Bounded C') (u0 : 0≤u) (E0 : 0≤E)
    (profile : ∀ h : X.HostHub,∀ y,Box (A.profile h.val.site y) E)
    (norm : ∀ h : X.HostHub,anchorSum (A.profile h.val.site)=(v:Rat)) (e0 : 0≤e)
    (ε0 : 0≤ε) (read : ∀ z,∀ h : X.HostHub,P.staticSlot h.val.guest z=true →
      J.tested cap z M h δ e ∧ J.fee cap z M h E δ e≤ε)

include base dom bound u0 E0 profile norm e0 ε0 read in
theorem mean_direct_pin {f : SourceFare F} (under : Under f (U.tariff []) u)
    (j : Fin h.val.pins) :
    Box (M.mean h (directFareRead D ((aux P).tags (BulkGauge.state B M.d M.k M.ω) M.σ) z f (X.pinSite h j).1 (X.pinSite h j).2))
      ((X.pinRow (U.tariff [.direct]) h j:Rat)*(u*C'*C')*ε) := by
  rw [mean_direct]
  have fit := direct_fare_box z base dom bound under u0 (X.pinSite h j).1 (X.pinSite h j).2
  cases ok : P.staticSlot h.val.guest z
  · have off : ((aux P).tags (BulkGauge.state B M.d M.k M.ω) M.σ).slot (X.pinSite h j).1 z=0 := by
      apply NativeAnchorPaint.slot_zero_fixed
      rw [X.hub_guest] at ok
      exact ok
    rw [zero_fare _ _ _ _ off,Rat.zero_mul]
    have p : 0≤(X.pinRow (U.tariff [.direct]) h j:Rat)*(u*C'*C')*ε := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.mul_nonneg (Rat.mul_nonneg u0 (show 0≤C' by have m := bound.one; grind))
        (show 0≤C' by have m := bound.one; grind))) ε0
    exact ⟨by grind, p⟩
  · have r := read z h ok
    exact fit.mul ((J.direct_average cap z M h E0 (profile h) (norm h) e0 r.1).weaken r.2)

private theorem mean_join (p q : Fin v→Rat) :
    M.mean h (fun y=>p y+q y)=M.mean h p+M.mean h q := by
  unfold BulkSelection.mean
  dsimp only
  rw [rat_sum_map_add,Rat.mul_add]

include base dom bound u0 E0 profile norm e0 ε0 read in
theorem bank_direct {f h' : SourceFare F}
    (under : Under f (U.tariff []) u) (other : Under h' (U.tariff []) u)
    (price : U.RowPrice (U.tariff [.direct]) v (v*v) 24 48)
    {r : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r) (b : Edge v) :
    Box (X.forecast (M.namedStock same)
      (pairRead D ((aux P).tags (BulkGauge.state B M.d M.k M.ω) M.σ) b f h'))
      ((48:Rat)*(2*(u*C'*C'*ε))) := by
  have c0 : 0≤C' := by have k := bound.one; grind
  have pos : 0≤2*(u*C'*C'*ε) :=
    Rat.mul_nonneg (by decide) (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg u0 c0) c0) ε0)
  apply X.bank_bias_capped M same _ price _ pos
  intro h j
  have p := mean_direct_pin base dom X J cap M h b.high bound u0 E0 profile norm e0 ε0 read under j
  have q := mean_direct_pin base dom X J cap M h b.low bound u0 E0 profile norm e0 ε0 read other j
  unfold pairRead
  rw [M.mean_scale,mean_join]
  have z := Rat.inv_pos.mpr (Rat.natCast_pos.mpr price.unit_pos)
  have s := (show Box (((v*v:Nat):Rat))⁻¹ (((v*v:Nat):Rat))⁻¹ from ⟨by grind,Rat.le_refl⟩).mul
    (p.add q)
  rw [Rat.div_def]
  exact s.weaken (by grind)

end BHPT.AtomPrep.AtomDecomposition.Scaffold
