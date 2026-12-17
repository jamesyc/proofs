module
public import BHPT.PhysicalCompensatorPaid
public import BHPT.AtomBulkFinishHeard

@[expose] public section

/-! The very same short-register event controls denominators with a
third direct predecessor. A good window is identically open. Thus
there is no need to extrapolate the length-two raw interval bound. -/
namespace BHPT.AtomPrep.PinMerge.BulkSnapshot
open Coins Nibble Binary PinColor BulkPattern FamilyAnchorState NativeAnchorRun
variable {v g c K r : Nat} {P : NativeAnchorPaint v g c} {B : BulkPaint v g c}
    {s p α a C η δ e : Rat} {t : Fin c} {Q : Name v g→Name v g→Prop}
    {st : BulkStatus v g} {σ : BulkTape v g c} {J : List (BulkWriter v p)}
    {H : BulkSnapshot B P t s C a} {z : Fin v}
    (seen : H.Heard Q r z J K α δ e st σ)

def threeError (v : Nat) (C δ e : Rat) (j k : Nat) :=
  unitError C δ e+((j+3*k:Nat):Rat)*C/(v:Rat)

include seen in
theorem Heard.triple (i : Fin g) (D : Trace v) (three : D.length≤3)
    (good : FixedQueryGood Q r i D) (norm : anchorSum P.base=(v:Rat)) {j k : Nat}
    (slot : anchorReject (P.staticSlot i)≤j) (edge : ∀ x,anchorReject (P.queryEdge x)≤k) :
    Box (anchorSum (((aux P).tags st σ).raw i D)-(v:Rat))
      (threeError v C δ e j k*(v:Rat)) := by
  let W := fixedQueryWindow Q r
  let E := (aux P).unitInk W
  have room := H.rate.allowance Q r
  have lit := (aux P).query_mem z W E _ H.rate.budget0 room i D three
  let Y := (aux P).queryForecast z (W i D) (E i D) i D _ H.rate.budget0 (room i D)
  let pred := Y.predictedTaggedMass B.bank B.rounds P.stock (allNativePorts v g) (shoreKeep s H.slotKeep)
  let amt := ((aux P).tags st σ).raw i D
  have forecast := P.short_predicted_mean_shore W (fun _ _ _=>1) z i D three _ H.rate.budget0
    (room i D) B.bank B.rounds s H.slotKeep H.prepared H.prot
    (fun _ l=>H.fresh_pos l) (fun _ m _ l d=>H.direct_pos m l d)
  simp only [Rat.mul_one] at forecast
  change pred=anchorSum (anchorNum P.base (P.queryLegal (W i D) i D))/(v:Rat) at forecast
  have raw := (aux P).short_raw_score W (fun _ _ _=>1) z i D three _ H.rate.budget0 (room i D) st σ
  simp only [Rat.mul_one] at raw
  change scoreOf (Y.colorRows P.stock st) σ=anchorSum (anchorNum amt (W i D))/(v:Rat) at raw
  have win : anchorNum amt (W i D)=amt := funext (fun y=>ite_eq_left (good_fixed_window good y))
  have sample : Box (scoreOf (Y.colorRows P.stock st) σ-pred) (unitError C δ e) := seen.units _ lit
  rw [raw,win,forecast] at sample
  have forecastBound := norm_masked_anchor_mean P.base (P.queryLegal (W i D) i D)
    C H.rate.v0 (H.bounded st σ).base norm
  have h := sample.add forecastBound
  rw [show anchorSum amt/(v:Rat)-anchorSum (anchorNum P.base (P.queryLegal (W i D) i D))/(v:Rat)+
    (anchorSum (anchorNum P.base (P.queryLegal (W i D) i D))/(v:Rat)-1)=anchorSum amt/(v:Rat)-1 by grind] at h
  have v0 := Rat.natCast_pos.mpr H.rate.v0
  have scale := h.mul (show Box (v:Rat) (v:Rat) from ⟨by grind,Rat.le_refl⟩)
  rw [show (anchorSum amt/(v:Rat)-1)*(v:Rat)=anchorSum amt-(v:Rat) from by
    have h := Rat.div_mul_cancel (a:=anchorSum amt) (Rat.ne_of_gt v0)
    grind] at scale
  have cnt := P.static_reject_bound (W i D) i D j k slot (fun x _=>edge x)
  rw [show anchorReject (W i D)=0 from zero_window_loss good,Nat.zero_add] at cnt
  have dle := Nat.le_trans cnt (Nat.add_le_add_left (Nat.mul_le_mul_right k three) j)
  apply scale.weaken
  exact Rat.mul_le_mul_of_nonneg_right (rat_add_le Rat.le_refl
    (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr dle) H.rate.C0) (Rat.le_of_lt (Rat.inv_pos.mpr v0)))) Rat.natCast_nonneg

include seen in
theorem Heard.three_rows {K' : Nat} {F : Family g} {D : AtomDecomposition F K'}
    {R : D.Expansion} (G : BulkBoard R v c) {r' : Nat} (radius : r≤r')
    (roster : Q=G.geometry) (state : st=G.status) (tape : σ=G.tape)
    (norm : anchorSum P.base=(v:Rat)) {j k : Nat}
    (slot : ∀ i,anchorReject (P.staticSlot i)≤j)
    (edge : ∀ x,anchorReject (P.queryEdge x)≤k)
    (fee : threeError v C δ e j k≤η) :
    ThreeRows G P r' η := by
  subst Q st σ
  intro i L len good
  exact (seen.triple i L len ⟨good.1,fun x a y b ne h=>
      good.2 x a y b ne (radius_widen (Nat.mul_le_mul_left _ radius) h)⟩ norm (slot i) edge).weaken
        (Rat.mul_le_mul_of_nonneg_right fee Rat.natCast_nonneg)

end BHPT.AtomPrep.PinMerge.BulkSnapshot
