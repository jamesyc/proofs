module
public import BHPT.AtomAnchorQueryMenu

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

private theorem inverse_scaled_unit (a q w : Rat) (a0 : 0<a) (aw : a≤w)
    (qu : 0≤q ∧ q≤1) : 0≤w⁻¹*q ∧ w⁻¹*q≤a⁻¹ := by
  have w0 : 0<w := by grind
  have p0 := Rat.le_of_lt (Rat.inv_pos.mpr w0)
  have a' := Rat.le_of_lt (Rat.inv_pos.mpr a0)
  have up : w⁻¹≤a⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ w0
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt w0)]
    have t := Rat.mul_le_mul_of_nonneg_left aw a'
    rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt a0)] at t
  have b := Rat.mul_le_mul_of_nonneg_left qu.2 p0
  rw [Rat.mul_one] at b
  exact ⟨Rat.mul_nonneg p0 qu.1,Rat.le_trans b up⟩

theorem NativeAnchorPaint.inverse_tag_room (P : NativeAnchorPaint v g c)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (a C : Rat) (a0 : 0<a) (C1 : 1≤C) (cap : a⁻¹≤C)
    (base : ∀ y,0≤P.base y ∧ P.base y≤C)
    (slot : ∀ i y,P.staticSlot i y=true→a≤(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (link : ∀ e,P.staticEdge e=true→a≤(P.stock (physicalPort e)).wanted P.directColor) :
    (P.withInverseDensities.tags st σ).Bounded C := by
  refine ⟨C1,base,?_,?_⟩
  · intro i y
    cases h : P.staticSlot i y
    · simp only [NativeAnchorPaint.tags,NativeAnchorPaint.withInverseDensities,h,Bool.false_eq_true,ite_false]
      exact ⟨Rat.le_refl,by grind⟩
    · have t := inverse_scaled_unit a _ _ a0 (slot i y h)
        (finite_color_term_unit P.stock st (guestSlotPort i y,P.slotColor) σ)
      simpa only [NativeAnchorPaint.tags,NativeAnchorPaint.withInverseDensities,h,ite_true]
        using And.intro t.1 (Rat.le_trans t.2 cap)
  · intro x y
    by_cases ne : x≠y
    · let e := Edge.ofDistinct x y ne
      have eq : (P.withInverseDensities.tags st σ).direct x y=
          if P.staticEdge e then ((P.stock (physicalPort e)).wanted P.directColor)⁻¹*
            (colorTapeTag P.stock st (physicalPort e,P.directColor)).eval σ else 0 := by
        simp only [NativeAnchorPaint.tags,NativeAnchorPaint.withInverseDensities,dite_eq_left ne,e] <;> rfl
      rw [eq]
      cases h : P.staticEdge e
      · exact ⟨Rat.le_refl,by grind⟩
      · have t := inverse_scaled_unit a _ _ a0 (link e h)
          (finite_color_term_unit P.stock st (physicalPort e,P.directColor) σ)
        exact ⟨t.1,Rat.le_trans t.2 cap⟩
    · simp only [NativeAnchorPaint.tags,dite_eq_right ne]
      exact ⟨Rat.le_refl,by grind⟩

/-- Direct substitution of the exact prepared colors into the
denominator input; the error only has the sampled merge/color
error and explicit static/near masks. There is no guessed
calibrated ideal-mean hypothesis for this one-coordinate row. -/
theorem NativeAnchorPaint.prepared_denominator (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (s : Rat) (z : Fin v)
    (W : Fin v→Bool) (i : Fin g) (D : List (Fin v)) (C M δ : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff (fun _ => 1) i D y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancy B n s u)
    (prot : ∀ u,(P.stock u).protMass=1-s)
    (slotPos : ∀ y,P.queryLegal W i D y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal W i D y=true→∀ x∈D,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (bounded : (P.withInverseDensities.tags st σ).Bounded C) (two : D.length≤2)
    (baseNorm : anchorSum P.base=(v:Rat))
    (sample : let J := P.withInverseDensities.queryForecast z W (fun _ => 1) i D M M0 room
      Box (scoreOf (J.colorRows P.stock st) σ-
        J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)) δ) :
    Box (anchorSum ((P.withInverseDensities.tags st σ).raw i D)-(v:Rat))
      ((δ+(anchorReject (P.queryLegal W i D):Rat)*C/(v:Rat))*(v:Rat)+(anchorReject W:Rat)*C^4) := by
  let Q := P.withInverseDensities
  let J := Q.queryForecast z W (fun _ => 1) i D M M0 room
  let pred := J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)
  let E := (anchorReject (P.queryLegal W i D):Rat)*C/(v:Rat)
  have s' : Box (scoreOf (J.colorRows Q.stock st) σ-pred) δ := sample
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have e := P.calibrated_query_prediction B n s z W (fun _ => 1) i D M M0 room vac prot slotPos edgePos
  simp only [Rat.mul_one] at e
  have h : Box (pred-1) E := by
    change Box (J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)-1) _
    rw [e]
    exact norm_masked_anchor_mean P.base (P.queryLegal W i D) C v0 bounded.base baseNorm
  exact Q.query_denominator z W i D M M0 room st σ C pred δ E bounded two s' h

end BHPT.AtomPrep.PinMerge
