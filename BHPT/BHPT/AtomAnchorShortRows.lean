module
public import BHPT.AtomAnchorShortQueries
public import BHPT.AtomAnchorPreparedRun

@[expose] public section

/-! A finite catalog of short, live queries supplies the actual
chronological placement rows. No hypothetical inverse-density
bound is imposed on an arbitrarily long or statically denied word. -/
namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}

def NativeAnchorPaint.unitInk (P : NativeAnchorPaint v g c) (W : Fin g→List (Fin v)→Fin v→Bool) :=
  P.shortInk W (fun _ _ _ => 1)

theorem NativeAnchorPaint.inverse_room {_P : NativeAnchorPaint v g c} {C a : Rat} {d : Rat}
    (a0 : 0<a) (le : a≤d) (cap : a⁻¹≤C) : Box d⁻¹ C := by
  have d0 : 0<d := by grind
  have aI := Rat.le_of_lt (Rat.inv_pos.mpr a0)
  have mono : d⁻¹≤a⁻¹ := by
    apply Rat.le_of_mul_le_mul_right _ d0
    rw [Rat.inv_mul_cancel d (Rat.ne_of_gt d0)]
    have h := Rat.mul_le_mul_of_nonneg_left le aI
    rwa [Rat.inv_mul_cancel a (Rat.ne_of_gt a0)] at h
  exact ⟨by have := Rat.le_of_lt (Rat.inv_pos.mpr d0); grind,Rat.le_trans mono cap⟩

theorem NativeAnchorPaint.unit_room (P : NativeAnchorPaint v g c) (W : Fin g→List (Fin v)→Fin v→Bool)
    (C a : Rat) (C1 : 1≤C) (a0 : 0<a) (cap : a⁻¹≤C)
    (v0 : 0<v) (base : ∀ y,Box (P.base y) C)
    (slot : ∀ i y,P.staticSlot i y=true→a≤(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (link : ∀ e,P.staticEdge e=true→a≤(P.stock (physicalPort e)).wanted P.directColor) :
    ∀ i D y,Box (P.withInverseDensities.queryCoeff (P.withInverseDensities.unitInk W i D) i D y)
      (C^5/(v:Rat)) := by
  let Q := P.withInverseDensities
  have C0 : 0≤C := by grind
  have B0 : 0≤C^5/(v:Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.pow_nonneg C0) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
  apply Q.short_ink_room W (fun _ _ _ => 1) _ B0
  intro i D y h live
  have edge (x : Fin v) (_m : x∈D) (yes : Q.queryEdge x y=true) : Box (Q.queryScale x y) C := by
    by_cases ne : x≠y
    · simp only [NativeAnchorPaint.queryEdge,dite_eq_left ne,Q,NativeAnchorPaint.withInverseDensities] at yes
      simp only [NativeAnchorPaint.queryScale,dite_eq_left ne,Q,NativeAnchorPaint.withInverseDensities]
      exact @NativeAnchorPaint.inverse_room v g c P C a _ a0 (link _ yes) cap
    · simp only [NativeAnchorPaint.queryEdge,dite_eq_right ne,Bool.false_eq_true] at yes
  have e := Q.legal_short_coeff (W i D) i D y (fun _ => 1) v0 live h C 1 C1 (base y)
    (fun yes => @NativeAnchorPaint.inverse_room v g c P C a _ a0 (slot _ _ yes) cap) edge
    ⟨by decide,Rat.le_refl⟩
  simpa only [Rat.mul_one] using e

theorem NativeAnchorPaint.prepared_short_denominator (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (s : Rat) (z : Fin v)
    (W : Fin g→List (Fin v)→Fin v→Bool) (i : Fin g) (L : List (Fin v)) (C M δ : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff (P.withInverseDensities.unitInk W i L) i L y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancy B n s u)
    (prot : ∀ u,(P.stock u).protMass=1-s)
    (slotPos : ∀ y,P.queryLegal (W i L) i L y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal (W i L) i L y=true→∀ x∈L,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (bounded : (P.withInverseDensities.tags st σ).Bounded C) (two : L.length≤2)
    (baseNorm : anchorSum P.base=(v:Rat))
    (sample : let J := P.withInverseDensities.queryForecast z (W i L) (P.withInverseDensities.unitInk W i L) i L M M0 room
      Box (scoreOf (J.colorRows P.stock st) σ-
        J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)) δ) :
    Box (anchorSum ((P.withInverseDensities.tags st σ).raw i L)-(v:Rat))
      ((δ+(anchorReject (P.queryLegal (W i L) i L):Rat)*C/(v:Rat))*(v:Rat)+(anchorReject (W i L):Rat)*C^4) := by
  let Q := P.withInverseDensities
  let J := Q.queryForecast z (W i L) (Q.unitInk W i L) i L M M0 room
  let pred := J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)
  let F := (Q.tags st σ).raw i L
  let N := (v:Rat)
  let E := (anchorReject (P.queryLegal (W i L) i L):Rat)*C/N
  have v0 : 0<v := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have N0 : 0<N := Rat.natCast_pos.mpr v0
  have l3 : L.length≤3 := by omega
  have r := P.short_predicted_mean W (fun _ _ _ => 1) z i L l3 M M0 room B n s vac prot slotPos edgePos
  simp only [Rat.mul_one] at r
  change pred=anchorSum (anchorNum P.base (P.queryLegal (W i L) i L))/N at r
  have mean : Box (pred-1) E := by
    rw [r]
    exact norm_masked_anchor_mean P.base (P.queryLegal (W i L) i L) C v0 bounded.base baseNorm
  have ss : Box (scoreOf (J.colorRows P.stock st) σ-pred) δ := sample
  have raw := Q.short_raw_score W (fun _ _ _ => 1) z i L l3 M M0 room st σ
  simp only [Rat.mul_one] at raw
  change scoreOf (J.colorRows P.stock st) σ=anchorSum (anchorNum F (W i L))/N at raw
  rw [raw] at ss
  have col := ss.add mean
  change Box (anchorSum (anchorNum F (W i L))/N-pred+(pred-1)) (δ+E) at col
  have con : anchorSum (anchorNum F (W i L))/N-pred+(pred-1)=anchorSum (anchorNum F (W i L))/N-1 := by grind
  rw [con] at col
  have scale := col.mul (show Box N N from ⟨by grind,Rat.le_refl⟩)
  have eq : (anchorSum (anchorNum F (W i L))/N-1)*N=anchorSum (anchorNum F (W i L))-N := by
    have h := Rat.div_mul_cancel (a := anchorSum (anchorNum F (W i L))) (Rat.ne_of_gt N0)
    grind
  rw [eq] at scale
  have other := anchor_reject_cost F (W i L) (C^4) ((Q.tags st σ).raw_interval bounded i L two)
  have spl := anchor_numerator_split F (W i L)
  change Box (anchorSum F-N) ((δ+E)*N+(anchorReject (W i L):Rat)*C^4)
  exact ⟨by have m := scale.1; have k := other.1; have l := other.2; grind,
    by have m := scale.2; have l := other.2; grind⟩

end BHPT.AtomPrep.PinMerge
