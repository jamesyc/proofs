module
public import BHPT.AtomAnchorSpokeQueries

@[expose] public section

/-! For an emitted query only its legal words must pay a
coefficient. Long lists are never emitted and forbidden static
addresses are not charged an artificial inverse-density bound. -/
namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

def NativeAnchorPaint.shortInk (P : NativeAnchorPaint v g c) (W : Fin g→List (Fin v)→Fin v→Bool)
    (b : Fin g→List (Fin v)→Fin v→Rat)
    (i : Fin g) (D : List (Fin v)) (x : Fin v) : Rat :=
  if D.length≤3 ∧ P.queryLegal (W i D) i D x=true then b i D x else 0

theorem NativeAnchorPaint.short_ink_room (P : NativeAnchorPaint v g c)
    (W : Fin g→List (Fin v)→Fin v→Bool) (b : Fin g→List (Fin v)→Fin v→Rat) (M : Rat) (M0 : 0≤M)
    (room : ∀ i D x,D.length≤3→P.queryLegal (W i D) i D x=true→Box (P.queryCoeff (b i D) i D x) M) :
    ∀ i D x,Box (P.queryCoeff (P.shortInk W b i D) i D x) M := by
  intro i D x
  by_cases yes : D.length≤3 ∧ P.queryLegal (W i D) i D x=true
  · simpa only [NativeAnchorPaint.queryCoeff,NativeAnchorPaint.shortInk,ite_eq_left yes] using room i D x yes.1 yes.2
  · simp only [NativeAnchorPaint.queryCoeff,NativeAnchorPaint.shortInk,ite_eq_right yes,Rat.mul_zero,Rat.div_def,Rat.zero_mul]
    exact ⟨by grind,M0⟩

theorem NativeAnchorPaint.short_raw_score (P : NativeAnchorPaint v g c)
    (W : Fin g→List (Fin v)→Fin v→Bool) (b : Fin g→List (Fin v)→Fin v→Rat)
    (z : Fin v) (i : Fin g) (D : List (Fin v)) (len : D.length≤3) (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.queryCoeff (P.shortInk W b i D) i D y) M)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool) :
    let J := P.queryForecast z (W i D) (P.shortInk W b i D) i D M M0 room
    scoreOf (J.colorRows P.stock st) σ=
      anchorSum (anchorNum (fun y => (P.tags st σ).raw i D y*b i D y) (W i D))/(v:Rat) := by
  change scoreOf ((P.queryForecast z (W i D) (P.shortInk W b i D) i D M M0 room).colorRows P.stock st) σ=_
  have eq : anchorNum (fun y => (P.tags st σ).raw i D y*P.shortInk W b i D y) (W i D)=
      anchorNum (fun y => (P.tags st σ).raw i D y*b i D y) (W i D) := by
    funext y
    cases m : W i D y
    · simp [anchorNum,m]
    · cases legal : P.queryLegal (W i D) i D y
      · have zero := P.forbidden_query_zero st σ i D y (W i D) legal m
        simp [anchorNum,m,zero,Rat.zero_mul]
      · have ok : D.length≤3 ∧ P.queryLegal (W i D) i D y=true := ⟨len,legal⟩
        simp [anchorNum,m,NativeAnchorPaint.shortInk,ok]
  rw [P.query_raw_score z (W i D) (P.shortInk W b i D) i D M M0 room st σ,eq]

theorem NativeAnchorPaint.short_predicted_mean (P : NativeAnchorPaint v g c)
    (W : Fin g→List (Fin v)→Fin v→Bool) (b : Fin g→List (Fin v)→Fin v→Rat)
    (z : Fin v) (i : Fin g) (D : List (Fin v)) (len : D.length≤3) (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff (P.withInverseDensities.shortInk W b i D) i D y) M)
    (B : NativeBank v g) (n : Nat) (s : Rat)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancy B n s u)
    (prot : ∀ u,(P.stock u).protMass=1-s)
    (slotPos : ∀ y,P.queryLegal (W i D) i D y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal (W i D) i D y=true→∀ x∈D,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor) :
    let Q := P.withInverseDensities
    let J := Q.queryForecast z (W i D) (Q.shortInk W b i D) i D M M0 room
    J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)=
      anchorSum (anchorNum (fun y => P.base y*b i D y) (P.queryLegal (W i D) i D))/(v:Rat) := by
  change (P.withInverseDensities.queryForecast z (W i D) (P.withInverseDensities.shortInk W b i D) i D M M0 room).predictedTaggedMass
    B n P.stock (allNativePorts v g) (fun _ => s)=_
  have eq : anchorNum (fun y => P.base y*P.withInverseDensities.shortInk W b i D y) (P.queryLegal (W i D) i D)=
      anchorNum (fun y => P.base y*b i D y) (P.queryLegal (W i D) i D) := by
    funext y
    by_cases e : P.queryLegal (W i D) i D y=true
    · have use : D.length≤3 ∧ P.withInverseDensities.queryLegal (W i D) i D y=true := ⟨len,e⟩
      simp [anchorNum,e,NativeAnchorPaint.shortInk,use]
    · simp [anchorNum,e]
  rw [P.calibrated_query_prediction B n s z (W i D) (P.withInverseDensities.shortInk W b i D) i D M M0 room
    vac prot slotPos edgePos,eq]

private theorem power_base_raise {a : Rat} (a1 : 1≤a) {m n : Nat} (e : m≤n) : a^m≤a^n := by
  have a0 : 0≤a := by grind
  induction e with
  | refl => exact Rat.le_refl
  | @step n e ih =>
    have k : a^n≤a^(n+1) := by
      rw [Rat.pow_succ]
      simpa only [Rat.mul_one] using
        (Rat.mul_le_mul_of_nonneg_left a1 (Rat.pow_nonneg a0 : 0≤a^n))
    exact Rat.le_trans ih k

private theorem boxed_product {α : Type} (D : List α) (f : α→Rat) (C : Rat)
    (bounds : ∀ x∈D,Box (f x) C) : Box (D.map f).prod (C^D.length) := by
  induction D with
  | nil =>
    simp only [List.map_nil,List.prod_nil,List.length_nil,Rat.pow_zero]
    exact ⟨by decide,Rat.le_refl⟩
  | cons a D ih =>
    have e := (ih (fun x m => bounds x (List.mem_cons_of_mem _ m))).mul (bounds a List.mem_cons_self)
    simpa only [List.map_cons,List.prod_cons,List.length_cons,Rat.pow_succ,
      Rat.mul_comm (f a) (D.map f).prod] using e

/-- Quantitative row coefficient budget from only the legal
colors and the explicitly bounded number of predecessor tags. -/
theorem NativeAnchorPaint.legal_short_coeff (P : NativeAnchorPaint v g c) (W : Fin v→Bool)
    (i : Fin g) (D : List (Fin v)) (y : Fin v) (b : Fin v→Rat)
    (v0 : 0<v) (legal : P.queryLegal W i D y=true) (short : D.length≤3)
    (C B : Rat) (C1 : 1≤C)
    (base : Box (P.base y) C)
    (slot : P.staticSlot i y=true→Box (P.slotScale i y) C)
    (edge : ∀ x∈D, P.queryEdge x y=true→Box (P.queryScale x y) C)
    (weight : Box (b y) B) :
    Box (P.queryCoeff b i D y) (C^5*B/(v:Rat)) := by
  have q := NativeAnchorPaint.query_legal_parts legal
  have each (x) (m : x∈D) : Box (P.queryScale x y) C := by
    obtain ⟨ne,yes⟩ := q.2.2 x m
    exact edge x m (by simp only [NativeAnchorPaint.queryEdge,dite_eq_left ne,yes])
  have r := boxed_product D (fun x => P.queryScale x y) C each
  have r' : Box ((D.map fun x => P.queryScale x y).prod) (C^3) :=
    r.weaken (power_base_raise C1 short)
  have w := (((base.mul (slot q.2.1)).mul r').mul weight)
  have inv : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0))
  have h := w.mul (show Box (v:Rat)⁻¹ (v:Rat)⁻¹ from ⟨by grind,Rat.le_refl⟩)
  unfold NativeAnchorPaint.queryCoeff
  simp only [Rat.div_def,Rat.pow_succ,Rat.pow_zero,Rat.one_mul,←Rat.mul_assoc] at h ⊢
  exact h

end BHPT.AtomPrep.PinMerge
