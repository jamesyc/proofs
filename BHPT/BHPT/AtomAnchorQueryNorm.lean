module
public import BHPT.AtomAnchorQueryGeometry

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

theorem NativeAnchorPaint.forbidden_query_zero (P : NativeAnchorPaint v g c)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (i : Fin g) (D : List (Fin v)) (y : Fin v) (W : Fin v→Bool)
    (exclude : P.queryLegal W i D y=false) (yes : W y=true) :
    (P.tags st σ).raw i D y=0 := by
  cases h : P.staticSlot i y
  · exact AnchorTags.raw_zero_slot _ i D y (P.slot_zero_fixed st σ i y h)
  · have bad : D.all (fun x => P.queryEdge x y)=false := by
      simpa only [NativeAnchorPaint.queryLegal,yes,h,Bool.true_and] using exclude
    classical
    have ex : ∃ x∈D,P.queryEdge x y=false := by
      by_cases e : ∃ x∈D,P.queryEdge x y=false
      · exact e
      · have b : D.all (fun x => P.queryEdge x y)=true := List.all_eq_true.mpr (fun x m => by
          cases e' : P.queryEdge x y
          · exact False.elim (e ⟨x,m,e'⟩)
          · rfl)
        exact False.elim (Bool.noConfusion (b.symm.trans bad))
    obtain ⟨x,m,no⟩ := ex
    apply AnchorTags.raw_zero_edge _ i D m
    by_cases neq : x≠y
    · exact P.edge_zero_fixed st σ x y neq (by simpa only [NativeAnchorPaint.queryEdge,dite_eq_left neq] using no)
    · simp only [NativeAnchorPaint.tags,dite_eq_right neq]

/-- A fixed occupied edge/slot contributes literal zero. Only
extra geometric truncation has any averaging cost. -/
theorem NativeAnchorPaint.query_mask_ignores_static (P : NativeAnchorPaint v g c)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (i : Fin g) (D : List (Fin v)) (W : Fin v→Bool) (b : Fin v→Rat) :
    anchorNum (fun y => (P.tags st σ).raw i D y*b y) (P.queryLegal W i D)=
      anchorNum (fun y => (P.tags st σ).raw i D y*b y) W := by
  funext y
  cases w : W y
  · have h : P.queryLegal W i D y=false := by simp [NativeAnchorPaint.queryLegal,w]
    simp only [anchorNum,w,h,Bool.false_eq_true,ite_false]
  · cases h : P.queryLegal W i D y
    · have zero := P.forbidden_query_zero st σ i D y W h w
      simp only [anchorNum,w,h,ite_true,Bool.false_eq_true,ite_false,zero,Rat.zero_mul]
    · simp only [anchorNum,w,h,ite_true]

theorem NativeAnchorPaint.query_raw_score (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (M : Rat) (M0 : 0≤M) (room : ∀ y,Box (P.queryCoeff b i D y) M)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool) :
    let J := P.queryForecast z W b i D M M0 room
    scoreOf (J.colorRows P.stock st) σ=
      anchorSum (anchorNum (fun y => (P.tags st σ).raw i D y*b y) W)/(v:Rat) := by
  change scoreOf ((P.queryForecast z W b i D M M0 room).colorRows P.stock st) σ=_
  rw [P.query_score z W b i D M M0 room st σ,P.query_mask_ignores_static st σ i D W b]

/-- Turn a measured colored row into the unrestricted denominator
bound of (A). Its explicit error pays the normalized calibrated
row error and the raw weight at omitted nearby labels. -/
theorem NativeAnchorPaint.query_denominator (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin v→Bool) (i : Fin g) (D : List (Fin v)) (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.queryCoeff (fun _ => 1) i D y) M)
    (st : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (C pred δ ε : Rat) (bounds : (P.tags st σ).Bounded C) (two : D.length≤2)
    (sample : Box (scoreOf ((P.queryForecast z W (fun _ => 1) i D M M0 room).colorRows P.stock st) σ-pred) δ)
    (mean : Box (pred-1) ε) :
    Box (anchorSum ((P.tags st σ).raw i D)-(v:Rat))
      ((δ+ε)*(v:Rat)+(anchorReject W:Rat)*C^4) := by
  let F := (P.tags st σ).raw i D
  let N := (v:Rat)
  have N0 : 0<N := Rat.natCast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt)
  rw [P.query_raw_score z W (fun _ => 1) i D M M0 room st σ] at sample
  simp only [Rat.mul_one] at sample
  have col := sample.add mean
  change Box (anchorSum (anchorNum F W)/N-pred+(pred-1)) (δ+ε) at col
  have con : anchorSum (anchorNum F W)/N-pred+(pred-1)=anchorSum (anchorNum F W)/N-1 := by grind
  rw [con] at col
  have scale := col.mul (show Box N N from ⟨by grind,Rat.le_refl⟩)
  have eq : (anchorSum (anchorNum F W)/N-1)*N=anchorSum (anchorNum F W)-N := by
    have h := Rat.div_mul_cancel (a := anchorSum (anchorNum F W)) (Rat.ne_of_gt N0)
    grind
  rw [eq] at scale
  have other := anchor_reject_cost F W (C^4) ((P.tags st σ).raw_interval bounds i D two)
  have spl := anchor_numerator_split F W
  change Box (anchorSum F-N) ((δ+ε)*N+(anchorReject W:Rat)*C^4)
  exact ⟨by have m := scale.1; have k := other.1; have l := other.2; grind,
    by have m := scale.2; have l := other.2; grind⟩

end BHPT.AtomPrep.PinMerge
