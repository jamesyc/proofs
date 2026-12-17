module
public import BHPT.AtomAnchorQuery

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

private theorem split_product (L : List α) (p q : α→Rat) :
    (L.map (fun x => p x*q x)).prod=(L.map p).prod*(L.map q).prod := by
  induction L with
  | nil => simp only [List.map_nil,List.prod_nil,Rat.one_mul]
  | cons a L ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    grind

private theorem rat_prod_append_one (L : List Rat) (s : Rat) : (L++[s]).prod=L.prod*s := by
  induction L with
  | nil => simp only [List.nil_append,List.prod_cons,List.prod_nil,Rat.one_mul,Rat.mul_one]
  | cons x L ih => rw [List.cons_append,List.prod_cons,List.prod_cons,ih,Rat.mul_assoc]

theorem AnchorTags.raw_add_direct (T : AnchorTags v g) (i : Fin g) (D : List (Fin v)) (x y : Fin v) :
    T.raw i (D++[x]) y=T.raw i D y*T.direct x y := by
  simp only [AnchorTags.raw,List.map_append,List.map_cons,List.map_nil,rat_prod_append_one,Rat.mul_assoc]

theorem NativeAnchorPaint.query_point_eval (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (M : Rat) (M0 : 0≤M) (room : ∀ y,Box (P.queryCoeff b i D y) M)
    (state : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool)
    (y : Fin v) (legal : P.queryLegal W i D y=true) :
    let J := P.queryForecast z W b i D M M0 room
    J.weight [y]*productValue ((J.tagsAt [y]).map (colorTapeTag P.stock state)) σ=
      ((P.tags state σ).raw i D y*b y)/(v:Rat) := by
  let T := P.tags state σ
  let s := (colorTapeTag P.stock state (guestSlotPort i y,P.slotColor)).eval σ
  let f (x : Fin v) := (colorTapeTag P.stock state (anchorDirectPort i x y,P.directColor)).eval σ
  have L := NativeAnchorPaint.query_legal_parts legal
  have sl : T.slot i y=P.slotScale i y*s := by
    simp only [T,NativeAnchorPaint.tags,L.2.1,ite_true,s]
  have edges (x : Fin v) (m : x∈D) : T.direct x y=P.queryScale x y*f x := by
    obtain ⟨ne,e⟩ := L.2.2 x m
    simp only [T,NativeAnchorPaint.tags,NativeAnchorPaint.queryScale,f,anchorDirectPort,dite_eq_left ne,e,ite_true]
  have dis : (D.map (fun x => T.direct x y)).prod=
      (D.map (fun x => P.queryScale x y)).prod*(D.map f).prod := by
    rw [List.map_congr_left edges,split_product]
  have eq : productValue
      (((P.queryForecast z W b i D M M0 room).tagsAt [y]).map (colorTapeTag P.stock state)) σ=
        s*(D.map f).prod := by
    simp only [AtomTupleForecast.tagsAt,NativeAnchorPaint.queryForecast,NativeAnchorPaint.queryTags,
      List.map_cons,List.map_map,Function.comp_def,productValue,List.prod_cons,anchorSlotQuery,
      anchorDirectQuery,anchorCoord,List.head?_cons,Option.getD_some,s,f]
  change (P.queryCoeff b i D y)*_=(T.raw i D y*b y)/(v:Rat)
  rw [eq,AnchorTags.raw,sl,dis]
  change (P.queryCoeff b i D y)*(s*(D.map f).prod)=
    (P.base y*(P.slotScale i y*s)*((D.map (fun x => P.queryScale x y)).prod*(D.map f).prod)*b y)/(v:Rat)
  simp only [NativeAnchorPaint.queryCoeff,Rat.div_def]
  grind

/-- Actual whole ranked one-coordinate score; weighted test with
the live painted tags, not a forecast merely equal in expectation. -/
theorem NativeAnchorPaint.query_score (P : NativeAnchorPaint v g c) (z : Fin v)
    (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (M : Rat) (M0 : 0≤M) (room : ∀ y,Box (P.queryCoeff b i D y) M)
    (state : NativePort v g→VacancyState) (σ : ColorAddress (NativePort v g) c→Bool) :
    let J := P.queryForecast z W b i D M M0 room
    scoreOf (J.colorRows P.stock state) σ=
      anchorSum (anchorNum (fun y => (P.tags state σ).raw i D y*b y) (P.queryLegal W i D))/(v:Rat) := by
  let J := P.queryForecast z W b i D M M0 room
  change scoreOf (J.cutFamily (colorTapeTag P.stock state) (finite_color_term_unit P.stock state)) σ=_
  rw [J.realized_score_mass]
  change ((labelTuples v 1).map (fun T => if J.legal T then
    J.weight T*productValue ((J.tagsAt T).map (colorTapeTag P.stock state)) σ else 0)).sum=_
  rw [label_tuples_one,List.map_map]
  unfold anchorSum
  rw [Rat.div_def,Rat.mul_comm _ ((v:Rat)⁻¹),←rat_sum_map_scale]
  congr 1
  apply List.map_congr_left
  intro y _
  change (if J.legal [y] then J.weight [y]*productValue ((J.tagsAt [y]).map (colorTapeTag P.stock state)) σ
     else 0)=_
  have leq : J.legal [y]=P.queryLegal W i D y := rfl
  rw [leq]
  by_cases leg : P.queryLegal W i D y=true
  · rw [ite_eq_left leg,anchorNum,ite_eq_left leg]
    simpa only [Rat.div_def,Rat.mul_comm _ ((v:Rat)⁻¹)] using P.query_point_eval z W b i D M M0 room state σ y leg
  · rw [ite_eq_right leg,anchorNum,ite_eq_right leg,Rat.mul_zero]

end BHPT.AtomPrep.PinMerge
