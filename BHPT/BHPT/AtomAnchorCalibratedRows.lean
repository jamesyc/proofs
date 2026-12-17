module
public import BHPT.AtomAnchorDyadicColors

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

def NativeAnchorPaint.withInverseDensities (P : NativeAnchorPaint v g c) : NativeAnchorPaint v g c :=
  { P with
    slotScale := fun i y => ((P.stock (guestSlotPort i y)).wanted P.slotColor)⁻¹
    directScale := fun e => ((P.stock (physicalPort e)).wanted P.directColor)⁻¹ }

private theorem inv_products (L : List α) (f : α→Rat) (pos : ∀ x∈L,0<f x) :
    (L.map (fun x => (f x)⁻¹)).prod*(L.map f).prod=1 := by
  induction L with
  | nil => simp only [List.map_nil,List.prod_nil,Rat.one_mul]
  | cons a L ih =>
    have k := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have d := Rat.inv_mul_cancel (f a) (Rat.ne_of_gt (pos a (by simp)))
    simp only [List.map_cons,List.prod_cons]
    grind

/-- With the exact dyadic vacancy calibrated as ideal, inverse
densities remove the expected colors from a literal legal row.
This applies both to a denominator and to an augmented weighted
predecessor row; the terms are still sampled jointly later. -/
theorem NativeAnchorPaint.calibrated_query_prediction (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (s : Rat)
    (z : Fin v) (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff b i D y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancy B n s u)
    (prot : ∀ u,(P.stock u).protMass=1-s)
    (slotPos : ∀ y,P.queryLegal W i D y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal W i D y=true→∀ x∈D,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor) :
    let J := P.withInverseDensities.queryForecast z W b i D M M0 room
    J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)=
      anchorSum (anchorNum (fun y => P.base y*b y) (P.queryLegal W i D))/(v:Rat) := by
  let Q := P.withInverseDensities
  let J := Q.queryForecast z W b i D M M0 room
  let val := fun u : NativePort v g×Fin c => expectation (fun _ => s) (allNativePorts v g)
    (nativeColorForecast B n u.1 (P.stock u.1) u.2)
  let t := fun u : NativePort v g×Fin c => (P.stock u.1).wanted u.2
  have vals (u) : val u=t u := prepared_color_raw_mean B n s u.1 (P.stock u.1) (prot u.1) (vac u.1) u.2
  change ((labelTuples v 1).map (fun L => if J.legal L then J.weight L*((J.tagsAt L).map val).prod else 0)).sum=_
  rw [label_tuples_one,List.map_map]
  unfold anchorSum
  rw [Rat.div_def,Rat.mul_comm _ ((v:Rat)⁻¹),←rat_sum_map_scale]
  congr 1
  apply List.map_congr_left
  intro y _
  change (if J.legal [y] then J.weight [y]*((J.tagsAt [y]).map val).prod else 0)=_
  have leg : J.legal [y]=P.queryLegal W i D y := rfl
  rw [leg]
  by_cases ok : P.queryLegal W i D y=true
  · rw [ite_eq_left ok,anchorNum,ite_eq_left ok]
    have mapped := Q.query_ports_exact z W b i D M M0 room y
    change J.tagsAt [y]=Q.queryPorts i D y at mapped
    rw [mapped,List.map_congr_left (fun u _ => vals u)]
    let rs := (P.stock (guestSlotPort i y)).wanted P.slotColor
    let re := fun x : Fin v => (P.stock (anchorDirectPort i x y)).wanted P.directColor
    have scales (x) (m : x∈D) :
        Q.queryScale x y=(re x)⁻¹ := by
      obtain ⟨ne,_⟩ := (NativeAnchorPaint.query_legal_parts ok).2.2 x m
      simp only [Q,re,NativeAnchorPaint.queryScale,dite_eq_left ne,anchorDirectPort,
        NativeAnchorPaint.withInverseDensities]
    have rights (x) (m : x∈D) : 0<re x := by
      obtain ⟨ne,_⟩ := (NativeAnchorPaint.query_legal_parts ok).2.2 x m
      simpa only [re,anchorDirectPort,dite_eq_left ne] using edgePos y ok x m ne
    have prod : (((Q.queryPorts i D y).map t).prod)=rs*(D.map re).prod := by
      simp only [NativeAnchorPaint.queryPorts,List.map_cons,List.map_map,Function.comp_def,List.prod_cons,
        Q,NativeAnchorPaint.withInverseDensities,t,rs,re]
    rw [prod]
    change (Q.queryCoeff b i D y)*(rs*(D.map re).prod)=((v:Rat)⁻¹*(P.base y*b y))
    unfold NativeAnchorPaint.queryCoeff
    rw [List.map_congr_left scales]
    change (P.base y*rs⁻¹*(D.map (fun x => (re x)⁻¹)).prod*b y)/(v:Rat)*(rs*(D.map re).prod)=_
    have s1 := Rat.inv_mul_cancel rs (Rat.ne_of_gt (slotPos y ok))
    have p1 := inv_products D re rights
    simp only [Rat.div_def]
    grind
  · rw [ite_eq_right ok,anchorNum,ite_eq_right ok,Rat.mul_zero]

end BHPT.AtomPrep.PinMerge
