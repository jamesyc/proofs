module
public import BHPT.AtomBulkFinishShorePin
public import BHPT.AtomAnchorProbeMenu

@[expose] public section

/-! # Prediction in the unequal two-rate tape

The protection probabilities may differ on slots and physical pairs.
Below the level of the one-port identity we cancel only the actual
desired color probabilities.  This separates the ordinary spoke
prefix (same proof for homogeneous and extra-edge tests) from
the last, possibly different, color.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble PinColor
variable {v g c : Nat}

private theorem shoreInv (L : List α) (f : α→Rat) (pos : ∀ x∈L,0<f x) :
    (L.map (fun x => (f x)⁻¹)).prod*(L.map f).prod=1 := by
  induction L with
  | nil => simp only [List.map_nil,List.prod_nil,Rat.one_mul]
  | cons a L ih =>
    have k := ih (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have d := Rat.inv_mul_cancel (f a) (Rat.ne_of_gt (pos a (by simp)))
    simp only [List.map_cons,List.prod_cons]
    grind


private theorem spoke_cancel (P : NativeAnchorPaint v g c) (W : Fin v→Bool)
    (b : Fin v→Rat) (i : Fin g) (D : List (Fin v)) (y : Fin v)
    (ok : P.queryLegal W i D y=true)
    (hp : 0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (he : ∀ x∈D,∀ e : x≠y,0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor) :
    let Q := P.withInverseDensities
    let t := fun u : NativePort v g×Fin c => (P.stock u.1).wanted u.2
    Q.queryCoeff b i D y*((Q.queryPorts i D y).map t).prod=(v:Rat)⁻¹*(P.base y*b y) := by
  intro Q t
  let rs := (P.stock (guestSlotPort i y)).wanted P.slotColor
  let re := fun x : Fin v => (P.stock (anchorDirectPort i x y)).wanted P.directColor
  have scales (x) (m : x∈D) :
      Q.queryScale x y=(re x)⁻¹ := by
    obtain ⟨ne,_⟩ := (NativeAnchorPaint.query_legal_parts ok).2.2 x m
    simp only [Q,re,NativeAnchorPaint.queryScale,dite_eq_left ne,anchorDirectPort,
      NativeAnchorPaint.withInverseDensities]
  have rights (x) (m : x∈D) : 0<re x := by
    obtain ⟨ne,_⟩ := (NativeAnchorPaint.query_legal_parts ok).2.2 x m
    simpa only [re,anchorDirectPort,dite_eq_left ne] using he x m ne
  have prod : (((Q.queryPorts i D y).map t).prod)=rs*(D.map re).prod := by
    simp only [NativeAnchorPaint.queryPorts,List.map_cons,List.map_map,Function.comp_def,List.prod_cons,
      Q,NativeAnchorPaint.withInverseDensities,t,rs,re]
  rw [prod]
  change (Q.queryCoeff b i D y)*(rs*(D.map re).prod)=((v:Rat)⁻¹*(P.base y*b y))
  unfold NativeAnchorPaint.queryCoeff
  rw [List.map_congr_left scales]
  change (P.base y*rs⁻¹*(D.map (fun x => (re x)⁻¹)).prod*b y)/(v:Rat)*(rs*(D.map re).prod)=_
  have s1 := Rat.inv_mul_cancel rs (Rat.ne_of_gt (hp))
  have p1 := shoreInv D re rights
  simp only [Rat.div_def]
  grind

theorem NativeAnchorPaint.calibrated_query_prediction_shore (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (sA sB : Rat)
    (z : Fin v) (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g) (D : List (Fin v))
    (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff b i D y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancyShore B n sA sB u)
    (prot : ∀ u,(P.stock u).protMass=1-shoreKeep sA sB u)
    (slotPos : ∀ y,P.queryLegal W i D y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal W i D y=true→∀ x∈D,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor) :
    let J := P.withInverseDensities.queryForecast z W b i D M M0 room
    J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)=
      anchorSum (anchorNum (fun y => P.base y*b y) (P.queryLegal W i D))/(v:Rat) := by
  let Q := P.withInverseDensities
  let J := Q.queryForecast z W b i D M M0 room
  let val := fun u : NativePort v g×Fin c => expectation (shoreKeep sA sB) (allNativePorts v g)
    (nativeColorForecast B n u.1 (P.stock u.1) u.2)
  let t := fun u : NativePort v g×Fin c => (P.stock u.1).wanted u.2
  have vals (u) : val u=t u := prepared_color_raw_mean_shore B n sA sB u.1 (P.stock u.1) (prot u.1) (vac u.1) u.2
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
    exact spoke_cancel P W b i D y ok (slotPos y ok) (edgePos y ok)
  · rw [ite_eq_right ok,anchorNum,ite_eq_right ok,Rat.mul_zero]

theorem NativeAnchorPaint.short_predicted_mean_shore (P : NativeAnchorPaint v g c)
    (W : Fin g→List (Fin v)→Fin v→Bool) (b : Fin g→List (Fin v)→Fin v→Rat)
    (z : Fin v) (i : Fin g) (D : List (Fin v)) (len : D.length≤3) (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff (P.withInverseDensities.shortInk W b i D) i D y) M)
    (B : NativeBank v g) (n : Nat) (sA sB : Rat)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancyShore B n sA sB u)
    (prot : ∀ u,(P.stock u).protMass=1-shoreKeep sA sB u)
    (slotPos : ∀ y,P.queryLegal (W i D) i D y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal (W i D) i D y=true→∀ x∈D,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor) :
    let Q := P.withInverseDensities
    let J := Q.queryForecast z (W i D) (Q.shortInk W b i D) i D M M0 room
    J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)=
      anchorSum (anchorNum (fun y => P.base y*b i D y) (P.queryLegal (W i D) i D))/(v:Rat) := by
  change (P.withInverseDensities.queryForecast z (W i D) (P.withInverseDensities.shortInk W b i D) i D M M0 room).predictedTaggedMass
    B n P.stock (allNativePorts v g) (shoreKeep sA sB)=_
  have eq : anchorNum (fun y => P.base y*P.withInverseDensities.shortInk W b i D y) (P.queryLegal (W i D) i D)=
      anchorNum (fun y => P.base y*b i D y) (P.queryLegal (W i D) i D) := by
    funext y
    by_cases e : P.queryLegal (W i D) i D y=true
    · have use : D.length≤3 ∧ P.withInverseDensities.queryLegal (W i D) i D y=true := ⟨len,e⟩
      simp [anchorNum,e,NativeAnchorPaint.shortInk,use]
    · simp [anchorNum,e]
  rw [P.calibrated_query_prediction_shore B n sA sB z (W i D) (P.withInverseDensities.shortInk W b i D) i D M M0 room
    vac prot slotPos edgePos,eq]


private theorem shore_append (L : List Rat) (s : Rat) : (L++[s]).prod=L.prod*s := by
  induction L with
  | nil => simp only [List.nil_append,List.prod_cons,List.prod_nil,Rat.one_mul,Rat.mul_one]
  | cons x L ih => rw [List.cons_append,List.prod_cons,List.prod_cons,ih,Rat.mul_assoc]


theorem NativeAnchorPaint.heterogeneous_mean_shore (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (sA sB : Rat)
    (z target : Fin v) (color : Fin c) (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g)
    (L : List (Fin v)) (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff
      (fun u => b u*P.withInverseDensities.probeScale color target u) i L y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancyShore B n sA sB u)
    (prot : ∀ u,(P.stock u).protMass=1-shoreKeep sA sB u)
    (slotPos : ∀ y,P.queryLegal W i (L++[target]) y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal W i (L++[target]) y=true→∀ x∈L,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor)
    (special : ∀ y,P.queryLegal W i (L++[target]) y=true→∀ e : target≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct target y e))).wanted color) :
    let Q := P.withInverseDensities
    let J := Q.probeForecast z target color W b i L M M0 room
    J.predictedTaggedMass B n P.stock (allNativePorts v g) (shoreKeep sA sB)=
      anchorSum (anchorNum (fun y => P.base y*b y) (P.queryLegal W i (L++[target])))/(v:Rat) := by
  let Q := P.withInverseDensities
  let J := Q.probeForecast z target color W b i L M M0 room
  let val := fun u : NativePort v g×Fin c => expectation (shoreKeep sA sB) (allNativePorts v g)
    (nativeColorForecast B n u.1 (P.stock u.1) u.2)
  let t := fun u : NativePort v g×Fin c => (P.stock u.1).wanted u.2
  have vals (u) : val u=t u := prepared_color_raw_mean_shore B n sA sB u.1 (P.stock u.1) (prot u.1) (vac u.1) u.2
  change ((labelTuples v 1).map (fun A => if J.legal A then J.weight A*((J.tagsAt A).map val).prod else 0)).sum=_
  rw [label_tuples_one,List.map_map]
  unfold anchorSum
  rw [Rat.div_def,Rat.mul_comm _ ((v:Rat)⁻¹),←rat_sum_map_scale]
  congr 1
  apply List.map_congr_left
  intro y _
  change (if J.legal [y] then J.weight [y]*((J.tagsAt [y]).map val).prod else 0)=_
  have leg : J.legal [y]=P.queryLegal W i (L++[target]) y := rfl
  rw [leg]
  by_cases ok : P.queryLegal W i (L++[target]) y=true
  · rw [ite_eq_left ok,anchorNum,ite_eq_left ok]
    have ports : J.tagsAt [y]=Q.queryPorts i L y++[(anchorDirectPort i target y,color)] := by
      simp only [J,AtomTupleForecast.tagsAt,NativeAnchorPaint.probeForecast,NativeAnchorPaint.queryTags,
        NativeAnchorPaint.queryPorts,List.map_append,List.map_cons,List.map_nil,List.map_map,
        Function.comp_def,anchorSlotQuery,anchorDirectQuery,anchorCoord,List.head?_cons,Option.getD_some]
    rw [ports,List.map_congr_left (fun u _ => vals u)]
    let rc := (P.stock (anchorDirectPort i target y)).wanted color
    have live := (NativeAnchorPaint.query_legal_parts ok).2.2
    have ne := (live target (List.mem_append_right _ (List.mem_singleton_self _))).choose
    have rn : 0<rc := by simpa only [rc,anchorDirectPort,dite_eq_left ne] using special y ok ne
    have yes : P.queryLegal W i L y=true := by
      rw [P.probe_augmented_legal] at ok
      exact (Bool.and_eq_true_iff.mp ok).1
    rw [List.map_append,List.map_cons,List.map_nil,shore_append]
    have eq := spoke_cancel P W (fun u => b u*Q.probeScale color target u)
      i L y yes (slotPos y ok) (edgePos y ok)
    change Q.queryCoeff (fun u => b u*Q.probeScale color target u) i L y *
      (((Q.queryPorts i L y).map t).prod*rc)=_
    rw [←Rat.mul_assoc,eq]
    have rc' : Q.probeScale color target y=rc⁻¹ := by
      simp only [Q,NativeAnchorPaint.probeScale,dite_eq_left ne,rc,anchorDirectPort,NativeAnchorPaint.withInverseDensities]
    change (v:Rat)⁻¹*(P.base y*(b y*Q.probeScale color target y))*rc=(v:Rat)⁻¹*(P.base y*b y)
    rw [rc']
    have c1 := Rat.inv_mul_cancel rc (Rat.ne_of_gt rn)
    grind
  · rw [ite_eq_right ok,anchorNum,ite_eq_right ok,Rat.mul_zero]

end BHPT.AtomPrep.PinMerge
