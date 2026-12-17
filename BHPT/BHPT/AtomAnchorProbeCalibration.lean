module
public import BHPT.AtomAnchorRunFromTape

@[expose] public section

/-! Measured heterogeneous columns use the same four independently
addressed native ports as the actual predecessor row. The last
edge can use a different color; its own positive desired rate,
rather than the predecessor color's rate, cancels exactly. -/
namespace BHPT.AtomPrep.PinMerge

open Coins Nibble PinColor
variable {v g c : Nat}

def NativeAnchorPaint.clippedProbe (P : NativeAnchorPaint v g c) (W : Fin v→Bool)
    (b : Fin v→Rat) (i : Fin g) (L : List (Fin v)) (target : Fin v) (y : Fin v) : Rat :=
  if L.length≤2 ∧ P.queryLegal W i (L++[target]) y=true then b y else 0

private theorem probe_inv_products (L : List α) (f : α→Rat) (p : ∀ x∈L,0<f x) :
    (L.map (fun x => (f x)⁻¹)).prod*(L.map f).prod=1 := by
  induction L with
  | nil => simp only [List.map_nil,List.prod_nil,Rat.one_mul]
  | cons a L ih =>
    have k := ih (fun x hx => p x (List.mem_cons_of_mem _ hx))
    have d := Rat.inv_mul_cancel (f a) (Rat.ne_of_gt (p a List.mem_cons_self))
    simp only [List.map_cons,List.prod_cons]
    grind

private theorem probe_rat_append (L : List Rat) (s : Rat) : (L++[s]).prod=L.prod*s := by
  induction L with
  | nil => simp only [List.nil_append,List.prod_cons,List.prod_nil,Rat.one_mul,Rat.mul_one]
  | cons x L ih => rw [List.cons_append,List.prod_cons,List.prod_cons,ih,Rat.mul_assoc]

theorem NativeAnchorPaint.probe_clipped_room (P : NativeAnchorPaint v g c) (W : Fin v→Bool)
    (b : Fin v→Rat) (i : Fin g) (L : List (Fin v)) (target : Fin v) (color : Fin c)
    (C B M : Rat) (C1 : 1≤C) (M0 : 0≤M) (v0 : 0<v)
    (base : ∀ y,Box (P.base y) C)
    (slot : ∀ y,P.staticSlot i y=true→Box (P.slotScale i y) C)
    (edge : ∀ x∈L,∀ y,P.queryEdge x y=true→Box (P.queryScale x y) C)
    (probe : ∀ y,P.queryEdge target y=true→Box (P.probeScale color target y) C)
    (weight : ∀ y,Box (b y) B) (budget : C^5*(B*C)/(v:Rat)≤M) :
    ∀ y,Box (P.queryCoeff (fun u => P.clippedProbe W b i L target u*P.probeScale color target u) i L y) M := by
  intro y
  by_cases yes : L.length≤2 ∧ P.queryLegal W i (L++[target]) y=true
  · have split : P.queryLegal W i (L++[target]) y=(P.queryLegal W i L y && P.queryEdge target y) := by
      simp only [NativeAnchorPaint.queryLegal,List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_assoc]
    have legal := Bool.and_eq_true_iff.mp (split.symm.trans yes.2)
    have priced := P.legal_short_coeff W i L y (fun u => b u*P.probeScale color target u) v0 legal.1
      (by have := yes.1; omega) C (B*C) C1 (base y) (slot y)
      (fun x m => edge x m y) ((weight y).mul (probe y legal.2))
    simpa only [NativeAnchorPaint.queryCoeff,NativeAnchorPaint.clippedProbe,ite_eq_left yes] using priced.weaken budget
  · have eq : P.queryCoeff (fun u => P.clippedProbe W b i L target u*P.probeScale color target u) i L y=0 := by
      simp only [NativeAnchorPaint.queryCoeff,NativeAnchorPaint.clippedProbe,ite_eq_right yes,
        Rat.zero_mul,Rat.mul_zero,Rat.div_def]
    rw [eq]
    exact ⟨by grind,M0⟩

theorem NativeAnchorPaint.heterogeneous_mean (P : NativeAnchorPaint v g c)
    (B : NativeBank v g) (n : Nat) (s : Rat)
    (z target : Fin v) (color : Fin c) (W : Fin v→Bool) (b : Fin v→Rat) (i : Fin g)
    (L : List (Fin v)) (M : Rat) (M0 : 0≤M)
    (room : ∀ y,Box (P.withInverseDensities.queryCoeff
      (fun u => b u*P.withInverseDensities.probeScale color target u) i L y) M)
    (vac : ∀ u,(P.stock u).idealVacant=nativeDyadicVacancy B n s u)
    (prot : ∀ u,(P.stock u).protMass=1-s)
    (slotPos : ∀ y,P.queryLegal W i (L++[target]) y=true→0<(P.stock (guestSlotPort i y)).wanted P.slotColor)
    (edgePos : ∀ y,P.queryLegal W i (L++[target]) y=true→∀ x∈L,∀ e : x≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct x y e))).wanted P.directColor)
    (special : ∀ y,P.queryLegal W i (L++[target]) y=true→∀ e : target≠y,
      0<(P.stock (physicalPort (Edge.ofDistinct target y e))).wanted color) :
    let Q := P.withInverseDensities
    let J := Q.probeForecast z target color W b i L M M0 room
    J.predictedTaggedMass B n P.stock (allNativePorts v g) (fun _ => s)=
      anchorSum (anchorNum (fun y => P.base y*b y) (P.queryLegal W i (L++[target])))/(v:Rat) := by
  let Q := P.withInverseDensities
  let J := Q.probeForecast z target color W b i L M M0 room
  let val := fun u : NativePort v g×Fin c => expectation (fun _ => s) (allNativePorts v g)
    (nativeColorForecast B n u.1 (P.stock u.1) u.2)
  let t := fun u : NativePort v g×Fin c => (P.stock u.1).wanted u.2
  have vals (u) : val u=t u := prepared_color_raw_mean B n s u.1 (P.stock u.1) (prot u.1) (vac u.1) u.2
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
    let rs := (P.stock (guestSlotPort i y)).wanted P.slotColor
    let re := fun x : Fin v => (P.stock (anchorDirectPort i x y)).wanted P.directColor
    let rc := (P.stock (anchorDirectPort i target y)).wanted color
    have live := (NativeAnchorPaint.query_legal_parts ok).2.2
    have ne := (live target (List.mem_append_right _ (List.mem_singleton_self _))).choose
    have rn : 0<rc := by simpa only [rc,anchorDirectPort,dite_eq_left ne] using special y ok ne
    have scales (x) (m : x∈L) : Q.queryScale x y=(re x)⁻¹ := by
      obtain ⟨nz,_⟩ := live x (List.mem_append_left _ m)
      simp only [Q,re,NativeAnchorPaint.queryScale,dite_eq_left nz,anchorDirectPort,
        NativeAnchorPaint.withInverseDensities]
    have rights (x) (m : x∈L) : 0<re x := by
      obtain ⟨nz,_⟩ := live x (List.mem_append_left _ m)
      simpa only [re,anchorDirectPort,dite_eq_left nz] using edgePos y ok x m nz
    have prod : ((((Q.queryPorts i L y)++[(anchorDirectPort i target y,color)]).map t).prod)
        =rs*(L.map re).prod*rc := by
      simp only [List.map_append,List.map_cons,List.map_nil,
        NativeAnchorPaint.queryPorts,List.map_map,Function.comp_def,Q,NativeAnchorPaint.withInverseDensities,t,rs,re,rc]
      change (((rs::L.map re)++[rc]).prod)=rs*(L.map re).prod*rc
      rw [probe_rat_append,List.prod_cons]
    rw [prod]
    change (Q.queryCoeff (fun u => b u*Q.probeScale color target u) i L y)*(rs*(L.map re).prod*rc)=_
    unfold NativeAnchorPaint.queryCoeff
    rw [List.map_congr_left scales]
    have rc' : Q.probeScale color target y=rc⁻¹ := by
      simp only [Q,NativeAnchorPaint.probeScale,dite_eq_left ne,rc,anchorDirectPort,NativeAnchorPaint.withInverseDensities]
    change (Q.base y*Q.slotScale i y*(L.map (fun x => (re x)⁻¹)).prod*(b y*Q.probeScale color target y))/(v:Rat)*
      (rs*(L.map re).prod*rc)=_
    rw [rc']
    change (P.base y*rs⁻¹*(L.map (fun x => (re x)⁻¹)).prod*(b y*rc⁻¹))/(v:Rat)*(rs*(L.map re).prod*rc)=_
    have s1 := Rat.inv_mul_cancel rs (Rat.ne_of_gt (slotPos y ok))
    have p1 := probe_inv_products L re rights
    have c1 := Rat.inv_mul_cancel rc (Rat.ne_of_gt rn)
    simp only [Rat.div_def]
    grind
  · rw [ite_eq_right ok,anchorNum,ite_eq_right ok,Rat.mul_zero]

end BHPT.AtomPrep.PinMerge
