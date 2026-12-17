module
public import BHPT.SolOrdinaryDirectionProbe

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinColor PinMerge Binary TerminalMoments
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    (P : BulkBoard R v c) (term : Fin c) (y z : Fin v)
    (f : D.LeafID→Rat) (f₁ : ∀ u,Box (f u) 1)
    (gate : Fin g→Rat)

noncomputable def directionSurvey : Survey D v where
  axis := .column y
  q := column (D:=D) y f (permitted (rawTerminalSlots P.paint P.status P.tape term) z)
  f := column (D:=D) y f gate
  cap := column_box y z f _ f₁
  outside _ x m :=
    have d : x≠y := fun h => m ((Stripe.at_column y _).mpr h)
    ⟨column_other (D:=D) _ _ _ _ _ d,column_other (D:=D) _ _ _ _ _ d⟩

private noncomputable abbrev prob := J.ordinaryDirectionFork P.paint P.ink.ordinarySlot term y z f

private noncomputable def signed i :=
    (prob J P term y z f).weight i *
      BulkGauge.active P.paint ((prob J P term y z f).ports i) P.status P.tape

private noncomputable def clipBill : Rat := open Classical in
  ((List.finRange g).map fun i=>
    if (P.sparse.ground P.bank.roster P.reach).common i [y] then 0
    else signed J P term y z f i).sum

theorem direction_signed_point
    (positive : ∀ i,0<P.paint.density (guestSlotPort i z,term)) (i : Fin g) :
    signed J P term y z f i =
      (v:Rat)⁻¹*J.parentCensus J.ordinaryOwner f y i*
        slotFactor P.paint P.status P.tape P.ink.ordinarySlot i y*
        permitted (rawTerminalSlots P.paint P.status P.tape term) z i := by
  have cancel := Rat.mul_inv_cancel (P.paint.density (guestSlotPort i z,term))
    (Rat.ne_of_gt (positive i))
  let r := P.paint.density (guestSlotPort i z,term)
  let s := slotFactor P.paint P.status P.tape P.ink.ordinarySlot i y
  let h := BulkSlice.BulkPaintRead P.status P.tape P.paint (guestSlotPort i z,term)
  have exactTerm : h=permitted (rawTerminalSlots P.paint P.status P.tape term) z i := by
    unfold h BulkSlice.BulkPaintRead permitted rawTerminalSlots colorTapeTag ColorStock.finiteTag BulkPaint.color
    simp only [indicator]
  rw [←exactTerm]
  change (v:Rat)⁻¹*J.parentCensus J.ordinaryOwner f y i*r*(s*(h/r*1))=_
  change r*r⁻¹=1 at cancel
  rw [Rat.mul_one,Rat.div_def]
  grind

theorem direction_forecast_exact (book : P.before=J.seat)
    (positive : ∀ i,0<P.paint.density (guestSlotPort i z,term)) :
    (directionSurvey P term y z f f₁ gate).forecast P J.route =
      (v:Rat)*(v:Rat)*(((List.finRange g).map (signed J P term y z f)).sum-
        clipBill J P term y z f) := by
  classical
  unfold Survey.forecast clipBill
  rw [←rat_sum_map_sub,←rat_sum_map_scale]
  simp only [directionSurvey,Stripe.sites,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  unfold Survey.live
  change P.slotPrice i y*P.ideal i y
      (fun a x=>J.route.atomPart R (column (D:=D) y f
        (permitted (rawTerminalSlots P.paint P.status P.tape term) z)) a x y)=_
  rw [J.ideal_column_scale P,J.ideal_column_parentCensus P book f f₁,
    direction_signed_point J P term y z f positive]
  unfold BulkBoard.slotPrice
  by_cases m : (P.sparse.ground P.bank.roster P.reach).common i [y]
  · rw [ite_eq_left m,ite_eq_left m]
    have h := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
    grind
  · rw [ite_eq_right m,ite_eq_right m,Rat.zero_mul,Rat.sub_self,Rat.mul_zero]

include f₁ in
theorem direction_clip_bound (a : Rat) (a0 : 0<a)
    (lowN : ∀ i,a≤P.paint.density (guestSlotPort i y,P.ink.ordinarySlot))
    (lowT : ∀ i,0<P.paint.density (guestSlotPort i z,term))
    (pal : P.sparse=A.scaffoldPalette) (roster : P.bank.roster=A.hub) :
    Box (clipBill J P term y z f)
      ((((A.bound.fixedDegree+1)^P.reach+A.columnCap:Nat):Rat)*((2*a⁻¹)*(v:Rat)⁻¹)) := by
  classical
  let Q := P.sparse.ground P.bank.roster P.reach
  let L := (List.finRange g).filter fun i => decide (¬Q.common i [y])
  have cnt : L.length≤(A.bound.fixedDegree+1)^P.reach+A.columnCap := by
    unfold L Q
    rw [pal,roster]
    exact A.scaffold_common_column P.reach y
  let X := prob J P term y z f
  let k := (2*a⁻¹)*(v:Rat)⁻¹
  have k0 : 0≤k := by
    exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr a0)))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0)))
  have each (i : Fin g) (_ : i∈L) : Box (signed J P term y z f i) k := by
    let aN := (guestSlotPort i y,P.ink.ordinarySlot)
    let aT := (guestSlotPort i z,term)
    let h := BulkSlice.BulkPaintRead P.status P.tape P.paint aN
    let m := BulkSlice.BulkPaintRead P.status P.tape P.paint aT
    have hn : Box h 1 := by
      change Box (indicator (decide (P.paint.color P.status P.tape aN.1=some aN.2))) 1
      cases (decide (P.paint.color P.status P.tape aN.1=some aN.2)) <;> exact ⟨by decide,by decide⟩
    have hm : Box m 1 := by
      change Box (indicator (decide (P.paint.color P.status P.tape aT.1=some aT.2))) 1
      cases (decide (P.paint.color P.status P.tape aT.1=some aT.2)) <;> exact ⟨by decide,by decide⟩
    have b : Box (X.weight i*BulkGauge.gain P.paint (X.ports i)) k :=
      J.ordinary_direction_coeff P.paint P.ink.ordinarySlot term y z f a a0 lowN lowT f₁ i
    have hf := b.mul (hn.mul hm)
    rw [Rat.mul_one,Rat.mul_one] at hf
    have eq : X.weight i*BulkGauge.gain P.paint (X.ports i)*(h*m)=signed J P term y z f i := by
      change X.weight i*((P.paint.density aN)⁻¹*((P.paint.density aT)⁻¹*1))*(h*m)=
        X.weight i*((h/P.paint.density aN)*(m/P.paint.density aT*1))
      simp only [Rat.mul_one,Rat.div_def]
      grind
    rwa [eq] at hf
  have h := sum_box L _ (fun _=>k) each
  rw [rat_sum_const] at h
  have e : (L.map (signed J P term y z f)).sum=clipBill J P term y z f := by
    unfold L clipBill
    rw [sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    by_cases m : Q.common i [y] <;> simp [Q] at m ⊢ <;> simp [m]
  rw [e] at h
  exact h.weaken (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cnt) k0)

set_option maxHeartbeats 600000 in
theorem direction_printed_column (book : P.before=J.seat)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P.paint k)→Bool)
    (st : P.status=BulkGauge.state P.paint d k ω)
    (a : Rat) (a0 : 0<a)
    (lowN : ∀ i,a≤P.paint.density (guestSlotPort i y,P.ink.ordinarySlot))
    (lowT : ∀ i,0<P.paint.density (guestSlotPort i z,term))
    (agree : ∀ i,P.paint.density (guestSlotPort i z,term)=gate i)
    (pal : P.sparse=A.scaffoldPalette) (roster : P.bank.roster=A.hub)
    (cap : Rat) (cap0 : 0≤cap)
    (bound : ∀ i,Box ((prob J P term y z f).weight i*
      BulkGauge.gain P.paint ((prob J P term y z f).ports i)) cap)
    (δ e : Rat)
    (obs : ((prob J P term y z f).column P.paint cap cap0 bound).Read P.paint d k ω P.tape δ e) :
    let E := directionSurvey P term y z f f₁ gate
    let C := (prob J P term y z f).column P.paint cap cap0 bound
    let fee := (((A.bound.fixedDegree+1)^P.reach+A.columnCap:Nat):Rat)*((2*a⁻¹)*(v:Rat)⁻¹)
    Box (E.forecast P J.route-E.paper P J.route)
      (((v:Rat)*(v:Rat))*(3*δ+C.cost P.paint*e+fee)) := by
  intro E C fee
  have positiveN (i) : 0<P.paint.density (guestSlotPort i y,P.ink.ordinarySlot) := by
    have h := lowN i
    grind
  have h := obs
  unfold BulkColumn.Read at h
  rw [(prob J P term y z f).score P.paint cap cap0 bound,
    (prob J P term y z f).estimate P.paint cap cap0 bound
      (J.ordinary_direction_valid P.paint P.ink.ordinarySlot term y z f positiveN lowT)] at h
  rw [←st] at h
  change Box (((List.finRange g).map (signed J P term y z f)).sum-
      ((List.finRange g).map ((prob J P term y z f).weight)).sum)
    (3*δ+C.cost P.paint*e) at h
  have weight : ((List.finRange g).map ((prob J P term y z f).weight)).sum=
      (v:Rat)⁻¹*J.atomGoal E.f := by
    change _=(v:Rat)⁻¹*J.atomGoal (column (D:=D) y f gate)
    rw [←J.ordinary_column_eq_atomGoal,←J.parent_census_goal,←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change (v:Rat)⁻¹*J.parentCensus J.ordinaryOwner f y i*P.paint.density
      (guestSlotPort i z,term)=(v:Rat)⁻¹*(J.parentCensus J.ordinaryOwner f y i*gate i)
    rw [agree,Rat.mul_assoc]
  rw [weight] at h
  have lost := J.direction_clip_bound P term y z f f₁ a a0 lowN lowT pal roster
  change Box (clipBill J P term y z f) fee at lost
  have ex : Box (((List.finRange g).map (signed J P term y z f)).sum-
      clipBill J P term y z f-(v:Rat)⁻¹*J.atomGoal E.f) (3*δ+C.cost P.paint*e+fee) :=
    ⟨by have l:=h.1;have b:=lost.2;grind,by have l:=h.2;have b:=lost.1;grind⟩
  let v2 := (v:Rat)*(v:Rat)
  have v2p : 0≤v2 := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have scaled := (Box.abs_self v2).mul ex
  rw [Rat.abs_of_nonneg v2p] at scaled
  rw [J.direction_forecast_exact P term y z f f₁ gate book lowT,
    show E.paper P J.route=(v:Rat)*J.atomGoal E.f from (E.center (J:=J) P book).symm]
  have inv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
  have reindex : v2*(((List.finRange g).map (signed J P term y z f)).sum-
      clipBill J P term y z f-(v:Rat)⁻¹*J.atomGoal E.f)=
    (v:Rat)*(v:Rat)*(((List.finRange g).map (signed J P term y z f)).sum-
      clipBill J P term y z f)-(v:Rat)*J.atomGoal E.f := by
    unfold v2
    grind
  rwa [reindex] at scaled

end BHPT.AtomPrep.AtomDecomposition.TipBook
