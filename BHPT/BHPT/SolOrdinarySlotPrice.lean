module
public import BHPT.SolOrdinarySlotProbe
public import BHPT.SolMeasuredSurveyReceipt

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinColor PinMerge Binary TerminalMoments
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n)
    (P : BulkBoard R v c) (term : Fin c) (i : Fin g) (z : Fin v)
    (f : D.LeafID→Fin v→Rat) (cap : ∀ u y,Box (f u y) 1)
    (gate : Fin v→Rat)

noncomputable def weightedSlotSurvey : Survey D v where
  axis := .row i
  q := lane (D:=D) i f (adjacent (rawTerminalGraph P.paint P.status P.tape term) z)
  f := lane (D:=D) i f gate
  cap := lane_box i f _ z cap
  outside u _ m :=
    have n : D.treeOf u≠i := fun h => m ((Stripe.at_row i _).mpr h)
    ⟨lane_other (D:=D) _ _ _ _ _ n,lane_other (D:=D) _ _ _ _ _ n⟩

include cap in
theorem ideal_lane_parent_census (book : P.before=J.seat)
    (b : Fin v→Rat) (y : Fin v) :
    P.ideal i y (fun a x => J.route.atomPart R (lane (D:=D) i f b) a x y)=
      b y*((v:Rat)*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i) := by
  rw [←J.ideal_column_parentCensus P book (fun u=>f u y) (fun u=>cap u y) i y]
  unfold BulkBoard.ideal BulkBoard.total
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  unfold Routing.atomPart Routing.weight Routing.sent
  dsimp only
  split
  next h =>
    have eq := J.route.owner_guest (Classical.choose h)
    rw [Classical.choose_spec h] at eq
    change (D.job a).1=D.treeOf (Classical.choose h) at eq
    have hi : (D.job a).1=i := P.here ha
    have targ : D.treeOf (Classical.choose h)=i := eq.symm.trans hi
    simp only [lane,targ,ite_true,column,Rat.one_mul,Rat.mul_assoc]
  simp only [Rat.zero_mul,Rat.mul_zero]

private noncomputable abbrev slotProbe := J.ordinarySlotFork P.paint P.ink.ordinarySlot term i z f

private noncomputable def slotSigned (y : Fin v) :=
  (slotProbe J P term i z f).weight y *
      BulkGauge.active P.paint ((slotProbe J P term i z f).ports y) P.status P.tape

private noncomputable def slotClip : Rat := open Classical in
  ((List.finRange v).map fun y=>
    if (P.sparse.ground P.bank.roster P.reach).common i [y] then 0
    else slotSigned J P term i z f y).sum

theorem slot_signed_point
    (pos : ∀ y (h : y≠z),0<P.paint.density (physicalPort (Edge.ofDistinct y z h),term))
    (y : Fin v) :
    slotSigned J P term i z f y =
      (v:Rat)⁻¹*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i*
        slotFactor P.paint P.status P.tape P.ink.ordinarySlot i y*
        adjacent (rawTerminalGraph P.paint P.status P.tape term) z y := by
  by_cases ne : y≠z
  · let addr := (physicalPort (g:=g) (Edge.ofDistinct y z ne),term)
    let s := slotFactor P.paint P.status P.tape P.ink.ordinarySlot i y
    let h := BulkSlice.BulkPaintRead P.status P.tape P.paint addr
    let r := P.paint.density addr
    have hinv : r*r⁻¹=1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (pos y ne))
    have exactTerm : h=adjacent (rawTerminalGraph P.paint P.status P.tape term) z y := by
      have adj := raw_terminal_adj P.paint P.status P.tape term ne
      have swapped : (P.paint.color P.status P.tape addr.1=some term) ↔
          (rawTerminalGraph P.paint P.status P.tape term).Adj z y :=
        ⟨fun h=>(rawTerminalGraph P.paint P.status P.tape term).adj_symm (adj.mpr h),
          fun h=>adj.mp ((rawTerminalGraph P.paint P.status P.tape term).adj_symm h)⟩
      change indicator (decide (P.paint.color P.status P.tape addr.1=some term))=adjacent _ _ _
      by_cases a : P.paint.color P.status P.tape addr.1=some term
      · simp [indicator,a,adjacent,swapped.mp a]
      · have h : ¬(rawTerminalGraph P.paint P.status P.tape term).Adj z y := fun b => a (swapped.mpr b)
        simp only [indicator,decide_eq_true_eq,ite_eq_right a,adjacent,ite_eq_right h]
    rw [←exactTerm]
    unfold slotSigned slotProbe ordinarySlotFork
    dsimp only
    rw [dite_eq_left ne,dite_eq_left ne]
    change (v:Rat)⁻¹*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i*r*(s*(h/r*1))=_
    rw [Rat.mul_one,Rat.div_def]
    grind
  · have ez : y=z := Classical.byContradiction fun h => ne h
    subst y
    unfold slotSigned slotProbe ordinarySlotFork adjacent
    simp only [ne_eq,not_true_eq_false,dite_false,Rat.zero_mul,ite_eq_right
      (fun h : (rawTerminalGraph P.paint P.status P.tape term).Adj z z=>Graph.adj_ne h rfl),Rat.mul_zero]

theorem slot_forecast_exact (book : P.before=J.seat)
    (positive : ∀ y (h : y≠z),0<P.paint.density (physicalPort (Edge.ofDistinct y z h),term)) :
    (weightedSlotSurvey P term i z f cap gate).forecast P J.route =
      (v:Rat)*(v:Rat)*(((List.finRange v).map (slotSigned J P term i z f)).sum-
        slotClip J P term i z f) := by
  classical
  unfold Survey.forecast slotClip
  rw [←rat_sum_map_sub,←rat_sum_map_scale]
  simp only [weightedSlotSurvey,Stripe.sites,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  unfold Survey.live
  change P.slotPrice i y*P.ideal i y
      (fun a x=>J.route.atomPart R (lane (D:=D) i f
        (adjacent (rawTerminalGraph P.paint P.status P.tape term) z)) a x y)=_
  rw [J.ideal_lane_parent_census P i f cap book,
    slot_signed_point J P term i z f positive]
  unfold BulkBoard.slotPrice
  by_cases m : (P.sparse.ground P.bank.roster P.reach).common i [y]
  · rw [ite_eq_left m,ite_eq_left m]
    have h := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
    grind
  · rw [ite_eq_right m,ite_eq_right m,Rat.zero_mul,Rat.sub_self,Rat.mul_zero]

include cap in
theorem slot_clipping_bound (a : Rat) (a0 : 0<a)
    (lowN : ∀ y,a≤P.paint.density (guestSlotPort i y,P.ink.ordinarySlot))
    (lowT : ∀ y (h : y≠z),0<P.paint.density (physicalPort (Edge.ofDistinct y z h),term))
    (thin : P.Sparse) :
    Box (slotClip J P term i z f) ((P.radius:Rat)*((2*a⁻¹)*(v:Rat)⁻¹)) := by
  classical
  let Q := P.sparse.ground P.bank.roster P.reach
  let L := (List.finRange v).filter fun y => decide (¬Q.common i [y])
  have cnt : L.length≤P.radius := by
    apply Nat.le_trans (List.Nodup.length_le_of_subset ((List.nodup_finRange v).filter _) 
      (l₂:=Q.banned (.inr i)) (fun y m=>?_)) (P.ball thin (.inr i))
    have no : ¬Q.common i [y] := of_decide_eq_true (List.mem_filter.mp m).2
    exact Classical.byContradiction fun out =>
      no ⟨fun _ h => (List.mem_singleton.mp h).symm ▸ out,by simp⟩
  let X := slotProbe J P term i z f
  let k := (2*a⁻¹)*(v:Rat)⁻¹
  have k0 : 0≤k := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr a0)))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0)))
  have each (y : Fin v) (_ : y∈L) : Box (slotSigned J P term i z f y) k := by
    by_cases ne : y≠z
    · let aN := (guestSlotPort i y,P.ink.ordinarySlot)
      let aT := (physicalPort (g:=g) (Edge.ofDistinct y z ne),term)
      let h := BulkSlice.BulkPaintRead P.status P.tape P.paint aN
      let m := BulkSlice.BulkPaintRead P.status P.tape P.paint aT
      have hn : Box h 1 := by
        change Box (indicator (decide (P.paint.color P.status P.tape aN.1=some aN.2))) 1
        cases (decide (P.paint.color P.status P.tape aN.1=some aN.2)) <;> exact ⟨by decide,by decide⟩
      have hm : Box m 1 := by
        change Box (indicator (decide (P.paint.color P.status P.tape aT.1=some aT.2))) 1
        cases (decide (P.paint.color P.status P.tape aT.1=some aT.2)) <;> exact ⟨by decide,by decide⟩
      have b : Box (X.weight y*BulkGauge.gain P.paint (X.ports y)) k :=
        J.ordinary_slot_coeff P.paint P.ink.ordinarySlot term i z f a a0 lowN lowT cap y
      have hf := b.mul (hn.mul hm)
      rw [Rat.mul_one,Rat.mul_one] at hf
      have eq : X.weight y*BulkGauge.gain P.paint (X.ports y)*(h*m)=slotSigned J P term i z f y := by
        unfold slotSigned
        change X.weight y*BulkGauge.gain P.paint (X.ports y)*(h*m)=
          X.weight y*BulkGauge.active P.paint (X.ports y) P.status P.tape
        have e : X.ports y=[aN,aT] := dite_eq_left ne
        rw [e]
        change X.weight y*((P.paint.density aN)⁻¹*((P.paint.density aT)⁻¹*1))*(h*m)=
          X.weight y*((h/P.paint.density aN)*(m/P.paint.density aT*1))
        simp only [Rat.mul_one,Rat.div_def]
        grind
      rwa [eq] at hf
    · have ez : y=z := Classical.byContradiction fun h => ne h
      subst y
      rw [slot_signed_point J P term i z f lowT]
      unfold adjacent
      rw [ite_eq_right (fun h : (rawTerminalGraph P.paint P.status P.tape term).Adj z z=>Graph.adj_ne h rfl),Rat.mul_zero]
      exact ⟨by grind,k0⟩
  have h := sum_box L _ (fun _=>k) each
  rw [rat_sum_const] at h
  have e : (L.map (slotSigned J P term i z f)).sum=slotClip J P term i z f := by
    unfold L slotClip
    rw [sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro y _
    by_cases b : Q.common i [y] <;> simp [Q] at b ⊢ <;> simp [b]
  rw [e] at h
  exact h.weaken (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cnt) k0)

include cap in
include term z in
theorem slot_paper_census (book : P.before=J.seat) :
    J.atomGoal (lane (D:=D) i f gate)=
      ((List.finRange v).map fun y=> gate y*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i).sum := by
  let E := weightedSlotSurvey P term i z f cap gate
  have eq := (E.center (J:=J) P book)
  simp only [E,weightedSlotSurvey,Stripe.sites,List.map_map,Function.comp_def,Survey.mean] at eq
  change (v:Rat)*J.atomGoal (lane (D:=D) i f gate)=
    ((List.finRange v).map fun y=>P.ideal i y (fun j x=>J.route.atomPart R (lane (D:=D) i f gate) j x y)).sum at eq
  rw [List.map_congr_left (fun y _=>J.ideal_lane_parent_census P i f cap book gate y)] at eq
  have e (y : Fin v) : gate y*((v:Rat)*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i)=
      (v:Rat)*(gate y*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i) := by grind
  rw [List.map_congr_left (fun y _=>e y),rat_sum_map_scale] at eq
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_left (by rw [eq]; exact Rat.le_refl) (Rat.natCast_pos.mpr J.v0))
    (Rat.le_of_mul_le_mul_left (by rw [←eq]; exact Rat.le_refl) (Rat.natCast_pos.mpr J.v0))

include cap in
theorem slot_prediction_bias (book : P.before=J.seat)
    (d : Rat) (d0 : 0≤d)
    (thin : ∀ y (ne : y≠z),Box
      (P.paint.density (physicalPort (Edge.ofDistinct y z ne),term)-gate y) d)
    (diagonal : Box (gate z) 1) :
    Box (((List.finRange v).map (slotProbe J P term i z f).weight).sum-
      (v:Rat)⁻¹*J.atomGoal (lane (D:=D) i f gate)) (2*d+2*(v:Rat)⁻¹) := by
  classical
  rw [J.slot_paper_census P term i z f cap gate book,←rat_sum_map_scale,←rat_sum_map_sub]
  let X := slotProbe J P term i z f
  let k := (v:Rat)⁻¹
  have k0 := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr J.v0))
  have pointRow (y : Fin v) (_ : y∈List.finRange v) :
      Box (X.weight y-k*(gate y*J.parentCensus J.ordinaryOwner (fun u=>f u y) y i))
        (k*(2*d)+(if y=z then k*2 else 0)) := by
    let s := J.parentCensus J.ordinaryOwner (fun u=>f u y) y i
    have l := J.parent_census_cap J.ordinaryOwner (fun u=>f u y) (fun u=>cap u y) y i
    have kBox : Box k k := ⟨by grind,Rat.le_refl⟩
    by_cases ne : y≠z
    · change Box ((if h : y≠z then k*s*P.paint.density
        (physicalPort (Edge.ofDistinct y z h),term) else 0)-k*(gate y*s)) _
      rw [dite_eq_left ne,ite_eq_right ne,Rat.add_zero]
      rw [show k*s*P.paint.density (physicalPort (Edge.ofDistinct y z ne),term)-k*(gate y*s)=
        k*(s*(P.paint.density (physicalPort (Edge.ofDistinct y z ne),term)-gate y)) by grind]
      exact kBox.mul (l.mul (thin y ne))
    · have e : y=z := Classical.byContradiction fun h=>ne h
      subst y
      change Box ((if h : z≠z then _ else 0)-k*(gate z*J.parentCensus J.ordinaryOwner
        (fun u=>f u z) z i)) _
      rw [dite_eq_right (not_not_intro rfl),ite_eq_left rfl]
      have h := kBox.mul (diagonal.mul l)
      rw [Rat.one_mul] at h
      have nn := Rat.mul_nonneg k0 (Rat.mul_nonneg (by decide : (0:Rat)≤2) d0)
      exact ⟨by have p:=h.2;grind,by have q:=h.1;grind⟩
  have h := sum_box (List.finRange v) _ _ pointRow
  rw [rat_sum_map_add,rat_sum_const,List.length_finRange] at h
  have r : ((List.finRange v).map (fun y=>if y=z then k*2 else 0)).sum=k*2 := by
    exact Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange z) (fun _=>k*2)
  rw [r] at h
  have eq := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
  change (v:Rat)*k=1 at eq
  apply h.weaken
  rw [←Rat.mul_assoc,eq,Rat.one_mul,Rat.mul_comm k 2]
  exact Rat.le_refl

set_option maxHeartbeats 1000000 in
theorem slot_printed_row (book : P.before=J.seat)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P.paint k)→Bool)
    (st : P.status=BulkGauge.state P.paint d k ω)
    (a : Rat) (a0 : 0<a)
    (lowN : ∀ y,a≤P.paint.density (guestSlotPort i y,P.ink.ordinarySlot))
    (lowT : ∀ y (h : y≠z),0<P.paint.density (physicalPort (Edge.ofDistinct y z h),term))
    (bias : Rat) (bias0 : 0≤bias)
    (appr : ∀ y (ne : y≠z),Box (P.paint.density (physicalPort (Edge.ofDistinct y z ne),term)-gate y) bias)
    (diagonal : Box (gate z) 1) (thin : P.Sparse)
    (space : Rat) (space0 : 0≤space)
    (bound : ∀ y,Box ((slotProbe J P term i z f).weight y*
      BulkGauge.gain P.paint ((slotProbe J P term i z f).ports y)) space)
    (δ e : Rat)
    (obs : ((slotProbe J P term i z f).column P.paint space space0 bound).Read P.paint d k ω P.tape δ e) :
    let E := weightedSlotSurvey P term i z f cap gate
    let C := (slotProbe J P term i z f).column P.paint space space0 bound
    let clipped := (P.radius:Rat)*((2*a⁻¹)*(v:Rat)⁻¹)
    Box (E.forecast P J.route-E.paper P J.route)
      (((v:Rat)*(v:Rat))*(3*δ+C.cost P.paint*e+(2*bias+2*(v:Rat)⁻¹)+clipped)) := by
  intro E C clipped
  have h := obs
  unfold BulkColumn.Read at h
  rw [(slotProbe J P term i z f).score P.paint space space0 bound,←st] at h
  change Box (((List.finRange v).map (slotSigned J P term i z f)).sum-C.Estimate P.paint)
    (3*δ+C.cost P.paint*e) at h
  have lowN' (y) : 0<P.paint.density (guestSlotPort i y,P.ink.ordinarySlot) := by
    have l := lowN y
    grind
  have mean := (slotProbe J P term i z f).estimate P.paint space space0 bound
    (J.ordinary_slot_valid P.paint P.ink.ordinarySlot term i z f lowN' lowT)
  rw [show C.Estimate P.paint=_ from mean] at h
  have b0 := J.slot_prediction_bias P term i z f cap gate book bias bias0 appr diagonal
  change Box (((List.finRange v).map (slotProbe J P term i z f).weight).sum-
      (v:Rat)⁻¹*J.atomGoal E.f) (2*bias+2*(v:Rat)⁻¹) at b0
  have lost := J.slot_clipping_bound P term i z f cap a a0 lowN lowT thin
  change Box (slotClip J P term i z f) clipped at lost
  have ex : Box (((List.finRange v).map (slotSigned J P term i z f)).sum-
      slotClip J P term i z f-(v:Rat)⁻¹*J.atomGoal E.f)
    (3*δ+C.cost P.paint*e+(2*bias+2*(v:Rat)⁻¹)+clipped) :=
    ⟨by have l:=h.1;have b:=b0.1;have u:=lost.2;grind,
      by have l:=h.2;have b:=b0.2;have u:=lost.1;grind⟩
  let v2 := (v:Rat)*(v:Rat)
  have v2p : 0≤v2 := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have scaled := (Box.abs_self v2).mul ex
  rw [Rat.abs_of_nonneg v2p] at scaled
  rw [J.slot_forecast_exact P term i z f cap gate book lowT,
    show E.paper P J.route=(v:Rat)*J.atomGoal E.f from (E.center (J:=J) P book).symm]
  have inv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
  have reindex : v2*(((List.finRange v).map (slotSigned J P term i z f)).sum-
      slotClip J P term i z f-(v:Rat)⁻¹*J.atomGoal E.f)=
    (v:Rat)*(v:Rat)*(((List.finRange v).map (slotSigned J P term i z f)).sum-
      slotClip J P term i z f)-(v:Rat)*J.atomGoal E.f := by
    unfold v2
    grind
  rwa [reindex] at scaled

end BHPT.AtomPrep.AtomDecomposition.TipBook
