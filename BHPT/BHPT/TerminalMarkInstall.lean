module
public import BHPT.TerminalMarkParentGoal
public import BHPT.AtomDecompBBbill

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.TipBook
open Coins Nibble PinMerge PinColor Binary TerminalMoments
variable {g v K n c : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {A : U.Scaffold v} (J : TipBook R A n) (P : BulkBoard R v c)

private def siteSelector (i : Fin g) (j : Fin g) : Rat := if i=j then 1 else 0

private def guestSurvey (i : Fin g) (y : Fin v) (f : D.LeafID→Rat) (cap : ∀ u,Box (f u) 1) :
    Survey D v where
  axis := .column y
  q := column (D:=D) y f (siteSelector i)
  f := column (D:=D) y f (siteSelector i)
  cap u x := by
    unfold column siteSelector
    split
    · split
      · simpa only [Rat.one_mul] using cap u
      · rw [Rat.zero_mul]; exact ⟨by decide,by decide⟩
    · exact ⟨by decide,by decide⟩
  outside _u x m :=
    have d : x≠y := fun h => m ((Stripe.at_column y _).mpr h)
    ⟨column_other (D:=D) _ _ _ _ _ d,column_other (D:=D) _ _ _ _ _ d⟩

theorem ideal_column_scale (f : D.LeafID→Rat) (b : Fin g→Rat) (i : Fin g) (y : Fin v) :
    P.ideal i y (fun a x => J.route.atomPart R (column (D:=D) y f b) a x y) =
      b i * P.ideal i y (fun a x => J.route.atomPart R (column (D:=D) y f (fun _ => 1)) a x y) := by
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
    have h' : (D.job a).1=i := (P.here ha)
    have e : D.treeOf (Classical.choose h)=i := eq.symm.trans h'
    rw [show column (D:=D) y f b (Classical.choose h) y=b i*f (Classical.choose h) by
      simp [column,e],
      show column (D:=D) y f (fun _ => 1) (Classical.choose h) y=f (Classical.choose h) by
      simp [column,Rat.one_mul],Rat.mul_assoc]
  simp only [Rat.zero_mul,Rat.mul_zero]

theorem ideal_column_parentCensus (book : P.before=J.seat)
    (f : D.LeafID→Rat) (cap : ∀ u,Box (f u) 1) (i : Fin g) (y : Fin v) :
    P.ideal i y (fun a x => J.route.atomPart R (column (D:=D) y f (fun _ => 1)) a x y) =
      (v:Rat)*J.parentCensus J.ordinaryOwner f y i := by
  have h := (guestSurvey i y f cap).center (J:=J) (P:=P) book
  simp only [guestSurvey,Stripe.sites,List.map_map,Function.comp_def,Survey.mean] at h
  change (v:Rat)*J.atomGoal (column (D:=D) y f (siteSelector i))=
    ((List.finRange g).map fun j => P.ideal j y (fun a x =>
      J.route.atomPart R (column (D:=D) y f (siteSelector i)) a x y)).sum at h
  rw [List.map_congr_left (fun j _ => J.ideal_column_scale P f (siteSelector i) j y)] at h
  have collapse (X : Fin g→Rat) :
      ((List.finRange g).map fun j => siteSelector i j*X j).sum=X i := by
    have e (j) : siteSelector i j*X j=(if j=i then X j else 0) := by
      by_cases j=i <;> simp_all [siteSelector,Eq.comm,Rat.one_mul,Rat.zero_mul]
    rw [List.map_congr_left (fun j _ => e j),
      Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange i) X]
  rw [collapse,←J.ordinary_column_eq_atomGoal,←J.parent_census_goal] at h
  have hb := collapse (J.parentCensus J.ordinaryOwner f y)
  have swap : (fun j => J.parentCensus J.ordinaryOwner f y j*siteSelector i j)=
      (fun j => siteSelector i j*J.parentCensus J.ordinaryOwner f y j) :=
    funext (fun _ => Rat.mul_comm _ _)
  rw [swap,hb] at h
  exact h.symm

/-- The marked trial is defined on the original owner rows and
reads the frozen original protection bit, not terminal color. -/
def protectedSurvey (k : BulkKeep v g) (y z : Fin v) (f : D.LeafID→Rat)
    (cap : ∀ u,Box (f u) 1) (ρ : Rat) : Survey D v where
  axis := .column y
  q := column (D:=D) y f (permitted (fun s => !(k (guestSlotPort s.1 s.2))) z)
  f := column (D:=D) y f (fun _ => ρ)
  cap := column_box y z f _ cap
  outside _u x m :=
    have d : x≠y := fun h => m ((Stripe.at_column y _).mpr h)
    ⟨column_other (D:=D) _ _ _ _ _ d,column_other (D:=D) _ _ _ _ _ d⟩

open scoped Classical in
/-- The true forecast is the measured slot census minus exactly the
signed marked terms discarded by the initialized board's common mask. -/
theorem protected_forecast_exact (book : P.before=J.seat)
    (k : BulkKeep v g) (y z : Fin v) (f : D.LeafID→Rat) (cap : ∀ u,Box (f u) 1) (ρ : Rat) :
    let E := protectedSurvey (D:=D) k y z f cap ρ
    E.forecast P J.route = ((List.finRange g).map fun i =>
      if (P.sparse.ground P.bank.roster P.reach).common i [y]
      then slotFactor P.paint P.status P.tape P.ink.ordinarySlot i y *
        (permitted (fun s => !(k (guestSlotPort s.1 s.2))) z i *
          ((v:Rat)*J.parentCensus J.ordinaryOwner f y i))
      else 0).sum := by
  intro E
  unfold Survey.forecast
  change ((Stripe.sites (.column y)).map fun s =>
    P.slotPrice s.1 s.2*P.ideal s.1 s.2 (fun a x =>
      J.route.atomPart R (column (D:=D) y f (permitted (fun s => !(k (guestSlotPort s.1 s.2))) z))
        a x s.2)).sum=_
  simp only [Stripe.sites,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [J.ideal_column_scale P,J.ideal_column_parentCensus P book f cap]
  unfold BulkBoard.slotPrice
  split
  · rfl
  · exact Rat.zero_mul _

open scoped Classical in
noncomputable def lostMarks (C : MarkedSlotColumn v g c) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P.paint k)→Bool) : Rat :=
  ((List.finRange g).map fun i =>
    if (P.sparse.ground P.bank.roster P.reach).common i [C.origin] then 0 else
      ((C.lateBase P.paint d k ω i).frozenMark (k (C.mark i))).eval P.tape).sum

open scoped Classical in
noncomputable def lostMarkCount (C : MarkedSlotColumn v g c) (k : BulkKeep v g) : Nat :=
  ((List.finRange g).filter fun i =>
    decide (¬(P.sparse.ground P.bank.roster P.reach).common i [C.origin]) && !(k (C.mark i))).length

theorem lost_marks_bound (C : MarkedSlotColumn v g c) (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize P.paint k)→Bool) :
    Box (lostMarks P C d k ω) ((lostMarkCount P C k:Rat)*C.cap) := by
  classical
  let L := (List.finRange g).filter fun i =>
    decide (¬(P.sparse.ground P.bank.roster P.reach).common i [C.origin]) && !(k (C.mark i))
  let W := fun i : Fin g => C.weight i*(BulkWire.late P.paint d k ω (C.color i)).eval P.tape
  have eq : lostMarks P C d k ω=(L.map W).sum := by
    unfold lostMarks L
    rw [sum_filter_as_ite]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change (if (P.sparse.ground P.bank.roster P.reach).common i [C.origin] then 0 else
      if k (C.mark i) then 0 else W i)=_
    by_cases a : (P.sparse.ground P.bank.roster P.reach).common i [C.origin] <;>
      cases k (C.mark i) <;> simp [a]
  have bd (i : Fin g) (_ : i∈L) : Box (W i) C.cap := by
    have h := BulkWire.late_unit P.paint d k ω (C.color i) P.tape
    have z : (-(1:Rat))≤0 := by decide
    have u : Box ((BulkWire.late P.paint d k ω (C.color i)).eval P.tape) 1 :=
      ⟨Rat.le_trans z h.1,h.2⟩
    simpa only [Rat.mul_one] using (C.bounded i).mul u
  have h := sum_box L W (fun _ => C.cap) bd
  rw [rat_sum_const,←eq] at h
  exact h

theorem protected_forecast_observed (book : P.before=J.seat)
    (k : BulkKeep v g) (d : Nat) (ω : PlanAddress (bulkPlanSize P.paint k)→Bool)
    (status : P.status=fun u => P.paint.bank.portState P.paint.rounds d k u ω)
    (y z : Fin v) (away : z≠y) (f : D.LeafID→Rat) (cap : ∀ u,Box (f u) 1) (ρ a : Rat) (a0 : 0<a)
    (floor : ∀ i,a≤(P.paint.stock (guestSlotPort i y)).wanted P.ink.ordinarySlot)
    (density : ∀ i,P.paint.density (guestSlotPort i y,P.ink.ordinarySlot)=
      (P.paint.stock (guestSlotPort i y)).wanted P.ink.ordinarySlot) :
    let E := protectedSurvey (D:=D) k y z f cap ρ
    let C := J.ordinaryMarkedColumn P.paint y z away P.ink.ordinarySlot f a a0 floor cap
    E.forecast P J.route =
      (v:Rat)*(v:Rat)*(scoreOf (C.late P.paint d k ω) P.tape-lostMarks P C d k ω) := by
  classical
  intro E C
  rw [J.protected_forecast_exact P book k y z f cap ρ]
  unfold scoreOf MarkedSlotColumn.late lostMarks
  rw [List.map_map,←rat_sum_map_sub,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let s := (P.paint.stock (guestSlotPort i y)).wanted P.ink.ordinarySlot
  let w := J.parentCensus J.ordinaryOwner f y i
  let raw := BulkSlice.BulkPaintRead P.status P.tape P.paint (guestSlotPort i y,P.ink.ordinarySlot)
  have obs : ((C.lateBase P.paint d k ω i).frozenMark (k (C.mark i))).eval P.tape=
      (if k (guestSlotPort i z) then 0 else w*s⁻¹*(v:Rat)⁻¹*raw) := by
    change (if k (guestSlotPort i z) then 0 else w*s⁻¹*(v:Rat)⁻¹*
      BulkSlice.BulkPaintRead (fun u => P.paint.bank.portState P.paint.rounds d k u ω)
        P.tape P.paint (guestSlotPort i y,P.ink.ordinarySlot))=_
    rw [←status]
  have slot : slotFactor P.paint P.status P.tape P.ink.ordinarySlot i y=raw*s⁻¹ := by
    unfold slotFactor rawFactor
    rw [density i]
    rfl
  simp only [Function.comp_def,obs,slot,show C.origin=y from rfl]
  by_cases ok : (P.sparse.ground P.bank.roster P.reach).common i [y]
  · rw [ite_eq_left ok,ite_eq_left ok,show ∀ x : Rat,x-0=x by intros; grind]
    unfold permitted
    have v := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr J.v0))
    cases h : k (guestSlotPort i z) <;> simp [h,Rat.mul_zero,Rat.zero_mul,Rat.one_mul] <;> grind
  · rw [ite_eq_right ok,ite_eq_right ok,Rat.sub_self,Rat.mul_zero]

/-- Installed ordinary parents on the actual paid matching.
The three public costs are separate: measured color census, exact
common-mask exclusions, and the existing native matching invoice.
No post-placement uniformity or independence is assumed here. -/
theorem paid_initialized_ordinary_marked
    {w : Nat} {L : Fin g→Nat} {η e ξ τ pay : Rat}
    (k : BulkKeep v g) (d : Nat) (ω : PlanAddress (bulkPlanSize P.paint k)→Bool)
    (status : P.status=fun u => P.paint.bank.portState P.paint.rounds d k u ω)
    (y z : Fin v) (away : z≠y) (f : D.LeafID→Rat) (cap : ∀ u,Box (f u) 1) (ρ a : Rat) (a0 : 0<a)
    (floor : ∀ i,a≤(P.paint.stock (guestSlotPort i y)).wanted P.ink.ordinarySlot)
    (density : ∀ i,P.paint.density (guestSlotPort i y,P.ink.ordinarySlot)=
      (P.paint.stock (guestSlotPort i y)).wanted P.ink.ordinarySlot)
    (book : P.before=J.seat) (early : P.Earlier) (cost : D.Costed w v L)
    (h : Recorded P) {tests : List (BulkWatch P.job)} (Q : P.Built P.noChanges k tests η) :
    let E := protectedSurvey (D:=D) k y z f cap ρ
    let C := J.ordinaryMarkedColumn P.paint y z away P.ink.ordinarySlot f a a0 floor cap
    E.watch P J.route∈tests →
    (∀ z∈E.axis.sites,(E.notice P J.route z).Banked e) →
    Box (scoreOf (C.late P.paint d k ω) P.tape-
      J.goal (column (D:=D) y (fun u => if J.ordinaryOwner u then f u else 0) (fun _ => ρ))/(v:Rat)) ξ →
    Box (lostMarks P C d k ω) τ →
    E.invoice P J.route e≤pay*(v:Rat)*(v:Rat) →
    Box (J.route.matched R h.installed Q.paid E.q-J.atomGoal E.f) ((η+ξ+τ+pay)*(v:Rat)) := by
  intro E C mem bank obs lost invoice
  have o := J.ordinary_column_eq_atomGoal f y (fun _ => ρ)
  change Box (scoreOf (C.late P.paint d k ω) P.tape-
    J.goal (column (D:=D) y (fun u => if J.ordinaryOwner u then f u else 0) (fun _ => ρ))/(v:Rat)) ξ at obs
  rw [o] at obs
  change Box (scoreOf (C.late P.paint d k ω) P.tape-J.atomGoal E.f/(v:Rat)) ξ at obs
  have loss : Box (scoreOf (C.late P.paint d k ω) P.tape-lostMarks P C d k ω-
      J.atomGoal E.f/(v:Rat)) (ξ+τ) :=
    ⟨by have a := obs.1;have b := lost.2;grind,by have a := obs.2;have b := lost.1;grind⟩
  let v2 := (v:Rat)*(v:Rat)
  have v0 := Rat.natCast_pos.mpr J.v0
  have v20 : 0≤v2 := Rat.le_of_lt (Rat.mul_pos v0 v0)
  have obs' := (show Box v2 v2 from ⟨by grind,Rat.le_refl⟩).mul loss
  have forecast := J.protected_forecast_observed P book k d ω status y z away f cap ρ a a0 floor density
  change E.forecast P J.route=v2*(scoreOf (C.late P.paint d k ω) P.tape-lostMarks P C d k ω) at forecast
  have paper : E.paper P J.route=(v:Rat)*J.atomGoal E.f := (E.center (J:=J) P book).symm
  have printed : Box (E.forecast P J.route-E.paper P J.route) (v2*(ξ+τ)) := by
    rw [forecast,paper]
    have scale : v2*(J.atomGoal E.f/(v:Rat))=(v:Rat)*J.atomGoal E.f := by
      have h := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt v0)
      unfold v2
      rw [Rat.div_def]
      grind
    have mulsub : ∀ x y z : Rat,x*(y-z)=x*y-x*z := by intros; grind
    simpa only [mulsub,scale] using obs' 
  have room : E.invoice P J.route e+v2*(ξ+τ)≤(ξ+τ+pay)*(v:Rat)*(v:Rat) := by
    unfold v2
    grind
  have within (i : Fin g) : (F i).order≤v := Nat.le_trans (J.size i) (by have s := J.order; omega)
  have read := E.terminal_price (J:=J) P book early cost within bank printed room
  have selected := h.captured (J.route) Q E mem
  rw [←E.receipt P J.route] at selected
  have both := selected.add read
  have collapse : J.route.matched R h.installed Q.paid E.q-P.scorePrice (E.actual P J.route)+
      (P.scorePrice (E.actual P J.route)-J.atomGoal E.f)=
      J.route.matched R h.installed Q.paid E.q-J.atomGoal E.f := by grind
  have bill : η+(ξ+τ+pay)=η+ξ+τ+pay := by grind
  rw [collapse,←Rat.add_mul,bill] at both
  exact both

end BHPT.AtomPrep.AtomDecomposition.TipBook
