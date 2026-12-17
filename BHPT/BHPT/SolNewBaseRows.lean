module
public import BHPT.DirectBank
public import BHPT.SolEdgePinDebt

@[expose] public section

/-! Reindex the actual new-anchor primary fare before the paint
comparison. The only jobs in the bill have an actual new primary
source, whether or not the eventual host is used. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble Decomp FamilyAnchorState NativeAnchorRun
variable {v g K w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (R : D.Expansion) {L : Fin g→Nat} (cost : D.Costed w v L)

def NewPrimary (a : Fin D.jobs.length) : Prop :=
  ∃ x∈R.roster (D.job a).1 .primary [] a,x∈(D (D.job a).1).newOrder

theorem new_primary_has_port {a : Fin D.jobs.length} (m : R.NewPrimary a) :
    0<(D.job a).2.fixed.length := by
  obtain ⟨x,h,_⟩ := m
  rw [R.roster_here,R.primary_iff] at h
  obtain ⟨p,_⟩ := h
  omega

theorem new_primary_not_held (X : U.Scaffold v) (old : ∀ i,(D i).old=(U i).old)
    (sound : D.Sound) {a : Fin D.jobs.length} (m : R.NewPrimary a) :
    ¬ ∃ h,R.Held X a h := by
  rintro ⟨h,j,guest,port⟩
  obtain ⟨x,px,n⟩ := m
  have oldPin : (X.pinSite h j).2∈(U (X.pinSite h j).1).old := List.mem_append_right (U (X.pinSite h j).1).skeleton (X.pin_site_original h j)
  rw [←old] at oldPin
  generalize s : X.pinSite h j = site at guest port oldPin
  obtain ⟨i,q⟩ := site
  change i=_ at guest
  subst i
  rw [R.roster_here,R.primary_iff] at port px
  obtain ⟨_,rfl⟩ := port
  obtain ⟨_,rfl⟩ := px
  exact (sound _).new_not_old n oldPin

open scoped Classical in
private theorem roster_new_read (a : Fin D.jobs.length) (q : Rat) :
    ((R.roster (D.job a).1 .primary [] a).map
      fun x => if decide (x∈(D (D.job a).1).newOrder) then q else 0).sum =
      if R.NewPrimary a then q else 0 := by
  classical
  let U := R.roster (D.job a).1 .primary [] a
  have le : U.length≤1 := by
    rw [show U=R.port (D.job a).1 .primary a from R.roster_here ..]
    exact R.primary_small _ _
  unfold NewPrimary
  change (U.map _).sum=@ite Rat (∃ x∈U,x∈(D (D.job a).1).newOrder) (Classical.propDecidable _) q 0
  cases e : U with
  | nil => simp
  | cons x s =>
    have snil : s=[] := by
      rw [e,List.length_cons] at le
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst s
    simp only [List.map_cons,List.map_nil,List.sum_singleton,List.mem_singleton,
      exists_eq_left,decide_eq_true_eq]

open scoped Classical in
include cost in
theorem new_price_by_job (sound : D.Sound) (q : Fin D.jobs.length→Rat) (i : Fin g) :
    ((D i).newOrder.map fun x => BulkBoard.priceAt R q i x).sum =
      ((D.atGuest i).map fun a => if R.NewPrimary a then q a else 0).sum := by
  classical
  have b := R.post_mask cost i .primary [] (fun a _ => q a)
    (fun x => decide (x∈(D i).newOrder))
  have b' : (((D i).anchors.map (fun x => if decide (x∈(D i).newOrder)
      then R.post i .primary [] (fun a _ => q a) x else 0)).sum) =
      ((D i).newOrder.map fun x => BulkBoard.priceAt R q i x).sum := by
    rw [AnchorTopology.anchors,List.map_append,List.sum_append]
    have z : ((D i).old.map (fun x => if decide (x∈(D i).newOrder)
      then R.post i .primary [] (fun a _ => q a) x else 0))=(D i).old.map (fun _ => 0) := by
      apply List.map_congr_left
      intro x o
      have e : ¬ x∈(D i).newOrder := fun h => (sound i).new_not_old h o
      simp [e]
    rw [z,rat_sum_const,Rat.mul_zero,Rat.zero_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x m
    rw [ite_eq_left (decide_eq_true m)]
    rfl
  rw [←b',b]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a m
  have eq : (D.job a).1=i := (mem_vertices (P:=D.here i)).mp m
  subst i
  exact R.roster_new_read a (q a)

open scoped Classical in
noncomputable def newFirstLoad (S : SeatPlan R v) (base : Fin v→Rat) (z y : Fin v) (i : Fin g) : Rat :=
  ((D.atGuest i).map fun a => if R.NewPrimary a then
    base z*((v:Rat)*(S.law a).forward z y) else 0).sum

variable {c r : Nat} {home : List (HubPlacement v g)} (Q : BulkGround (rosterHome home) r)
    (P : BulkPaint v g c) (I : BulkInk c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (S : SeatPlan R v) (T : AnchorTags v g)

include cost in
theorem new_base_fare_jobs (sound : D.Sound) (y z : Fin v) :
    newBill D (baseFare T z (BulkBoard.preAnchorArrivalFare Q P I st σ S y z)) =
      ((List.finRange g).map fun i =>
        (T.slot i z*postedSlot P I.ordinarySlot Q st σ i y)*R.newFirstLoad S T.base z y i).sum := by
  classical
  unfold newBill newFirstLoad
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let f (x : Fin (F i).order) := BulkBoard.priceAt R (fun a => (v:Rat)*(S.law a).forward z y) i x
  let u := T.slot i z*postedSlot P I.ordinarySlot Q st σ i y
  have a : ((D i).newOrder.map (baseFare T z (BulkBoard.preAnchorArrivalFare Q P I st σ S y z) i)).sum =
      (u*T.base z)*((D i).newOrder.map f).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    unfold baseFare BulkBoard.preAnchorArrivalFare u f
    grind
  rw [a,R.new_price_by_job cost sound,←rat_sum_map_scale,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  split <;> grind

section Native
variable {n : Nat} (X : U.Scaffold v) (J : TipBook R X n)
    (old : ∀ i,(D i).old=(U i).old)

open scoped Classical in
noncomputable def newIdealLoad (S : SeatPlan R v) (z y : Fin v) (i : Fin g) : Rat :=
  ((D.atGuest i).map fun a => if R.NewPrimary a then (S.law a).joint (z,y) else 0).sum

include old in
theorem new_first_native_eq (T : AnchorTags v g) (base : T.base=(J.law none).first)
    (z y : Fin v) (i : Fin g) :
    R.newFirstLoad J.seat T.base z y i=R.newIdealLoad J.seat z y i := by
  classical
  unfold newFirstLoad newIdealLoad
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  split
  · rename_i m
    have none := R.none_type X (fun h p => R.new_primary_not_held X old J.sound m ⟨h,p⟩)
    have eq : (J.seat.law a).first=T.base := by
      change (J.law (R.pinType X a)).first=T.base
      rw [none,base]
    rw [←eq]
    unfold EdgeLaw.forward
    have n := Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr J.v0) ((J.seat.law a).first_pos z))
    rw [←Rat.mul_assoc,Rat.mul_comm ((J.seat.law a).first z),Rat.mul_comm,
      Rat.div_mul_cancel n]
  · rfl

open scoped Classical in
noncomputable def nonPinPrimary (S : SeatPlan R v) (X : U.Scaffold v) (z y : Fin v) : Rat :=
  ((List.finRange D.jobs.length).map fun a =>
    if 0<(D.job a).2.fixed.length then
      if ∃ h,R.Held X a h then 0 else (S.law a).joint (z,y)
    else 0).sum

include old in
theorem new_ideal_le_nonpin (z y : Fin v) :
    ((List.finRange g).map (R.newIdealLoad J.seat z y)).sum ≤
      R.nonPinPrimary J.seat X z y := by
  classical
  unfold newIdealLoad nonPinPrimary
  rw [BulkBoard.all_guests]
  apply rat_sum_map_le
  intro a _
  by_cases new : R.NewPrimary a
  · rw [ite_eq_left new,ite_eq_left (R.new_primary_has_port new),
      ite_eq_right (R.new_primary_not_held X old J.sound new)]
    exact Rat.le_refl
  · rw [ite_eq_right new]
    split <;> (try split)
    all_goals first | exact Rat.le_refl | exact (J.seat.law a).joint_nonneg _

theorem exact_pair_target_rejoin (S : SeatPlan R v) (f : Edge v) :
    S.pairTarget f = X.pinSlice S f.low f.high+X.pinSlice S f.high f.low+
      (R.nonPinPrimary S X f.low f.high+R.nonPinPrimary S X f.high f.low) := by
  classical
  rw [X.pin_slice_split S,nonPinPrimary,nonPinPrimary,←rat_sum_map_add]
  apply congrArg (fun t : Rat => X.pinSlice S f.low f.high+X.pinSlice S f.high f.low+t)
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  split <;> (try split) <;> simp [BulkBoard.joint,Rat.zero_add]

include cost old in
theorem native_new_weighted_rows (base : T.base=(J.law none).first) (y z : Fin v) :
    newBill D (baseFare T z (BulkBoard.preAnchorArrivalFare Q P I st σ J.seat y z)) =
      ((List.finRange g).map fun i =>
        (T.slot i z*postedSlot P I.ordinarySlot Q st σ i y)*R.newIdealLoad J.seat z y i).sum := by
  simp only [R.new_base_fare_jobs cost Q P I st σ J.seat T J.sound,
    R.new_first_native_eq X J old T base]

/-- Exact paint excess; signed, on the same tape, with masked rows still
included (a masked row contributes minus its entire ideal mass). -/
noncomputable def newSlotExcess (S : SeatPlan R v) (y z : Fin v) : Rat :=
  ((List.finRange g).map fun i =>
    ((T.slot i z*postedSlot P I.ordinarySlot Q st σ i y)-1)*R.newIdealLoad S z y i).sum

include cost old in
theorem native_new_le_nonpin_with_excess (base : T.base=(J.law none).first) (y z : Fin v) :
    newBill D (baseFare T z (BulkBoard.preAnchorArrivalFare Q P I st σ J.seat y z)) ≤
      R.nonPinPrimary J.seat X z y+R.newSlotExcess Q P I st σ T J.seat y z := by
  rw [R.native_new_weighted_rows cost Q P I st σ T X J old base y z]
  have a := R.new_ideal_le_nonpin X J old z y
  have eq :
    ((List.finRange g).map fun i =>
        (T.slot i z*postedSlot P I.ordinarySlot Q st σ i y)*R.newIdealLoad J.seat z y i).sum =
      ((List.finRange g).map (R.newIdealLoad J.seat z y)).sum +
      R.newSlotExcess Q P I st σ T J.seat y z := by
    rw [newSlotExcess,←rat_sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    grind
  rw [eq]
  exact rat_add_le a Rat.le_refl

end Native

end BHPT.AtomPrep.AtomDecomposition.Expansion
