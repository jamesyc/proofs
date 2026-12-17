module
public import BHPT.PathCaseAPrimaryIdeal
public import BHPT.SolNewPaint

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open PinMerge PinColor Coins Nibble Decomp FamilyAnchorState NativeAnchorRun
variable {v g K c w : Nat} {F : Family g} {D U : AtomDecomposition F K}
    (R : D.Expansion) {L : Fin g→Nat} (cost : D.Costed w v L)
    (disj : ∀ i x,x∈(D i).newOrder→x∉(D i).old)
    (X : U.Scaffold v) (old : ∀ i,(D i).old=(U i).old)
    (S : SeatPlan R v)

include disj old in
theorem path_new_ideal_le_nonpin (z y : Fin v) :
    ((List.finRange g).map (R.newIdealLoad S z y)).sum≤R.nonPinPrimary S X z y := by
  classical
  unfold newIdealLoad nonPinPrimary
  rw [BulkBoard.all_guests]
  apply rat_sum_map_le
  intro a _
  by_cases m : R.NewPrimary a
  · rw [ite_eq_left m,ite_eq_left (R.new_primary_has_port m),
      ite_eq_right (R.new_primary_not_held_original X old disj m)]
    exact Rat.le_refl
  · rw [ite_eq_right m]
    split <;> (try split)
    all_goals first | exact Rat.le_refl | exact (S.law a).joint_nonneg _

variable {home : List (HubPlacement v g)} {r : Nat} (Q : BulkGround (rosterHome home) r)
    (P : BulkPaint v g c) (I : BulkInk c) (st : BulkStatus v g) (σ : BulkTape v g c)
    (A : AnchorTags v g) (v0 : 0<v)
    (first : ∀ a,R.NewPrimary a→(S.law a).first=A.base)

include disj cost v0 first in
theorem path_new_weighted_rows (y z : Fin v) :
    newBill D (baseFare A z (BulkBoard.preAnchorArrivalFare Q P I st σ S y z)) =
    ((List.finRange g).map fun i=>
      (A.slot i z*postedSlot P I.ordinarySlot Q st σ i y)*R.newIdealLoad S z y i).sum := by
  classical
  unfold newBill newIdealLoad
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let f (x : Fin (F i).order) := BulkBoard.priceAt R (fun a=>(v:Rat)*(S.law a).forward z y) i x
  let u := A.slot i z*postedSlot P I.ordinarySlot Q st σ i y
  have scale : ((D i).newOrder.map (baseFare A z (BulkBoard.preAnchorArrivalFare Q P I st σ S y z) i)).sum =
      (u*A.base z)*((D i).newOrder.map f).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    unfold baseFare BulkBoard.preAnchorArrivalFare u f
    grind
  rw [scale,R.new_price_original cost disj,←rat_sum_map_scale,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases m : R.NewPrimary a
  · rw [ite_eq_left m,ite_eq_left m,←first a m]
    unfold EdgeLaw.forward
    have n := Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr v0) ((S.law a).first_pos z))
    let j := (S.law a).joint (z,y)
    let d := (v:Rat)*(S.law a).first z
    change u*(S.law a).first z*((v:Rat)*(j/d))=u*j
    rw [show u*(S.law a).first z*((v:Rat)*(j/d))=u*((j/d)*d) by unfold d; grind,
      Rat.div_mul_cancel n]
  · rw [ite_eq_right m,ite_eq_right m,Rat.mul_zero,Rat.mul_zero]

end BHPT.AtomPrep.AtomDecomposition.Expansion

namespace BHPT.AtomPrep.PinMerge.NewPrimaryProbe
open PinColor Coins Nibble Decomp FamilyAnchorState NativeAnchorRun AtomDecomposition
variable {v g K c w : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    (X : U.Scaffold v) (S : SeatPlan R v)
    {home : List (HubPlacement v g)} {r : Nat} (Q : BulkGround (rosterHome home) r)
    (P : BulkPaint v g c) (I : BulkInk c) (A : NativeAnchorPaint v g c)
    (y z : Fin v) (K₀ : Rat) (p0 : 0≤K₀)
    (fee : ∀ i,Box (weight Q A S y z i*BulkGauge.gain P (ports Q I A y z i)) K₀)
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool) (σ : BulkTape v g c)
    {L : Fin g→Nat} (cost : D.Costed w v L)
    (disj : ∀ i x,x∈(D i).newOrder→x∉(D i).old)
    (old : ∀ i,(D i).old=(U i).old)
    (v0 : 0<v) (first : ∀ a,R.NewPrimary a→(S.law a).first=A.base)

include cost disj old first v0 in
theorem path_native_new_contact_paint
    (stock : A.stock=P.stock)
    (scale : ∀ i,Live Q A y z i→A.slotScale i z=(P.density (guestSlotPort i z,A.slotColor))⁻¹)
    (floors : ∀ i,BulkGauge.valid P (ports Q I A y z i))
    (δ e : Rat) (e0 : 0≤e) (read : (column Q P I A S y z K₀ p0 fee).Read P d k ω σ δ e) :
    let st := BulkGauge.state P d k ω
    newBill D (baseFare (A.tags st σ) z (BulkBoard.preAnchorArrivalFare Q P I st σ S y z))≤
      R.nonPinPrimary S X z y+(v:Rat)^2*(3*δ+(g:Rat)*(2*K₀)*e) := by
  intro st
  rw [R.path_new_weighted_rows cost disj S Q P I st σ (A.tags st σ) v0 first]
  exact Rat.le_trans (upper Q P I A S y z K₀ p0 fee d k ω σ stock scale floors δ e e0 read)
    (rat_add_le (R.path_new_ideal_le_nonpin disj X old S z y) Rat.le_refl)

end BHPT.AtomPrep.PinMerge.NewPrimaryProbe
