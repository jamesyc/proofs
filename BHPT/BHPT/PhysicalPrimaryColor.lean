module
public import BHPT.PhysicalSpineLower
public import BHPT.PhysicalActualPrice
public import BHPT.TerminalOrdinarySlot
public import BHPT.SolNewBaseRows

@[expose] public section
/-! Original unmasked new-source jobs in (E). A single preregistered
weighted slot column per host charges its actual erasures, not all
guests with a nearby hub somewhere in their tree. -/
namespace BHPT.AtomPrep.AtomDecomposition.Expansion
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c w : Nat} {F : Family g} {D : AtomDecomposition F K}
    (R : D.Expansion) (P : NativeAnchorPaint v g c) (z : Fin v)
    {B : BulkPaint v g c} {a C s : Rat} {ink : Fin c}
    (J : BulkSnapshot B P ink s C a)
    {L : Fin g→Nat} (cost : D.Costed w v L) (sound : D.Sound)
    (fit : ∀ i,(F i).order≤v)

noncomputable def sourceCount (i : Fin g) : Rat :=
  ((D i).newOrder.map fun x => (R.primaryWeight i x:Rat)).sum

open scoped Classical in
include cost sound in
theorem source_count (i : Fin g) :
    R.sourceCount i = ((D.atGuest i).map fun a => if R.NewPrimary a then (1:Rat) else 0).sum := by
  simp only [sourceCount,primary_weight_exact,R.new_price_by_job cost sound (fun _=>1) i]

include cost sound fit in
theorem source_count_bounds (i : Fin g) : Box (R.sourceCount i) (v:Rat) := by
  classical
  rw [R.source_count cost sound i]
  have cnt := Scaffold.guest_job_count cost i
  have h := rat_sum_map_le (D.atGuest i)
    (fun a => if R.NewPrimary a then (1:Rat) else 0) (fun _=>1)
    (fun a _ => by split <;> decide)
  have m := rat_sum_map_le (D.atGuest i) (fun _=>0)
    (fun a => if R.NewPrimary a then (1:Rat) else 0)
    (fun a _ => by split <;> decide)
  rw [rat_sum_const,Rat.mul_one] at h
  rw [rat_sum_const,Rat.mul_zero] at m
  have k := Rat.natCast_le_natCast.mpr (Nat.le_trans cnt (fit i))
  unfold Box
  have n := Rat.natCast_nonneg (a:=v)
  grind only

noncomputable def primarySite (i : Fin g) : Rat :=
  if P.staticSlot i z then (((v*v:Nat):Rat))⁻¹*(P.base z*R.sourceCount i) else 0

noncomputable def primaryCoeff (B : BulkPaint v g c) (i : Fin g) : Rat :=
  R.primarySite P z i * (B.density (guestSlotPort i z,P.slotColor))⁻¹

include J in
theorem primary_live (i : Fin g) (on : P.staticSlot i z=true) :
    0<B.density (guestSlotPort i z,P.slotColor) ∧
      Box (B.density (guestSlotPort i z,P.slotColor))⁻¹ C := by
  rw [J.density]
  have l := J.rate.slot i z on
  have u := J.rate.positive
  have p : 0<(P.stock (guestSlotPort i z)).wanted P.slotColor := by grind
  have b := Rat.inv_pos.mpr p
  have j := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt (Rat.inv_pos.mpr u))
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt u)] at j
  have high : ((P.stock (guestSlotPort i z)).wanted P.slotColor)⁻¹≤C := by
    apply Rat.le_trans _ J.rate.cap
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt p)]
    exact j
  exact ⟨p,by grind only,high⟩

include J cost sound fit in
theorem primary_coeff_box (i : Fin g) : Box (R.primaryCoeff P z B i) (C^2/(v:Rat)) := by
  have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have inv := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.mul_pos v0 v0))
  have one := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  unfold primaryCoeff primarySite
  split
  · rename_i on
    have amt := R.source_count_bounds cost sound fit i
    have h := ((show Box (((v*v:Nat):Rat))⁻¹ (((v*v:Nat):Rat))⁻¹ from
      ⟨by grind,Rat.le_refl⟩).mul ((J.rate.base z).mul amt)).mul (primary_live P z J i on).2
    apply h.weaken
    rw [Rat.natCast_mul,Rat.inv_mul_rev,Rat.div_def,show (v:Rat)⁻¹*(v:Rat)⁻¹*(C*(v:Rat))*C =
      C^2*(v:Rat)⁻¹*((v:Rat)*(v:Rat)⁻¹) by grind,one,Rat.mul_one]
    exact Rat.le_refl
  rw [Rat.zero_mul]
  have h := ratio_nonneg (Rat.pow_nonneg (n:=2) J.rate.C0) v0
  exact ⟨by grind,h⟩

noncomputable def primarySlotColumn :=
  weightedGuestSlot z P.slotColor (R.primaryCoeff P z B) (C^2/(v:Rat))
    (ratio_nonneg (Rat.pow_nonneg J.rate.C0) (Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt))
    (R.primary_coeff_box P z J cost sound fit)
local notation "test" => primarySlotColumn R P z J cost sound fit

theorem primary_column_far (home : Fin g→Fin v→Prop) (r : Nat) :
    (test).Far home r :=
  BulkColumn.weighted_slot_far _ _ _ _ _ _ home r

theorem primary_column_cost (size : g≤2*v) : (test).cost B≤2*C^2 := by
  have v0 := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have one := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr v0))
  apply BulkColumn.weighted_slot_cost
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size)
    (ratio_nonneg (Rat.pow_nonneg J.rate.C0) v0))
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.div_def,show 2*(v:Rat)*(C^2*(v:Rat)⁻¹)=
    2*C^2*((v:Rat)*(v:Rat)⁻¹) by grind,one,Rat.mul_one]
  exact Rat.le_refl

theorem primary_column_mean : (test).Estimate B =
    ((List.finRange g).map (R.primarySite P z)).sum := by
  rw [primarySlotColumn,BulkColumn.weighted_slot_expected]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  by_cases on : P.staticSlot i z=true
  · rw [primaryCoeff,Rat.mul_assoc,Rat.inv_mul_cancel _
      (Rat.ne_of_gt (primary_live P z J i on).1),Rat.mul_one]
  simp [primaryCoeff,primarySite,on]

theorem primary_column_score (d : Nat) (k : BulkKeep v g)
    (ω : PlanAddress (bulkPlanSize B k)→Bool) (σ : BulkTape v g c) :
    scoreOf ((test).late B d k ω) σ =
      (((v*v:Nat):Rat))⁻¹*newBill D
        (baseFare ((aux P).tags (BulkGauge.state B d k ω) σ) z (asFare R.primaryWeight)) := by
  rw [primarySlotColumn,BulkColumn.weighted_slot_observed,newBill,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [primaryCoeff,primarySite]
  unfold baseFare asFare
  rw [rat_sum_map_scale]
  by_cases on : P.staticSlot i z=true
  · rw [ite_eq_left on,Scaffold.gate_slot_active P z J _ _ i on]
    simp only [sourceCount,rawFactor,Rat.div_def]
    change _ = (((v*v:Nat):Rat))⁻¹*(P.base z*
      (BulkSlice.BulkPaintRead (BulkGauge.state B d k ω) σ B (guestSlotPort i z,P.slotColor)*
        (B.density (guestSlotPort i z,P.slotColor))⁻¹)*_)
    unfold BulkGauge.state
    grind only
  rw [ite_eq_right on,(aux P).slot_zero_fixed _ _ _ _ (Bool.eq_false_iff.mpr on)]
  simp

/-- Full undiluted price at the original, unpaid primary sources. -/
noncomputable def rawPrimary (R : D.Expansion) (p : Rat) : Rat :=
  ((List.finRange g).map fun i=>p*R.sourceCount i).sum

def dark := (List.finRange g).filter fun i=>!(P.staticSlot i z)

include J cost sound fit in
theorem primary_lost :
    R.rawPrimary (P.base z) ≤ ((v*v:Nat):Rat)*(test).Estimate B+
      C*(v:Rat)*((dark P z).length:Rat) := by
  have vt := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have one := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.mul_pos vt vt)))
  have step (i : Fin g) :
      P.base z*R.sourceCount i≤((v*v:Nat):Rat)*R.primarySite P z i+
        C*(v:Rat)*indicator (!(P.staticSlot i z)) := by
    by_cases h : P.staticSlot i z=true
    · rw [primarySite,ite_eq_left h,←Rat.mul_assoc,one]
      simp [h,indicator,Rat.add_zero]
    rw [primarySite,ite_eq_right h]
    have q := ((J.rate.base z).mul (R.source_count_bounds cost sound fit i)).2
    simpa only [Bool.eq_false_iff.mpr h,Bool.not_false,indicator,ite_true,
      Rat.mul_zero,Rat.zero_add,Rat.mul_one] using q
  have m := rat_sum_map_le (List.finRange g) _ _ (fun i _=>step i)
  rw [rat_sum_map_add,rat_sum_map_scale,rat_sum_map_scale,rat_sum_map_scale,sum_indicators] at m
  rw [R.primary_column_mean P z J cost sound fit,rawPrimary,rat_sum_map_scale]
  exact m

def primaryPaintFee (v m : Nat) (C δ e : Rat) : Rat :=
  (v:Rat)^2*(3*δ+2*C^2*e)+C*(v:Rat)*(m:Rat)

theorem primary_raw_lower {d : Nat} {k : BulkKeep v g}
    {ω : PlanAddress (bulkPlanSize B k)→Bool} {σ : BulkTape v g c} {δ e : Rat}
    (size : g≤2*v) (e0 : 0≤e) (read : (test).Read B d k ω σ δ e)
    {m : Nat} (dead : (dark P z).length≤m) :
    R.rawPrimary (P.base z) ≤ newBill D
      (baseFare ((aux P).tags (BulkGauge.state B d k ω) σ) z (asFare R.primaryWeight))+
        primaryPaintFee v m C δ e := by
  have cmp := Rat.mul_le_mul_of_nonneg_right (R.primary_column_cost P z J cost sound fit size) e0
  have obs := (read.weaken (rat_add_le Rat.le_refl cmp)).1
  rw [R.primary_column_score P z J cost sound fit] at obs
  have loss := R.primary_lost P z J cost sound fit
  have paid := Rat.mul_le_mul_of_nonneg_left obs (Rat.natCast_nonneg (a:=v*v))
  have vt := Nat.lt_of_le_of_lt (Nat.zero_le _) z.isLt
  have one := Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.mul_pos vt vt)))
  rw [show ∀ a b c : Rat,a*(b-c)=a*b-a*c by intros;grind,←Rat.mul_assoc,one,
    Rat.one_mul] at paid
  have q := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr dead)
    (Rat.mul_nonneg J.rate.C0 (Rat.natCast_nonneg (a:=v)))
  unfold primaryPaintFee
  rw [Rat.natCast_mul] at paid loss
  grind only

theorem primary_dark_cost {U : AtomDecomposition F K} {n : Nat}
    {X : U.Scaffold v} {J : TipBook R X n}
    {bank : NativeBank v g} {S : SColorScale} (T : TipBook.Tape J bank S)
    (t : Nat) (scale : bank.scale=inflation (1-S.ρ) S.ζ) (protect : S.ρ<1) :
    (dark (T.actualAnchor t scale protect) z).length≤
      (X.bound.fixedDegree+1)^X.bound.radius+X.columnCap := by
  apply Nat.le_trans _ (Nat.add_le_add (near_guests_cap X.hub X.bound.radius _
    (.inl z) X.bound.fixedRoom) (X.occupied_at z))
  rw [←List.length_append]
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro i m
  have dead := (List.mem_filter.mp m).2
  by_cases used : z∈X.occupied i
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true used⟩)
  apply List.mem_append_left
  apply near_guests_mem
  apply radius_reverse (hub_incidence_symm _)
  apply in_bulk_ball.mp
  apply Classical.byContradiction
  intro miss
  simp [TipBook.Tape.actualAnchor,NativeAnchorPaint.blockSkeleton,SColorTargets.anchorPaint,
    TipBook.Tape.guestOpen,miss,used] at dead

end BHPT.AtomPrep.AtomDecomposition.Expansion
