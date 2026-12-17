module
public import BHPT.GateReceipt
public import BHPT.SolNewPaint
public import BHPT.SolEdgePinDebt

@[expose] public section
/-! Price the entire new primary row on its two original ports. Each
guest contributes at most v jobs, hence the merge price is O(1/v)
per guest, independent of the atom size. -/
namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open Binary Coins Nibble PinMerge FamilyAnchorState NativeAnchorRun BulkSnapshot PinColor
variable {v g K c r n w t : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} (X : U.Scaffold v) (J : TipBook R X n)
    (Q : BulkGround (rosterHome X.hub) r) (I : BulkInk c) (P : NativeAnchorPaint v g c)
    {B : BulkPaint v g c} {a C s ρ : Rat} {ink : Fin c}
    (H : BulkSnapshot B P ink s C a)
    (supply : InkSupply B I Q ρ) (pos : 0<ρ)
    {L L' : Fin g→Nat} (cost : D.Costed w v L) (base : U.Costed t v L')
    (dom : D.Recrop U) {α : Rat} (α0 : 0≤α) (rate : (v:Rat)*J.seat.p≤α)
    {A : BulkHubOffer B X.hub} (M : BulkSelection A)
    {r' : Nat} {Z : List (Fin v)} (same : A.mask=X.actualPinPool Z r')

open NewPrimaryProbe

private theorem stock_inv {u x : Rat} (u0 : 0<u) (l : u≤x) :
    0<x ∧ 0≤x⁻¹ ∧ x⁻¹≤u⁻¹ := by
  have x0 : 0<x := by grind
  refine ⟨x0,Rat.le_of_lt (Rat.inv_pos.mpr x0),?_⟩
  apply Rat.le_of_mul_le_mul_right _ x0
  rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt x0)]
  have p := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt (Rat.inv_pos.mpr u0))
  rwa [Rat.inv_mul_cancel _ (Rat.ne_of_gt u0)] at p

include H supply pos in
theorem primary_density (y z : Fin v) (i : Fin g) (u : BulkColor v g c)
    (m : u∈ports Q I (aux P) y z i) :
    0<B.density u ∧ Box (B.density u)⁻¹ (C+ρ⁻¹) := by
  have cap := H.rate.cap
  have c1 := H.rate.one
  have r0 := Rat.inv_pos.mpr pos
  unfold ports at m
  split at m
  · rename_i on
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · rw [H.density]
      have l := stock_inv H.rate.positive (H.rate.slot i z on.1)
      change 0 < (P.stock (guestSlotPort i z)).wanted P.slotColor ∧
        Box ((P.stock (guestSlotPort i z)).wanted P.slotColor)⁻¹ _
      unfold Box
      grind
    · have l := stock_inv pos (supply.fresh i y (on.2.1 y (by simp)) _ (.inl rfl))
      unfold Box
      grind
  · exact False.elim (List.not_mem_nil m)

include cost in
theorem primary_row (y z : Fin v) (i : Fin g) :
    0≤R.newIdealLoad J.seat z y i ∧ R.newIdealLoad J.seat z y i ≤ (v:Rat)*(2*J.M) := by
  have M0 : 0≤2*J.M := by have h := J.m1;grind
  unfold Expansion.newIdealLoad
  constructor
  · apply sum_nonneg
    intro a _
    split
    · exact (J.seat.law a).joint_nonneg _
    exact Rat.le_refl
  refine Rat.le_trans (b:=((D.atGuest i).map (fun _ => 2*J.M)).sum) ?_ ?_
  · apply rat_sum_map_le
    intro a _
    split
    · exact (J.bounded a).joint z y
    exact M0
  · rw [rat_sum_const]
    apply Rat.mul_le_mul_of_nonneg_right _ M0
    apply Rat.natCast_le_natCast.mpr
    exact Nat.le_trans (guest_job_count cost i)
      (Nat.le_trans (J.size i) (by have o := J.order;omega))

include cost in
theorem primary_weight (y z : Fin v) (i : Fin g) :
    Box (weight Q (aux P) J.seat y z i) (2*J.M/(v:Rat)) := by
  have M0 : 0≤2*J.M := by have h := J.m1;grind
  have v0 := Rat.natCast_pos.mpr J.v0
  have p := Rat.mul_pos v0 v0
  have u := ratio_nonneg M0 J.v0
  unfold weight
  split
  · have l := X.primary_row J cost y z i
    have eq : (v:Rat)^2=(v:Rat)*(v:Rat) := by simp [Rat.pow_succ]
    rw [eq]
    refine ⟨?_,?_⟩
    · have b := Rat.mul_nonneg l.1 (Rat.le_of_lt (Rat.inv_pos.mpr p))
      rw [Rat.div_def]
      grind
    · apply Rat.le_of_mul_le_mul_right _ p
      rw [Rat.div_mul_cancel (Rat.ne_of_gt p),←Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt v0),Rat.mul_comm]
      exact l.2
  exact ⟨by grind,u⟩

noncomputable def primaryCost (C ρ : Rat) := 2*J.M/(v:Rat)*(C+ρ⁻¹)^2

include H supply pos cost in
theorem primary_coeff (y z : Fin v) (i : Fin g) :
    Box (weight Q (aux P) J.seat y z i * BulkGauge.gain B (ports Q I (aux P) y z i))
      (X.primaryCost J C ρ) := by
  have h : 1≤C+ρ⁻¹ := by have m := H.rate.one;have q := Rat.inv_pos.mpr pos;grind
  exact (X.primary_weight J Q P cost y z i).mul
    ((BulkGauge.norm B _ (fun u m=>(X.primary_density Q I P H supply pos y z i u m).2)).weaken
      (Spur.pow_mono h (ports_length Q I (aux P) y z i)))

include H pos in
theorem primary_cost_nonneg : 0≤X.primaryCost J C ρ := by
  have h : 0≤C+ρ⁻¹ := by have m := H.rate.one;have q := Rat.inv_pos.mpr pos;grind
  exact Rat.mul_nonneg (ratio_nonneg (by have u := J.m1;grind) J.v0) (Rat.pow_nonneg h)

noncomputable def primaryColumn (y z : Fin v) :=
  NewPrimaryProbe.column Q B I (aux P) J.seat y z _ (X.primary_cost_nonneg J P H pos)
    (X.primary_coeff J Q I P H supply pos cost y z)

variable (old : ∀ i,(D i).old=(U i).old)
    (shape : P.base=(J.law none).first) {δ e : Rat} (e0 : 0≤e)

include old shape e0 in
theorem primary_receipt (y z : Fin v)
    (h : (X.primaryColumn J Q I P H supply pos cost y z).Read B M.d M.k M.ω M.σ δ e) :
    let st := BulkGauge.state B M.d M.k M.ω
    newBill D (baseFare ((aux P).tags st M.σ) z
      (BulkBoard.preAnchorArrivalFare Q B I st M.σ J.seat y z)) ≤
      R.nonPinPrimary J.seat X z y+(v:Rat)^2*(3*δ+(g:Rat)*(2*X.primaryCost J C ρ)*e) := by
  exact native_new_paint_receipt Q B I (aux P) y z _ (X.primary_cost_nonneg J P H pos)
    M.d M.k M.ω M.σ X J cost old (X.primary_coeff J Q I P H supply pos cost y z)
    shape H.stocks.symm (by intro i _;rw [H.density];rfl)
    (fun i u m=>(X.primary_density Q I P H supply pos y z i u m).1) δ e e0 h
end BHPT.AtomPrep.AtomDecomposition.Scaffold
