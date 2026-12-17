module
public import BHPT.SolNewBaseRows

@[expose] public section

/-! Same-tape two-slot paint for the new primary ledger. The selected
anchor reservation and ordinary opposite slot use distinct colors. -/
namespace BHPT.AtomPrep.PinMerge.NewPrimaryProbe
open Coins Nibble Binary PinColor FamilyAnchorState NativeAnchorRun AtomDecomposition
variable {v g c K r : Nat} {F : Family g} {D U : AtomDecomposition F K} {R : D.Expansion}
    {home : List (HubPlacement v g)} (Q : BulkGround (rosterHome home) r)
    (P : BulkPaint v g c) (I : BulkInk c) (A : NativeAnchorPaint v g c)
    (S : SeatPlan R v) (y z : Fin v)

def Live (i : Fin g) := A.staticSlot i z=true ∧ Q.common i [y]
open scoped Classical in
noncomputable def ports (i : Fin g) : List (BulkColor v g c) :=
  if Live Q A y z i then
    [(guestSlotPort i z,A.slotColor),(guestSlotPort i y,I.ordinarySlot)]
  else []
open scoped Classical in
noncomputable def weight (i : Fin g) : Rat :=
  if Live Q A y z i then R.newIdealLoad S z y i/((v:Rat)^2) else 0

theorem ports_length (i : Fin g) : (ports Q I A y z i).length≤2 := by
  unfold ports
  split <;> simp

theorem ports_seen (i : Fin g) : BulkGauge.seen (ports Q I A y z i) (.inr i) := by
  unfold ports BulkGauge.seen BulkGauge.wires
  split
  · intro w m
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> exact .inl (congrArg Prod.fst (BulkGauge.slot _ _ _)).symm
  · intro _ m
    exact False.elim (List.not_mem_nil m)

theorem ports_far (r₀ : Nat) (rad : r₀≤r)
    (far : ¬Within (hubIncidence (rosterHome home)) r₀ (.inl z) (.inl y)) (i : Fin g) :
    BulkGauge.clean (ports Q I A y z i) (rosterHome home) r₀ := by
  unfold ports
  split
  · rename_i live
    change ([BulkWire.color (guestSlotPort i z) A.slotColor,
      BulkWire.color (guestSlotPort i y) I.ordinarySlot] : List (BulkWire v g c)).Pairwise _
    apply List.pairwise_cons.mpr
    refine ⟨?_,List.pairwise_singleton ..⟩
    intro u m
    rw [List.mem_singleton.mp m]
    unfold BulkWire.Separated PairWithin
    rw [BulkGauge.slot,BulkGauge.slot]
    rintro (h|h)
    · exact far h.2
    · exact live.2.1 y (by simp) (Q.inside _ _ (radius_widen rad h.1))
  · exact List.Pairwise.nil
noncomputable def column (K₀ : Rat) (p0 : 0≤K₀)
    (fee : ∀ i,Box (weight Q A S y z i*BulkGauge.gain P (ports Q I A y z i)) K₀) :
    BulkColumn v g c where
  count := g
  arity := 2
  key := Sum.inr
  coverage := by
    intro L nd Y hit
    have p := injective_image_le L Y Sum.inr nd (fun _ _ h => Sum.inr.inj h) hit
    omega
  wires := fun i => BulkGauge.wires (ports Q I A y z i)
  width := fun i => by rw [BulkGauge.length]; exact ports_length Q I A y z i
  reads := ports_seen Q I A y z
  coeff := fun i => weight Q A S y z i*BulkGauge.gain P (ports Q I A y z i)
  cap := K₀
  cap0 := p0
  small := fee

variable (K₀ : Rat) (p0 : 0≤K₀)
    (fee : ∀ i,Box (weight Q A S y z i*BulkGauge.gain P (ports Q I A y z i)) K₀)

theorem estimate (floors : ∀ i,BulkGauge.valid P (ports Q I A y z i)) :
    (column Q P I A S y z K₀ p0 fee).Estimate P =
      ((List.finRange g).map (weight Q A S y z)).sum := by
  unfold BulkColumn.Estimate
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (weight Q A S y z i*BulkGauge.gain P (ports Q I A y z i))*
    ((BulkGauge.wires (ports Q I A y z i)).map (BulkWire.prediction P)).prod=_
  rw [Rat.mul_assoc,BulkGauge.exact_mean P _ (floors i),Rat.mul_one]

theorem score (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P k)→Bool)
    (σ : BulkTape v g c) :
    scoreOf ((column Q P I A S y z K₀ p0 fee).late P d k ω) σ =
      ((List.finRange g).map fun i => weight Q A S y z i*
        BulkGauge.active P (ports Q I A y z i) (BulkGauge.state P d k ω) σ).sum := by
  rw [BulkColumn.late,BulkColumn.score]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  change (weight Q A S y z i*BulkGauge.gain P (ports Q I A y z i))*
    productValue ((BulkGauge.wires (ports Q I A y z i)).map (BulkWire.late P d k ω)) σ=_
  rw [Rat.mul_assoc,BulkGauge.exact_live]

theorem calibrated (M : Nat) (house : g≤2*v) (fits : (2*v:Nat)*K₀≤(M:Rat)) :
    (column Q P I A S y z K₀ p0 fee).Calibrated M := by
  refine ⟨show 0<2 from by decide,?_ ,?_⟩
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
      (show v≤2*v by omega)) p0) fits
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr house) p0) fits

theorem cost :
    (column Q P I A S y z K₀ p0 fee).cost P≤(g:Rat)*(2*K₀) := by
  unfold BulkColumn.cost
  have h := rat_sum_map_le (List.finRange g) _ (fun _=>2*K₀)
    (fun i _ => by
      change (weight Q A S y z i*BulkGauge.gain P (ports Q I A y z i)).abs*
        (((BulkGauge.wires (ports Q I A y z i)).length:Nat):Rat)*
        ((BulkGauge.wires (ports Q I A y z i)).map (BulkWire.allow P)).prod≤_
      rw [BulkGauge.cost,BulkGauge.length,Rat.mul_one]
      let C := weight Q A S y z i*BulkGauge.gain P (ports Q I A y z i)
      have abs : C.abs≤K₀ := by
        have h := fee i
        unfold Box at h
        by_cases p : 0≤C
        · rw [Rat.abs_of_nonneg p]; exact h.2
        have eq : C.abs=-C := by rw [Rat.abs_of_nonpos (by grind)]
        rw [eq]; grind
      have a := Rat.mul_le_mul_of_nonneg_right abs (show 0≤(((ports Q I A y z i).length:Nat):Rat) from Rat.natCast_nonneg)
      have b := Rat.mul_le_mul_of_nonneg_left
        (Rat.natCast_le_natCast.mpr (ports_length Q I A y z i)) p0
      rw [Rat.mul_comm 2 K₀]
      exact Rat.le_trans a b)
  rw [rat_sum_const,List.length_finRange] at h
  exact h

variable (d : Nat) (keep : BulkKeep v g) (ω : PlanAddress (bulkPlanSize P keep)→Bool)
    (σ : BulkTape v g c)

theorem paint_row (stock : A.stock=P.stock)
    (scale : ∀ i,Live Q A y z i →
      A.slotScale i z=(P.density (guestSlotPort i z,A.slotColor))⁻¹) (i : Fin g) :
    weight Q A S y z i *
      BulkGauge.active P (ports Q I A y z i) (BulkGauge.state P d keep ω) σ =
    (((A.tags (BulkGauge.state P d keep ω) σ).slot i z*
      postedSlot P I.ordinarySlot Q (BulkGauge.state P d keep ω) σ i y)*
      R.newIdealLoad S z y i)/((v:Rat)^2) := by
  classical
  by_cases h : Live Q A y z i
  · have b := h.1
    have q := h.2
    simp only [weight,ports,ite_eq_left h,NativeAnchorPaint.tags,postedSlot,b,q,ite_true]
    unfold BulkGauge.active slotFactor rawFactor
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one,scale i h,stock,Rat.div_def]
    have read : (colorTapeTag P.stock (BulkGauge.state P d keep ω)
        (guestSlotPort i z,A.slotColor)).eval σ = BulkSlice.BulkPaintRead
        (BulkGauge.state P d keep ω) σ P (guestSlotPort i z,A.slotColor) := rfl
    rw [read]
    grind
  · by_cases b : A.staticSlot i z=true
    · have no : ¬Q.common i [y] := fun q => h ⟨b,q⟩
      simp [weight,h,postedSlot,no,Rat.mul_zero,Rat.zero_mul,Rat.div_def]
    · have none := A.slot_zero_fixed (BulkGauge.state P d keep ω) σ i z
        (Bool.eq_false_iff.mpr b)
      simp only [weight,ite_eq_right h,none,Rat.div_def,Rat.zero_mul]

private theorem ideal_nonneg (i : Fin g) :
    0≤R.newIdealLoad S z y i := by
  classical
  unfold Expansion.newIdealLoad
  apply sum_nonneg
  intro a _
  split
  · exact (S.law a).joint_nonneg _
  · exact Rat.le_refl

theorem upper (stock : A.stock=P.stock)
    (scale : ∀ i,Live Q A y z i →
      A.slotScale i z=(P.density (guestSlotPort i z,A.slotColor))⁻¹)
    (floors : ∀ i,BulkGauge.valid P (ports Q I A y z i))
    (δ e : Rat) (e0 : 0≤e)
    (h : (column Q P I A S y z K₀ p0 fee).Read P d keep ω σ δ e) :
    ((List.finRange g).map fun i =>
      ((A.tags (BulkGauge.state P d keep ω) σ).slot i z*
        postedSlot P I.ordinarySlot Q (BulkGauge.state P d keep ω) σ i y)*
          R.newIdealLoad S z y i).sum ≤
    ((List.finRange g).map (R.newIdealLoad S z y)).sum +
      (v:Rat)^2*(3*δ+(g:Rat)*(2*K₀)*e) := by
  have s := h.2
  rw [score,estimate Q P I A S y z K₀ p0 fee floors] at s
  simp only [paint_row Q P I A S y z d keep ω σ stock scale] at s
  have v0 := Rat.pow_pos (n:=2) (Rat.natCast_pos.mpr (Nat.zero_lt_of_lt y.isLt))
  have center := rat_sum_map_le (List.finRange g) (weight Q A S y z)
    (fun i => R.newIdealLoad S z y i/((v:Rat)^2)) (fun i _ => by
      unfold weight
      split
      · exact Rat.le_refl
      · exact Rat.mul_nonneg (ideal_nonneg S y z i) (Rat.le_of_lt (Rat.inv_pos.mpr v0)))
  have toll := Rat.mul_le_mul_of_nonneg_right (cost Q P I A S y z K₀ p0 fee) e0
  have lift (f : Fin g→Rat) :
      (v:Rat)^2*((List.finRange g).map fun i => f i/((v:Rat)^2)).sum=
        ((List.finRange g).map f).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt v0)]
  have s' : ((List.finRange g).map fun i =>
      ((A.tags (BulkGauge.state P d keep ω) σ).slot i z*
        postedSlot P I.ordinarySlot Q (BulkGauge.state P d keep ω) σ i y)*
          R.newIdealLoad S z y i/((v:Rat)^2)).sum ≤ ((List.finRange g).map (weight Q A S y z)).sum +
      (3*δ+(column Q P I A S y z K₀ p0 fee).cost P*e) := by grind
  have t := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans s' (rat_add_le center (rat_add_le Rat.le_refl toll))) (Rat.le_of_lt v0)
  rw [Rat.mul_add,lift,lift] at t
  exact t

section Native
variable {n w : Nat} (X : U.Scaffold v) (J : TipBook R X n)
    {L : Fin g→Nat} (costed : D.Costed w v L)
    (old : ∀ i,(D i).old=(U i).old)
    (feeN : ∀ i,Box (weight Q A J.seat y z i*BulkGauge.gain P (ports Q I A y z i)) K₀)

include costed old in
theorem native_new_paint_receipt
    (base : A.base=(J.law none).first) (stock : A.stock=P.stock)
    (scale : ∀ i,Live Q A y z i →
      A.slotScale i z=(P.density (guestSlotPort i z,A.slotColor))⁻¹)
    (floors : ∀ i,BulkGauge.valid P (ports Q I A y z i))
    (δ e : Rat) (e0 : 0≤e)
    (h : (column Q P I A J.seat y z K₀ p0 feeN).Read P d keep ω σ δ e) :
    newBill D (baseFare (A.tags (BulkGauge.state P d keep ω) σ) z
      (BulkBoard.preAnchorArrivalFare Q P I (BulkGauge.state P d keep ω) σ J.seat y z)) ≤
      R.nonPinPrimary J.seat X z y+(v:Rat)^2*(3*δ+(g:Rat)*(2*K₀)*e) := by
  rw [R.native_new_weighted_rows costed Q P I (BulkGauge.state P d keep ω) σ
    (A.tags (BulkGauge.state P d keep ω) σ) X J old base]
  exact Rat.le_trans (upper Q P I A J.seat y z K₀ p0 feeN d keep ω σ stock scale floors δ e e0 h)
    (rat_add_le (R.new_ideal_le_nonpin X J old z y) Rat.le_refl)
end Native
end BHPT.AtomPrep.PinMerge.NewPrimaryProbe
