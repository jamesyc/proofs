module
public import BHPT.AtomBulkFinishSector

@[expose] public section

/-! # Unconditional cylinder price, on the orientation of the actual job -/
namespace BHPT.AtomPrep.PinMerge
open Coins Binary Nibble BulkPattern PinColor
variable {v g c K D b r : Nat} {S : AtomTemplate v g} {home : Fin g→Fin v→Prop}
  {P : BulkPaint v g c} {I : BulkInk c} {α ρ p δ e ε μ : Rat} {E : EdgeLaw v}
  {st : BulkStatus v g} {σ : BulkTape v g c}
  {A : PublicBulk P K D b r α ρ} {J : BulkMenu S P}

def unitAverage (R : RootedBulk S) (B : TrialBounds E p) (X : BulkPattern v) :=
  ((List.finRange v).map fun u => E.onHost u * unitPrice R B X u).sum

theorem price_positive (R : RootedBulk S) (B : TrialBounds E p) (X : BulkPattern v)
    (pos : 0<S.free) (size : X.length=S.free) (u : Fin v) :
    0≤unitPrice R B X u := by
  have eq : ((labelTuples v (holes X)).map (fun Z =>
        BulkPrior.point (R.atAnchor B u) (plug X Z))).sum=price (R.atAnchor B u) X := by
    rw [sum_plug X,BulkPattern.price,size,R.atAnchor_size B pos u]
  unfold unitPrice
  rw [←eq]
  exact Rat.mul_nonneg (Rat.pow_nonneg Rat.natCast_nonneg)
    (sum_nonneg _ _ (fun _ _ => (BulkPrior.point_interval B.nonneg _ _).1))

theorem unitAverage_bound (R : RootedBulk S) (B : TrialBounds E p) (X : BulkPattern v)
    (pos : 0<S.free) (size : X.length=S.free) (rate : (v:Rat)*p≤α) :
    0≤unitAverage R B X ∧ unitAverage R B X≤α^(pins X).length := by
  have m (u : Fin v) : 0≤E.onHost u := Rat.mul_nonneg (Rat.le_of_lt (E.first_pos u))
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr B.order_pos)))
  refine ⟨sum_nonneg _ _ (fun u _ => Rat.mul_nonneg (m u) (price_positive R B X pos size u)),?_⟩
  unfold unitAverage
  apply Rat.le_trans (b := ((List.finRange v).map fun u => α^(pins X).length*E.onHost u).sum)
  · apply rat_sum_map_le
    intro u _
    rw [Rat.mul_comm]
    exact Rat.mul_le_mul_of_nonneg_right (unit_price_bound R B pos X size α rate u).2 (m u)
  rw [rat_sum_map_scale,marginal_normalized E B.order_pos,Rat.mul_one]
  exact Rat.le_refl

theorem unitAverage_bare (R : RootedBulk S) (B : TrialBounds E p) (X : BulkPattern v)
    (bare : ¬0<S.fixed) (u : Fin v) : unitAverage R B X=unitPrice R B X u := by
  have q (z : Fin v) : unitPrice R B X z=unitPrice R B X u := by
    simp only [unitPrice,RootedBulk.atAnchor,ite_eq_right bare]
  unfold unitAverage
  rw [List.map_congr_left (fun z _ => show E.onHost z * unitPrice R B X z=
    unitPrice R B X u*E.onHost z by rw [q z,Rat.mul_comm])]
  rw [rat_sum_map_scale,marginal_normalized E B.order_pos,Rat.mul_one]

theorem unitAverage_single (R : RootedBulk S) (B : TrialBounds E p)
    (x : Fin S.free) (y : Fin v) :
    unitAverage R B (single S.free x.val y)=(E.orient (R.polarity B x.val)).first y := by
  have changeOrder (u : Fin v) :
      E.onHost u * unitPrice R B (single S.free x.val y) u =
      (v:Rat) * (E.onHost u * price (R.atAnchor B u) (single S.free x.val y)) := by
    rw [unitPrice,(single_size _ _ y x.isLt).2,List.length_singleton,Rat.pow_one]
    grind
  unfold unitAverage
  simp only [changeOrder]
  rw [rat_sum_map_scale,R.average_single B x y,EdgeLaw.onHost,Rat.div_def,
    Rat.mul_comm _ (v:Rat)⁻¹,←Rat.mul_assoc,Rat.mul_inv_cancel _
      (Rat.ne_of_gt (Rat.natCast_pos.mpr B.order_pos)),Rat.one_mul]

theorem unitAverage_pair (R : RootedBulk S) (B : TrialBounds E p)
    (t : LocalEdge S) (m : t∈S.graph.edges) (inside : t.high.val<S.free) :
    ∃ b,∀ y z,unitAverage R B (double S.free t.low.val t.high.val y z)=(E.orient b).joint (z,y) := by
  obtain ⟨b,h⟩ := R.average_inner B t m inside
  refine ⟨b,fun y z => ?_⟩
  let X := double S.free t.low.val t.high.val y z
  have changeOrder (u : Fin v) : E.onHost u * unitPrice R B X u =
      ((v:Rat)*(v:Rat)) * (E.onHost u * price (R.atAnchor B u) X) := by
    unfold X
    rw [unitPrice,(double_size S.free t.low.val t.high.val y z t.property inside).2]
    change E.onHost u*((v:Rat)^2 * _)=_
    rw [Rat.pow_succ,Rat.pow_one]
    grind
  change unitAverage R B X=_
  unfold unitAverage
  simp only [changeOrder]
  unfold X
  have q := Rat.natCast_pos.mpr B.order_pos
  rw [rat_sum_map_scale,h, Rat.div_def,Rat.mul_comm _ ((v:Rat)*(v:Rat))⁻¹,
    ←Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt (Rat.mul_pos q q)),Rat.one_mul]

theorem rawFactor_price (a : NativePort v g) (w : Fin c) (pos : 0<ρ)
    (cost : ρ≤P.density (a,w)) :
    0≤rawFactor P st σ a w ∧ rawFactor P st σ a w≤ρ⁻¹ := by
  have m : 0≤BulkSlice.BulkPaintRead st σ P (a,w) ∧ BulkSlice.BulkPaintRead st σ P (a,w)≤1 :=
    finite_color_term_unit P.stock st (a,w) σ
  have d : 0<P.density (a,w) := by grind
  have b := Rat.le_of_lt (Rat.inv_pos.mpr d)
  have up := Rat.mul_le_mul_of_nonneg_right m.2 b
  rw [Rat.one_mul] at up
  exact ⟨Rat.mul_nonneg m.1 b,Rat.le_trans up (bulk_inverse_le pos cost).2⟩

theorem BulkWindow.absolute (W : BulkWindow A st σ δ e ε μ) (m : A.Active st σ J)
    (T : BulkRules J α) (X : BulkPattern v) (size : X.length=S.free)
    (few : (pins X).length≤3) :
    Box ((v:Rat)^(pins X).length*J.probability st σ X) ((α^3/(ρ^36)+rowError K α ρ δ e)/μ) := by
  obtain ⟨_,_,_,_,N,s⟩ := W.sizes
  have up := PublicBulk.point N s W.sample W.loss W.constant W.static W.min W.raw W.slack
    J m T.lo T.cap T.steps T.size T.prior X size few
  have low := PublicBulk.stock_floor W.sample W.loss m W.static (bulk_test_size N s).2.2 W.slack
  have stock : 0<J.stock st σ := by have p := W.min;grind
  have nn := Rat.mul_nonneg (Rat.pow_nonneg (n := (pins X).length)
    (Rat.natCast_nonneg (a:=v))) (J.probability_nonneg st σ X stock)
  exact ⟨by grind,up⟩

end BHPT.AtomPrep.PinMerge
