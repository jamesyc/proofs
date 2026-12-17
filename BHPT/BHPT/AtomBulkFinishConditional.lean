module
public import BHPT.AtomBulkFinishCylinder
public import BHPT.AtomBulkFinishMarginals

@[expose] public section

/-! # Conditional placements in the actual ordinary assignment list

The errors quantified below are: static exclusions on the unprescribed
coordinates, the public row test on the genuine variable tags, and
normalization by the measured unrestricted stock.  Earlier signs and
correlations are retained by the fixed-address multiplier; there is
no use of independence after conditioning on a placement.
-/
namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern
variable {v g c K B : Nat} {S : AtomTemplate v g} {P : BulkPaint v g c}
  {J : BulkMenu S P}

namespace BulkMenu
variable (J : BulkMenu S P) (st : BulkStatus v g) (σ : BulkTape v g c)

noncomputable def stock : Rat :=
  ((allAtomRealizations S).map fun R => J.realWeight st σ R.tuple).sum

noncomputable def withPattern (H : BulkPattern v) : Rat :=
  ((allAtomRealizations S).map fun R =>
    J.realWeight st σ R.tuple * indicator (fits H R.tuple)).sum

noncomputable def probability (H : BulkPattern v) : Rat :=
  J.withPattern st σ H / J.stock st σ

structure Admitted : Prop where
  slots : ∀ x y,P.color st σ (guestSlotPort S.guest y)=some (J.slot x)→S.slotOK y=true
  edges : ∀ i∈S.graph.edges,∀ e,
    P.color st σ (physicalPort e)=some (J.edge i)→S.edgeOK e=true

theorem stock_control {δ ε : Rat}
    (admit : J.Admitted st σ)
    (hit : Box (scoreOf (J.forecast.colorRows P.stock st) σ-J.predicted) δ)
    (short : (J.rejects.length:Rat)*J.ideal.cap≤ε) :
    Box (J.stock st σ-1) (δ+ε) := by
  rw [J.paid_plus_erased,J.no_erasure st σ admit.slots admit.edges,Rat.add_zero] at hit
  have low := hit.1
  have high := hit.2
  have l := J.prediction_loss
  unfold stock
  exact ⟨by grind,by grind⟩

theorem admitted_realization (admit : J.Admitted st σ) (X : Trace v)
    (len : X.length=S.free) (pos : 0<J.realWeight st σ X) :
    ∃ R : AtomRealization S,tupleRealization S X=some R := by
  have ok := ((J.realized_eq st σ X).resolve_left (Rat.ne_of_gt pos)).2.1
  simp only [legal,provisionalLegal,Bool.and_eq_true] at ok
  obtain ⟨R,q⟩ := Option.isSome_iff_exists.mp ok.1
  have w : R.tuple=X := tuple_word (S := beforeActivation S) len q
  have live : 0<J.provisional.realWeight st σ R.tuple := by rw [w]; exact pos
  let A : AtomRealization S := {
    embedding := R.embedding
    attends := R.attends
    slotsAllowed := fun x => admit.slots x (R.atFree x) (J.provisional.tape_slot st σ R live x)
    edgesAllowed := fun i hi =>
      admit.edges i hi (Edge.map R.embedding i) (J.provisional.tape_edge st σ R live i hi) }
  refine ⟨A,?_⟩
  rw [←w]
  exact A.recovered_by_tuple

theorem admitted_sum (admit : J.Admitted st σ) (f : Trace v→Rat) :
    ((allAtomRealizations S).map fun R => J.realWeight st σ R.tuple * f R.tuple).sum =
      ((labelTuples v S.free).map fun X => J.realWeight st σ X * f X).sum := by
  suffices ∀ L : List (Trace v), (∀ X∈L,X.length=S.free) →
      ((L.filterMap (tupleRealization S)).map fun R =>
        J.realWeight st σ R.tuple * f R.tuple).sum =
      (L.map fun X => J.realWeight st σ X * f X).sum from
    this (labelTuples v S.free) fun _ h => label_tuple_length h
  intro L
  induction L with
  | nil => intro _;rfl
  | cons X L ih =>
    intro size
    have len := size X (List.mem_cons_self ..)
    have old := ih fun Y m => size Y (List.mem_cons_of_mem X m)
    cases h : tupleRealization S X with
    | none =>
      have z : J.realWeight st σ X=0 := by
        have ge := (J.realWeight_bounds st σ X).1
        by_cases u : 0<J.realWeight st σ X
        · obtain ⟨R,q⟩ := J.admitted_realization st σ admit X len u
          rw [q] at h
          cases h
        · grind
      simp only [List.filterMap_cons,h,List.map_cons,List.sum_cons,z,Rat.zero_mul,Rat.zero_add]
      exact old
    | some R =>
      have word := tuple_word len h
      simp only [List.filterMap_cons,h,List.map_cons,List.sum_cons,word]
      rw [old]

theorem probability_nonneg (H : BulkPattern v) (pos : 0<J.stock st σ) :
    0≤J.probability st σ H := by
  apply Rat.mul_nonneg _ (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  apply sum_nonneg
  intro R _
  apply Rat.mul_nonneg (J.realWeight_bounds st σ R.tuple).1
  unfold indicator
  split <;> decide

end BulkMenu

private theorem quotient_test {x y r b η ζ μ : Rat}
    (center : Box (x-y) η) (base : Box y b)
    (normal : Box (r-1) ζ) (low : μ≤r) (pos : 0<μ) :
    Box (x/r-y) ((η+b*ζ)/μ) := by
  have q : 0<r := by grind
  have inv : 0≤r⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr q)
  have bound : r⁻¹≤μ⁻¹ := by
    have h := div_le_of_denominator (by decide : (0:Rat)≤1) pos low
    simpa only [Rat.div_def,Rat.one_mul] using h
  have test := (center.sub (base.mul normal)).mul
    (show Box r⁻¹ μ⁻¹ from ⟨by grind,bound⟩)
  have e : (x-y-y*(r-1))*r⁻¹=x/r-y := by
    have i := Rat.mul_inv_cancel r (Rat.ne_of_gt q)
    rw [Rat.div_def]
    grind
  rw [e] at test
  exact test

namespace BulkSlice
variable (C : BulkSlice J) (st : BulkStatus v g) (σ : BulkTape v g c)

noncomputable def omissions : List (Trace v) :=
  (labelTuples v (holes C.shape)).filter fun X => !(J.legal (plug C.shape X))

theorem loss :
    0≤C.uncut-C.ideal ∧
    C.uncut-C.ideal≤(C.omissions.length:Rat)*(C.scale*J.ideal.cap) := by
  let f := fun X => J.ideal.mass (plug C.shape X)
  have e : C.uncut=C.ideal+C.scale*(C.omissions.map f).sum := by
    rw [ideal,uncut,←Rat.mul_add,omissions,sum_filter_as_ite,←rat_sum_map_add]
    apply congrArg (C.scale*·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro X _
    dsimp only [f]
    cases h : J.legal (plug C.shape X) <;>
      simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,
        Rat.zero_add,Rat.add_zero]
  have k := rat_sum_map_le C.omissions f (fun _ => J.ideal.cap)
    (fun X _ => (J.ideal.interval _).2)
  rw [rat_sum_const] at k
  have a := Rat.mul_le_mul_of_nonneg_left k C.scale_ge
  have lo := C.ideal_interval.2
  exact ⟨by grind,by grind⟩

/-- Static fences on the *shorter* words suffice. In a completely
specified tuple there is no error from dropping variable positions. -/
theorem loss_under_fence (W : BulkForbid v)
    (width : ∀ X : Trace v,X.length<holes C.shape → (W X).length≤B)
    (legal : ∀ X : Trace v,X.length=holes C.shape → bulkClear W X=true →
      J.legal (plug C.shape X)=true)
    (M ε : Rat) (ε0 : 0<ε) (rank : S.free≤K)
    (prior : ((v^S.free:Nat):Rat)*J.ideal.cap≤M)
    (room : bulkFenceMultiplier K M ε*B≤v) : C.uncut-C.ideal≤ε := by
  have sub : C.omissions⊆bulkBad W (holes C.shape) := by
    intro X m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    refine List.mem_filter.mpr ⟨a,?_⟩
    cases e : bulkClear W X with
    | false => rfl
    | true => simp [legal X (label_tuple_length a) e] at b
  have r := Nat.le_trans (List.Nodup.length_le_of_subset
    ((label_tuples_distinct _ _).filter _) sub) (bulk_bad_count W width)
  have k : holes C.shape≤K := by have i := sizes C.shape;have e := C.full;omega
  refine Rat.le_trans C.loss.2 ?_
  by_cases d : 0<holes C.shape
  · have cap : ((v^(holes C.shape):Nat):Rat)*(C.scale*J.ideal.cap)≤M := by
      rw [←Rat.mul_assoc,scale,←Rat.natCast_pow,←Rat.natCast_mul,Nat.mul_comm,
        ←Nat.pow_add,sizes,C.full]
      exact prior
    exact bulk_fence_scaled M ε _ J.order ε0 (Rat.mul_nonneg C.scale_ge J.ideal.cap0)
      d k r cap room
  · have none : C.omissions.length=0 := by
      change C.omissions.length ≤ holes C.shape * B * v^(holes C.shape - 1) at r
      rw [show holes C.shape=0 by omega,Nat.zero_mul,Nat.zero_mul] at r
      exact Nat.eq_zero_of_le_zero r
    rw [none,Rat.natCast_ofNat,Rat.zero_mul]
    exact Rat.le_of_lt ε0

theorem scaled (admit : J.Admitted st σ) :
    C.scale*J.withPattern st σ C.shape=C.actual st σ := by
  have e := J.admitted_sum st σ admit (fun X => indicator (fits C.shape X))
  rw [actual_on_words,←e]
  rfl

theorem absolute_probability
    (few : (pins C.shape).length≤3) (boundary : S.fixed≤2)
    {δ ρ α μ : Rat} (δ0 : 0≤δ) (hit : C.sampled st σ δ)
    (full : C.uncut≤α^3) (ρ0 : 0<ρ) (ρ1 : ρ≤1) (small : ρ≤J.rate)
    (admit : J.Admitted st σ) (stock : μ≤J.stock st σ) (μ0 : 0<μ) :
    C.scale*J.probability st σ C.shape ≤ (α^3/(ρ^36)+δ)/μ := by
  rw [BulkMenu.probability,Rat.div_def,←Rat.mul_assoc,C.scaled st σ admit]
  have u := C.absolute_cap st σ few boundary δ0 hit full ρ0 ρ1 small
  have n : 0≤C.actual st σ :=
    Rat.mul_nonneg C.scale_ge (sum_nonneg _ _ (fun X _ => (J.realWeight_bounds st σ _).1))
  exact Rat.le_trans (div_le_of_denominator n μ0 stock)
    (Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt (Rat.inv_pos.mpr μ0)))

/-- Actual prescribed-position estimate. No term on the right grows
with the number of unprescribed tags, even after renormalizing. -/
theorem conditional
    (few : (pins C.shape).length≤3) (boundary : S.fixed≤2)
    {δ ρ α μ ε ζ : Rat} (δ0 : 0≤δ) (hit : C.sampled st σ δ)
    (full : C.uncut≤α^3) (ρ0 : 0<ρ) (ρ1 : ρ≤1) (small : ρ≤J.rate)
    (lost : C.uncut-C.ideal≤ε)
    (admit : J.Admitted st σ) (stock : μ≤J.stock st σ) (μ0 : 0<μ)
    (normalized : Box (J.stock st σ-1) ζ) :
    Box (C.scale*J.probability st σ C.shape - C.ratio st σ*C.uncut)
      ((δ+(ρ^36)⁻¹*ε+(α^3/(ρ^36))*ζ)/μ) := by
  have f := C.fixed_36 few boundary (Rat.le_of_lt ρ0) ρ1 small
  have d := div_le_of_denominator (by decide : (0:Rat)≤1) (Rat.pow_pos ρ0) f
  simp only [Rat.div_def,Rat.one_mul] at d
  obtain ⟨r0,rle⟩ := C.ratio_interval st σ
  have r : Box (C.ratio st σ) (ρ^36)⁻¹ := by
    have le := Rat.le_trans rle d
    exact ⟨by grind,le⟩
  have left := C.loss.1
  have omission : Box (C.uncut-C.ideal) ε := ⟨by grind,lost⟩
  have m := (C.restored st σ δ0 hit).sub (r.mul omission)
  have e : C.actual st σ-C.ratio st σ*C.ideal-C.ratio st σ*(C.uncut-C.ideal)=
      C.actual st σ-C.ratio st σ*C.uncut := by grind
  rw [e] at m
  have n := C.ideal_interval.1
  have prior : Box C.uncut (α^3) := ⟨by grind,full⟩
  have y := r.mul prior
  rw [Rat.mul_comm (ρ^36)⁻¹] at y
  have test := quotient_test m y normalized stock μ0
  rw [BulkMenu.probability,Rat.div_def,←Rat.mul_assoc,C.scaled st σ admit]
  exact test

theorem ideal_price {p : Rat} (R : List (RevealStep v p))
    (len : R.length=S.free) (law : J.ideal.mass=BulkPrior.point R) :
    C.uncut=C.scale*price R C.shape := by
  rw [uncut_on_words,law,price,len]

end BulkSlice
end BHPT.AtomPrep.PinMerge
