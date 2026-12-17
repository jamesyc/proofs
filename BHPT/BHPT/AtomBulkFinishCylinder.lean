module
public import BHPT.AtomBulkFinishProbes

@[expose] public section

/-! # Conditional forecasts with up to three pinned free positions

The frozen port prices are retained pointwise, rather than resampled
or included in a concentration estimate.  On the other addresses
the exact pre-exposure cutoff test is a native `AtomTupleForecast`,
with the same dimensional constant as the unpinned word.  When no
position remains, restoration is deterministic.  The resulting
bound on a pinned marginal depends only on the point-law bound and
the lower color price, not on the atom-size parameter.
-/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern
variable {v g c : Nat} {S : AtomTemplate v g} {P : BulkPaint v g c}
  {J : BulkMenu S P}

namespace BulkSlice
variable (C : BulkSlice J)

def scale : Rat := (v:Rat)^(pins C.shape).length

theorem scale_pos : 0<C.scale :=
  Rat.pow_pos (Rat.natCast_pos.mpr J.order)

theorem scale_ge : 0≤C.scale := Rat.le_of_lt C.scale_pos

noncomputable def forecast (pos : 0<holes C.shape) : AtomTupleForecast v g c where
  free := holes C.shape
  freePos := pos
  tags := C.rest
  legal X := J.legal (plug C.shape X)
  weight X := C.scale*J.compensated (plug C.shape X)
  range := C.scale*J.range
  range0 := Rat.mul_nonneg C.scale_ge J.range_nonneg
  weightBound X := by
    have u := J.compensated_bounds (plug C.shape X)
    have a := Rat.mul_nonneg C.scale_ge u.1
    have b := Rat.mul_nonneg C.scale_ge J.range_nonneg
    exact ⟨by grind,Rat.mul_le_mul_of_nonneg_left u.2 C.scale_ge⟩
  tagIndex := C.moving_site
  tagLabel X h ok t m := C.moving_label (label_tuple_length h) ok t m

theorem arity (pos : 0<holes C.shape) :
    (C.forecast pos).tags.length≤S.free+S.graph.edges.length := by
  change C.rest.length≤_
  refine Nat.le_trans (List.length_filterMap_le ..) ?_
  exact Nat.le_of_eq C.probes_size

theorem budget (pos : 0<holes C.shape) :
    ((v^(C.forecast pos).free:Nat):Rat)*(C.forecast pos).range =
      ((v^S.free:Nat):Rat)*J.range := by
  change ((v^(holes C.shape):Nat):Rat)*(C.scale*J.range)=_
  rw [←Rat.mul_assoc,scale,←Rat.natCast_pow,←Rat.natCast_mul,Nat.mul_comm,
    ←Nat.pow_add,sizes,C.full]

theorem separated (pos : 0<holes C.shape)
    (X : Trace v)
    (R : BulkColor v g c→BulkColor v g c→Prop)
    (h : (J.reads (plug C.shape X)).Pairwise R) :
    ((C.forecast pos).tagsAt X).Pairwise R := by
  exact h.sublist (C.floating_sublist X)

theorem distinct (pos : 0<holes C.shape)
    (X : Trace v) (mem : X∈labelTuples v (C.forecast pos).free)
    (ok : (C.forecast pos).legal X=true) :
    (((C.forecast pos).tagsAt X).map Prod.fst).Nodup := by
  have all := C.probes_distinct (label_tuple_length mem) ok
  have full : ((J.reads (plug C.shape X)).map Prod.fst).Nodup := by
    rw [trace_reads,List.map_map]
    exact all
  exact full.sublist ((C.floating_sublist X).map Prod.fst)

noncomputable def fixedProduct (f : BulkColor v g c→Rat) : Rat :=
  (C.pinned.map f).prod

noncomputable def movingSum (f : BulkColor v g c→Rat) : Rat :=
  ((labelTuples v (holes C.shape)).map fun X =>
    if J.legal (plug C.shape X) then
      C.scale*J.compensated (plug C.shape X)*((C.floating X).map f).prod
    else 0).sum

noncomputable def ideal : Rat :=
  C.scale*((labelTuples v (holes C.shape)).map fun X =>
    if J.legal (plug C.shape X) then J.ideal.mass (plug C.shape X) else 0).sum

noncomputable def uncut : Rat :=
  C.scale*((labelTuples v (holes C.shape)).map fun X =>
    J.ideal.mass (plug C.shape X)).sum

theorem ideal_interval : 0≤C.ideal ∧ C.ideal≤C.uncut := by
  constructor
  · apply Rat.mul_nonneg C.scale_ge
    apply sum_nonneg
    intro X _
    split
    · exact (J.ideal.interval _).1
    · exact Rat.le_refl
  · apply Rat.mul_le_mul_of_nonneg_left _ C.scale_ge
    apply rat_sum_map_le
    intro X _
    split
    · exact Rat.le_refl
    · exact (J.ideal.interval _).1

theorem predicted_split :
    C.fixedProduct P.density * C.movingSum P.density=C.ideal := by
  rw [movingSum,ideal,←rat_sum_map_scale,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro X m
  cases h : J.legal (plug C.shape X)
  · simp only [Bool.false_eq_true,ite_false,Rat.mul_zero]
  · have d := J.cancel_density _ h
    rw [BulkMenu.rateProduct,C.product_split (label_tuple_length m) h] at d
    rw [ite_eq_left rfl,ite_eq_left rfl,←d,fixedProduct]
    grind

theorem fixed_floor {ρ : Rat} (ρ0 : 0≤ρ) (small : ρ≤J.rate) :
    ρ^C.pinned.length ≤ C.fixedProduct P.density := by
  have lower : ∀ x∈C.pinned,ρ≤P.density x :=
    fun x hx => Rat.le_trans small (J.room _ C.legal x (C.pinned_sublist.subset hx))
  unfold fixedProduct
  generalize C.pinned = L at lower ⊢
  induction L with
  | nil => rw [List.length_nil,Rat.pow_zero,List.map_nil,List.prod_nil]; exact Rat.le_refl
  | cons x L ih =>
    have a := lower x (List.mem_cons_self ..)
    have b := ih fun y m => lower y (List.mem_cons_of_mem x m)
    rw [List.length_cons,Rat.pow_succ,Rat.mul_comm _ ρ,List.map_cons,List.prod_cons]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right a (Rat.pow_nonneg ρ0))
      (Rat.mul_le_mul_of_nonneg_left b (Rat.le_trans ρ0 a))

theorem fixed_pos : 0<C.fixedProduct P.density :=
  by
    have d : 0<J.rate^C.pinned.length := Rat.pow_pos J.rate0
    have l := C.fixed_floor (Rat.le_of_lt J.rate0) Rat.le_refl
    grind

theorem fixed_36 (few : (pins C.shape).length≤3) (boundary : S.fixed≤2)
    {ρ : Rat} (ρ0 : 0≤ρ) (ρ1 : ρ≤1) (small : ρ≤J.rate) :
    ρ^36 ≤ C.fixedProduct P.density := by
  have decreasing {a b : Nat} (h : a≤b) : ρ^b≤ρ^a := by
    induction h with
    | refl => exact Rat.le_refl
    | @step m _ ih =>
      have k := Rat.mul_le_mul_of_nonneg_left ρ1 (Rat.pow_nonneg (n := m) ρ0)
      rw [Rat.mul_one,←Rat.pow_succ] at k
      exact Rat.le_trans k ih
  exact Rat.le_trans (decreasing (C.pinned_at_most_36 few boundary))
    (C.fixed_floor ρ0 small)

theorem predicted_mass (pos : 0<holes C.shape) :
    (C.forecast pos).predictedTaggedMass P.bank P.rounds P.stock (allNativePorts v g) P.keepRate =
      C.movingSum P.density := rfl

variable (st : BulkStatus v g) (σ : BulkTape v g c)

def BulkPaintRead (P : BulkPaint v g c) (z : BulkColor v g c) : Rat :=
  (colorTapeTag P.stock st z).eval σ

noncomputable def gate : Rat :=
  C.fixedProduct (BulkPaintRead st σ P)

theorem gate_interval : 0≤C.gate st σ ∧ C.gate st σ≤1 := by
  unfold gate fixedProduct
  generalize C.pinned = L
  induction L with
  | nil => exact ⟨show (0:Rat)≤1 by decide,Rat.le_refl⟩
  | cons t L ih =>
    have h : 0≤BulkPaintRead st σ P t ∧ BulkPaintRead st σ P t≤1 :=
      finite_color_term_unit P.stock st t σ
    rw [List.map_cons,List.prod_cons]
    have u := Rat.mul_le_mul_of_nonneg_right h.2 ih.1
    rw [Rat.one_mul] at u
    exact ⟨Rat.mul_nonneg h.1 ih.1,Rat.le_trans u ih.2⟩

noncomputable def actual : Rat :=
  C.scale*((labelTuples v (holes C.shape)).map fun X =>
    J.realWeight st σ (plug C.shape X)).sum

theorem realized_mass (pos : 0<holes C.shape) :
    scoreOf ((C.forecast pos).colorRows P.stock st) σ =
      C.movingSum (BulkPaintRead st σ P) := by
  rw [AtomTupleForecast.colorRows,AtomTupleForecast.realized_score_mass]
  simp only [productValue,List.map_map]
  rfl

theorem realized_split :
    C.gate st σ * C.movingSum (BulkPaintRead st σ P)=C.actual st σ := by
  rw [movingSum,actual,←rat_sum_map_scale,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro X m
  unfold BulkMenu.realWeight
  cases h : J.legal (plug C.shape X)
  · simp only [Bool.false_eq_true,ite_false,Rat.mul_zero]
  · simp only [ite_true,productValue,List.map_map]
    have q := C.product_split (label_tuple_length m) h (BulkPaintRead st σ P)
    unfold gate fixedProduct
    change _=C.scale*(J.compensated _ *
      ((J.reads (plug C.shape X)).map (BulkPaintRead st σ P)).prod)
    rw [q]
    grind

theorem empty_holes (h : holes C.shape=0) (f f' : BulkColor v g c→Rat) :
    C.movingSum f=C.movingSum f' := by
  have nil : C.rest=[] := by
    cases k : C.rest with
    | nil => rfl
    | cons q L =>
      have a := C.moving_site q (by rw [k]; exact List.mem_cons_self ..)
      omega
  simp only [movingSum,floating,nil,List.map_nil]

/-- Require a test only when there is a genuinely unfixed position.
The estimate on the empty product of free coordinates is exact. -/
def sampled (δ : Rat) : Prop :=
  ∀ pos : 0<holes C.shape,
    Box (scoreOf ((C.forecast pos).colorRows P.stock st) σ -
      (C.forecast pos).predictedTaggedMass P.bank P.rounds P.stock
        (allNativePorts v g) P.keepRate) δ

theorem moving_bound {δ : Rat} (δ0 : 0≤δ) (h : C.sampled st σ δ) :
    Box (C.movingSum (BulkPaintRead st σ P)-C.movingSum P.density) δ := by
  by_cases k : 0<holes C.shape
  · have a := h k
    rw [realized_mass,predicted_mass] at a
    exact a
  · rw [C.empty_holes (by omega) _ P.density]
    exact ⟨by grind,by grind⟩

noncomputable def ratio : Rat :=
  C.gate st σ / C.fixedProduct P.density

theorem ratio_interval : 0≤C.ratio st σ ∧ C.ratio st σ≤(C.fixedProduct P.density)⁻¹ := by
  have i := Rat.le_of_lt (Rat.inv_pos.mpr C.fixed_pos)
  have h := C.gate_interval st σ
  have b := Rat.mul_le_mul_of_nonneg_right h.2 i
  rw [Rat.one_mul] at b
  exact ⟨Rat.mul_nonneg h.1 i,b⟩

/-- The literal gate is *not* part of the error multiplier. -/
theorem restored {δ : Rat} (δ0 : 0≤δ) (h : C.sampled st σ δ) :
    Box (C.actual st σ - C.ratio st σ * C.ideal) δ := by
  have g := C.gate_interval st σ
  have b : Box (C.gate st σ) 1 := ⟨by grind,g.2⟩
  have a := b.mul (C.moving_bound st σ δ0 h)
  have e (x y z : Rat) : x*(y-z)=x*y-x*z := by grind
  rw [Rat.one_mul,e,C.realized_split] at a
  have eq : C.ratio st σ*C.fixedProduct P.density=C.gate st σ :=
    Rat.div_mul_cancel (Rat.ne_of_gt C.fixed_pos)
  rw [←predicted_split,←Rat.mul_assoc,eq]
  exact a

theorem actual_on_words :
    C.actual st σ=C.scale*((labelTuples v S.free).map fun X =>
      J.realWeight st σ X * indicator (fits C.shape X)).sum := by
  have h := sum_plug C.shape (J.realWeight st σ)
  rw [C.full] at h
  exact congrArg (C.scale*·) h

theorem uncut_on_words :
    C.uncut=C.scale*((labelTuples v S.free).map fun X =>
      J.ideal.mass X * indicator (fits C.shape X)).sum := by
  have h := sum_plug C.shape J.ideal.mass
  rw [C.full] at h
  exact congrArg (C.scale*·) h

theorem prior_bound (few : (pins C.shape).length≤3)
    {p α : Rat} (p0 : 0≤p) (α1 : 1≤α) (rate : (v:Rat)*p≤α)
    (R : List (RevealStep v p)) (len : R.length=S.free) (law : J.ideal.mass=BulkPrior.point R) :
    C.uncut≤α^3 := by
  have h := ideal_bound C.shape R (C.full.trans len.symm) p0
  have a := Rat.mul_le_mul_of_nonneg_left h C.scale_ge
  rw [uncut,law]
  refine Rat.le_trans a ?_
  have grow (n : Nat) : (v:Rat)^n*p^n≤α^n := by
    induction n with
    | zero => simp only [Rat.pow_zero,Rat.one_mul,Rat.le_refl]
    | succ n ih =>
      have k := Rat.mul_le_mul_of_nonneg_right ih (Rat.mul_nonneg (Rat.natCast_nonneg (a := v)) p0)
      have m := Rat.mul_le_mul_of_nonneg_left rate
        (Rat.pow_nonneg (n:=n) (show 0≤α by grind))
      have b := Rat.le_trans k m
      rw [Rat.pow_succ,Rat.pow_succ,Rat.pow_succ]
      grind
  exact Rat.le_trans (grow _) (power_exp_growth α1 few)

/-- The cap on up to three fixed coordinates is *independent* of the
rank parameter K. There are no inverse powers of the colors on the
long, unprescribed portion of the word. -/
theorem absolute_cap (few : (pins C.shape).length≤3) (boundary : S.fixed≤2)
    {δ ρ α : Rat} (δ0 : 0≤δ) (h : C.sampled st σ δ) (prior : C.uncut≤α^3)
    (ρ0 : 0<ρ) (ρ1 : ρ≤1) (small : ρ≤J.rate) :
    C.actual st σ ≤ α^3/(ρ^36)+δ := by
  have n := C.ideal_interval.1
  have u := Rat.le_trans C.ideal_interval.2 prior
  have floor := C.fixed_36 few boundary (Rat.le_of_lt ρ0) ρ1 small
  have z := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n := 36) ρ0))
  have a := Rat.mul_le_mul_of_nonneg_right (C.ratio_interval st σ).2 n
  rw [Rat.mul_comm (C.fixedProduct P.density)⁻¹ C.ideal] at a
  have b := div_le_of_denominator n (Rat.pow_pos ρ0) floor
  have k := Rat.le_trans (Rat.le_trans a b) (Rat.mul_le_mul_of_nonneg_right u z)
  have l := (C.restored st σ δ0 h).2
  exact Rat.le_trans (show C.actual st σ≤C.ratio st σ*C.ideal+δ by grind)
    (by have e := rat_add_le k (Rat.le_refl : δ≤δ); exact e)

end BulkSlice
end BHPT.AtomPrep.PinMerge
