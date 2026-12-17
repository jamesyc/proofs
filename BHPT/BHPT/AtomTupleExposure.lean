module
public import BHPT.AtomTupleReadGeometry
public import BHPT.AtomReadVariance
public import BHPT.AtomColorJointLaw

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Binary Coins Nibble
variable {v g c : Nat}

def tupleForecastReadList (B : NativeBank v g) (n : Nat) (S : NativePort v g→ColorStock c)
    (A : List (VariableTagSite v g×Fin c)) (T : List (Fin v)) : List (ReadTerm (NativePort v g)) :=
  A.map fun a => nativeForecastTerm B n S (a.1.port T,a.2)

private theorem tuple_forecast_product_unit (B : NativeBank v g) (n : Nat) (S : NativePort v g→ColorStock c)
    (A : List (VariableTagSite v g×Fin c)) (T : List (Fin v)) (keep : NativePort v g→Bool) :
    0≤productValue (tupleForecastReadList B n S A T) keep ∧
      productValue (tupleForecastReadList B n S A T) keep≤1 := by
  induction A with
  | nil => change (0:Rat)≤1 ∧ (1:Rat)≤1; exact ⟨by decide,Rat.le_refl⟩
  | cons a A ih =>
    let u := a.1.port T
    have p := native_forecast_unit B n u (S u) a.2 keep
    have b := TerminalMoments.rat_mul_le_pair p.2 ih.2 ih.1 (show (0:Rat)≤1 by decide)
    rw [Rat.one_mul] at b
    exact ⟨Rat.mul_nonneg p.1 ih.1,b⟩

/-- Actual (C) forecast summand with a frozen legal tuple predicate.
All physical bits read by the factorized outer forecast are
recorded for the concentration budget; a forbidden tuple has no
read footprint at all. -/
def tupleForecastScore (B : NativeBank v g) (n : Nat) (S : NativePort v g→ColorStock c)
    (A : List (VariableTagSite v g×Fin c)) (legal : List (Fin v)→Bool)
    (weight : List (Fin v)→Rat) (C : Rat) (C0 : 0≤C) (T : List (Fin v)) (cap : Box (weight T) C) :
    RangedRead (NativePort v g) where
  addresses := if legal T then productReads (tupleForecastReadList B n S A T) else []
  eval keep := if legal T then weight T*productValue (tupleForecastReadList B n S A T) keep else 0
  reads := by
    intro ω σ e
    cases h : legal T
    · rfl
    · change weight T*productValue (tupleForecastReadList B n S A T) ω =
        weight T*productValue (tupleForecastReadList B n S A T) σ
      rw [reads_product _ ω σ (fun a ha => e a (by rwa [ite_eq_left h]))]
  width := if legal T then C else 0
  width_nonneg := by split <;> first | exact C0 | exact Rat.le_refl
  range := by
    intro ω σ
    cases legal T
    · change (0:Rat)≤0+0
      rw [Rat.add_zero]
      exact Rat.le_refl
    · let xs := productValue (tupleForecastReadList B n S A T) ω
      let ys := productValue (tupleForecastReadList B n S A T) σ
      have xr : 0≤xs ∧ xs≤1 := tuple_forecast_product_unit B n S A T ω
      have yr : 0≤ys ∧ ys≤1 := tuple_forecast_product_unit B n S A T σ
      change weight T*xs≤weight T*ys+C
      by_cases sign : 0≤weight T
      · have a := Rat.mul_nonneg sign yr.1
        have e := Rat.mul_le_mul_of_nonneg_left xr.2 sign
        rw [Rat.mul_one] at e
        have f := cap.2
        grind
      · have w0 : 0≤-(weight T) := by grind
        have b := Rat.mul_nonneg w0 xr.1
        have e := Rat.mul_le_mul_of_nonneg_left yr.2 w0
        rw [Rat.mul_one] at e
        have f := cap.1
        grind

def tupleForecastFamily (B : NativeBank v g) (n : Nat) (S : NativePort v g→ColorStock c)
    (A : List (VariableTagSite v g×Fin c)) (legal : List (Fin v)→Bool) (w : List (Fin v)→Rat)
    (C : Rat) (C0 : 0≤C) (h : ∀ T,Box (w T) C) (d : Nat) : List (RangedRead (NativePort v g)) :=
  (labelTuples v d).map (fun T => tupleForecastScore B n S A legal w C C0 T (h T))

theorem tuple_forecast_reads_literal (B : NativeBank v g) (n : Nat) (S : NativePort v g→ColorStock c)
    (A : List (VariableTagSite v g×Fin c)) (legal : List (Fin v)→Bool) (w : List (Fin v)→Rat)
    (C : Rat) (C0 : 0≤C) (T : List (Fin v)) (h : Box (w T) C) (p : NativePort v g)
    (read : p∈(tupleForecastScore B n S A legal w C C0 T h).addresses) :
    legal T=true ∧ ∃ r∈A,p∈nativeForecastNeighborhood B (r.1.port T) := by
  change p∈(if legal T then productReads (tupleForecastReadList B n S A T) else []) at read
  cases ht : legal T
  · rw [ite_eq_right (show ¬legal T=true by simp [ht])] at read
    cases read
  · rw [ite_eq_left ht] at read
    obtain ⟨r,hr,reads⟩ := List.mem_flatMap.mp read
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact ⟨rfl,a,ha,reads⟩

theorem tuple_forecast_realized_width (B : NativeBank v g)
    (home : Fin g→Fin v→Prop) (names : B.named home) (E : Name v g→List (Name v g))
    (covered : ∀ {x y},hubIncidence home x y→y∈E x) (D : Nat) (degree : ∀ x,(E x).length≤D)
    (n : Nat) (S : NativePort v g→ColorStock c)
    (A : List (VariableTagSite v g×Fin c)) (legal : List (Fin v)→Bool) (w : List (Fin v)→Rat)
    (C : Rat) (C0 : 0≤C) (h : ∀ T,Box (w T) C) (d : Nat) (p : NativePort v g)
    (j : ∀ a∈A,a.1.coord<d)
    (ep : ∀ T∈labelTuples v d,legal T=true→∀ t∈A,∃ x : Fin v,T[t.1.coord]?=some x ∧
      ((Sum.inl x : Name v g)=(atomPair (literalPort (t.1.port T))).1 ∨
        (Sum.inl x : Name v g)=(atomPair (literalPort (t.1.port T))).2)) :
    addressWidth (tupleForecastFamily B n S A legal w C C0 h d) p≤
      ((A.length*(2*(D+1)^2)*v^(d-1):Nat):Rat)*C := by
  classical
  let V := A.map Prod.fst
  let test := fun T => legal T && V.any (fun t => by classical exact decide (p∈nativeForecastNeighborhood B (t.port T)))
  have le := native_tuple_forecast_read_count B home names E covered D degree p d V legal
    (fun t ht => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht; exact j a ha)
    (fun T hT hL t ht => by obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht; exact ep T hT hL a ha)
  change (labelTuples v d).countP test≤_ at le
  rw [show V.length=A.length by simp [V]] at le
  have term (T : List (Fin v)) (_ : T∈labelTuples v d) :
      (if p∈(tupleForecastScore B n S A legal w C C0 T (h T)).addresses
        then (tupleForecastScore B n S A legal w C C0 T (h T)).width else 0) ≤
        if test T then C else 0 := by
    by_cases a : p∈(tupleForecastScore B n S A legal w C C0 T (h T)).addresses
    · rw [ite_eq_left a]
      obtain ⟨l,t,ta,read⟩ := tuple_forecast_reads_literal B n S A legal w C C0 T (h T) p a
      have b : test T=true := Bool.and_eq_true_iff.mpr ⟨l,List.any_eq_true.mpr
        ⟨t.1,List.mem_map.mpr ⟨t,ta,rfl⟩,decide_eq_true read⟩⟩
      rw [ite_eq_left b]
      change (if legal T then C else 0)≤C
      rw [ite_eq_left l]
      exact Rat.le_refl
    · rw [ite_eq_right a]
      split <;> first | exact C0 | exact Rat.le_refl
  have raw : addressWidth (tupleForecastFamily B n S A legal w C C0 h d) p ≤
      ((labelTuples v d).map (fun T => if test T then C else 0)).sum := by
    unfold addressWidth tupleForecastFamily
    rw [List.map_map]
    apply rat_sum_map_le
    intro T hT
    simp only [Function.comp_def]
    by_cases a : p∈(tupleForecastScore B n S A legal w C C0 T (h T)).addresses
    · simpa only [ite_eq_left a] using term T hT
    · simpa only [ite_eq_right a] using term T hT
  rw [←sum_filter_as_ite,rat_sum_const,←List.countP_eq_length_filter] at raw
  exact Rat.le_trans raw (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr le) C0)

end BHPT.AtomPrep.PinMerge
