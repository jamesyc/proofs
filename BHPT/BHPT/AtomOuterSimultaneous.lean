module
public import BHPT.AtomJointForecasts

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g c : Nat}

structure AtomTupleForecast (v g c : Nat) where
  free : Nat
  freePos : 0<free
  tags : List (VariableTagSite v g×Fin c)
  legal : List (Fin v)→Bool
  weight : List (Fin v)→Rat
  range : Rat
  range0 : 0≤range
  weightBound : ∀ T,Box (weight T) range
  tagIndex : ∀ t∈tags,t.1.coord<free
  tagLabel : ∀ T∈labelTuples v free,legal T=true→∀ t∈tags,∃ x : Fin v,T[t.1.coord]?=some x ∧
      ((Sum.inl x : Name v g)=(atomPair (literalPort (t.1.port T))).1 ∨
        (Sum.inl x : Name v g)=(atomPair (literalPort (t.1.port T))).2)

def AtomTupleForecast.reads (B : NativeBank v g) (n : Nat) (S : NativePort v g→ColorStock c)
    (J : AtomTupleForecast v g c) : List (RangedRead (NativePort v g)) :=
  tupleForecastFamily B n S J.tags J.legal J.weight J.range J.range0 J.weightBound J.free

def AtomTupleForecast.widthCap (J : AtomTupleForecast v g c) (D : Nat) (M : Rat) : Rat :=
  ((J.tags.length*(2*(D+1)^2):Nat):Rat)*M/(v:Rat)

def AtomTupleForecast.totalCap (J : AtomTupleForecast v g c) (D : Nat) (M : Rat) : Rat :=
  ((J.tags.length*(2*((D+1)^2)^2):Nat):Rat)*M

theorem AtomTupleForecast.credit_bounds (B : NativeBank v g)
    (home : Fin g→Fin v→Prop) (names : B.named home) (E : Name v g→List (Name v g))
    (covered : ∀ {x y},hubIncidence home x y→y∈E x) (D : Nat) (degree : ∀ x,(E x).length≤D)
    (U : List (NativePort v g)) (nd : U.Nodup)
    (n : Nat) (S : NativePort v g→ColorStock c) (J : AtomTupleForecast v g c)
    (M : Rat) (v0 : 0<v) (cal : ((v^J.free:Nat):Rat)*J.range≤M) :
    (∀ p,addressWidth (J.reads B n S) p≤J.widthCap D M) ∧
      rangeTotal U (J.reads B n S)≤J.totalCap D M := by
  have vpos : 0<(v:Rat) := Rat.natCast_pos.mpr v0
  have k0 : 0≤(v:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr vpos)
  have pow : v^J.free=v^(J.free-1)*v := by
    conv => lhs; rw [show J.free=J.free-1+1 by have h := J.freePos; omega,Nat.pow_succ]
  have castPow : ((v^J.free:Nat):Rat)=((v^(J.free-1):Nat):Rat)*(v:Rat) := by
    rw [pow,Rat.natCast_mul]
  have inv := Rat.mul_inv_cancel (v:Rat) (Rat.ne_of_gt vpos)
  let A := ((J.tags.length*(2*(D+1)^2):Nat):Rat)
  let C := ((J.tags.length*(2*((D+1)^2)^2):Nat):Rat)
  have room₁ := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left cal (show 0≤A from Rat.natCast_nonneg)) k0
  have r : A*(((v^J.free:Nat):Rat)*J.range)*(v:Rat)⁻¹ =
      ((J.tags.length*(2*(D+1)^2)*v^(J.free-1):Nat):Rat)*J.range := by
    rw [castPow,Rat.natCast_mul]
    grind
  rw [r] at room₁
  constructor
  · intro p
    exact Rat.le_trans (tuple_forecast_realized_width B home names E covered D degree n S
      J.tags J.legal J.weight J.range J.range0 J.weightBound J.free p J.tagIndex J.tagLabel) room₁
  · have room₂ := Rat.mul_le_mul_of_nonneg_left cal (show 0≤C from Rat.natCast_nonneg)
    have a := tuple_forecast_total_credit B home names E covered D degree U nd n S
      J.tags J.legal J.weight J.range J.range0 J.weightBound J.free
    exact Rat.le_trans a (by dsimp only [AtomTupleForecast.totalCap,C] at *; grind)

/-- One actual initial protection sample realizes every prescribed
outer tuple forecast. Each row may have a different number of
free positions, different attached labels and different
deterministic weights. No test is chosen after seeing this sample. -/
theorem choose_outer_tuple_forecasts (K : Nat) (δ : Rat) (δ0 : 0<δ) :
    ∃ Q₀ : Nat,∀ Q≥Q₀, ∀ {v g c : Nat} (B : NativeBank v g)
      (home : Fin g→Fin v→Prop) (_names : B.named home) (E : Name v g→List (Name v g))
      (_covered : ∀ {x y},hubIncidence home x y→y∈E x) (D : Nat) (_degree : ∀ x,(E x).length≤D)
      (U : List (NativePort v g)) (_nd : U.Nodup) (p : NativePort v g→Rat) (_pB : ∀ a∈U,0≤p a∧p a≤1)
      (n : Nat) (S : NativePort v g→ColorStock c) (W : List (AtomTupleForecast v g c))
      (M : Rat) (_M0 : 0≤M) (_v0 : 0<v) (_length : W.length≤Q^K)
      (_cal : ∀ J∈W,((v^J.free:Nat):Rat)*J.range≤M)
      (_envelope : ∀ J∈W,J.widthCap D M≤1/(Q:Rat) ∧ J.widthCap D M*J.totalCap D M≤1/(Q:Rat)),
      ∃ keep∈outcomes U,∀ J∈W,
        Box (scoreOf (J.reads B n S) keep-expectation p U (scoreOf (J.reads B n S))) δ := by
  obtain ⟨Q₀,choose⟩ := TerminalMoments.initial_terminal_sample K 1 δ (by decide) δ0
  refine ⟨Q₀,?_⟩
  intro Q hQ v g c B home names E covered D degree U nd p pB n S W M M0 v0 length cal envelope
  have versions (J : AtomTupleForecast v g c) (h : J∈W) :=
    J.credit_bounds B home names E covered D degree U nd n S M v0 (cal J h)
  let row := fun J : AtomTupleForecast v g c => J.reads B n S
  have var (J : AtomTupleForecast v g c) (h : J∈W) :
      (U.map (fun a => p a*addressWidth (row J) a*addressWidth (row J) a)).sum≤1/(Q:Rat) := by
    have A0 : 0≤J.widthCap D M := Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg M0)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr v0)))
    have b := raw_read_squared_credit U p (row J) (J.widthCap D M) (fun a ha => (pB a ha).2)
      (fun a _ => (versions J h).1 a)
    exact Rat.le_trans b (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (versions J h).2 A0) (envelope J h).2)
  obtain ⟨w,hw,pass⟩ := choose Q hQ U p W (fun J => scoreOf (row J)) (fun J => addressWidth (row J))
    nd pB length (fun J h a ha => ⟨read_score_spread (row J) a,
      Rat.le_trans ((versions J h).1 a) (envelope J h).1⟩) var
  exact ⟨w,hw,fun J h => ⟨Rat.le_of_lt (pass J h).1,Rat.le_of_lt (pass J h).2⟩⟩

end BHPT.AtomPrep.PinMerge
