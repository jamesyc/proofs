module
public import BHPT.PhysicalDriftFactor

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Scaffold
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState BulkSnapshot Binary Expansion Decomp.Stage


namespace Price
variable {v g w d j m c A : Nat} {C α ρ F ζ e δ τ a : Rat}

local notation "V" => (v:Rat)
local notation "W" => (w:Rat)

def insideSlope (α ρ F : Rat) := 3+8*α^2*ρ⁻¹*ρ⁻¹+12*F

def marginSlope (C α ρ F : Rat) (c : Nat) :=
  totalSlope C α ρ F (c:Rat) c+1

def pressureTick (C α ρ F ζ : Rat) (c : Nat) :=
  min 1 (min ((1/2)/rowCap C)
    ((ρ*(ζ/2))/(insideSlope α ρ F+marginSlope C α ρ F c)))

theorem margin_pos (c0 : 0≤C) (a0 : 0≤α) (p : 0<ρ) (f0 : 0≤F) :
    0<marginSlope C α ρ F c := by
  have u := total_nonneg (c:=c) c0 a0 p f0 (Rat.natCast_nonneg (a:=c))
  unfold marginSlope
  grind only

theorem inside_pos (a0 : 0≤α) (p : 0<ρ) (f0 : 0≤F) :
    0<insideSlope α ρ F := by
  have i := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have a := Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg (n:=2) a0) i) i
  unfold insideSlope
  grind only

theorem pressure_tick (c0 : 0≤C) (a0 : 0≤α) (p : 0<ρ) (f0 : 0≤F) (z0 : 0<ζ) (c : Nat) :
    0<pressureTick C α ρ F ζ c ∧ pressureTick C α ρ F ζ c≤1 ∧
    pressureTick C α ρ F ζ c*rowCap C ≤ 1/2 ∧
    pressureTick C α ρ F ζ c*(insideSlope α ρ F+marginSlope C α ρ F c) ≤ ρ*(ζ/2) := by
  have y := (row_pos c0).2
  have x := inside_pos a0 p f0
  have h := margin_pos (c:=c) c0 a0 p f0
  have b : 0<insideSlope α ρ F+marginSlope C α ρ F c := by grind only
  have cp : 0<(1/2)/rowCap C := Rat.mul_pos (show (0:Rat)<1/2 by grind only) (Rat.inv_pos.mpr y)
  have d : 0<(ρ*(ζ/2))/(insideSlope α ρ F+marginSlope C α ρ F c) :=
    Rat.mul_pos (Rat.mul_pos p (Rat.mul_pos z0 (Rat.inv_pos.mpr (by decide)))) (Rat.inv_pos.mpr b)
  have l : 0<pressureTick C α ρ F ζ c ∧ pressureTick C α ρ F ζ c≤1 ∧
      pressureTick C α ρ F ζ c≤(1/2)/rowCap C ∧
      pressureTick C α ρ F ζ c≤(ρ*(ζ/2))/(insideSlope α ρ F+marginSlope C α ρ F c) := by
    simp only [pressureTick,Rat.min_def]
    split <;> split <;> grind only
  have m := Rat.mul_le_mul_of_nonneg_right l.2.2.1 (Rat.le_of_lt y)
  have k := Rat.mul_le_mul_of_nonneg_right l.2.2.2 (Rat.le_of_lt b)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt y)] at m
  rw [Rat.div_mul_cancel (Rat.ne_of_gt b)] at k
  exact ⟨l.1,l.2.1,m,k⟩

theorem interior_bound (v0 : 0<v) (few : g≤2*v) (p : 0<ρ) (f0 : 0≤F)
    (a0 : 0≤a) (rate : a≤α) (rare : (A:Rat)/V≤τ)
    (ds : δ≤τ) (es : e≤τ) (e0 : 0≤e) :
    V^2*(3*δ+(g:Rat)*(2*((2*a^2*ρ⁻¹*ρ⁻¹)/V))*e)+
      12*F*V*(A:Rat)≤V^2*(τ*insideSlope α ρ F) := by
  have pp := Rat.le_of_lt (Rat.inv_pos.mpr p)
  have vp := Rat.natCast_pos.mpr v0
  have vn := Rat.le_of_lt vp
  have v2 : 0≤V^2 := Rat.pow_nonneg vn
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr few)
    (Rat.le_of_lt (Rat.inv_pos.mpr vp))
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc,
    Rat.mul_inv_cancel _ (Rat.ne_of_gt vp),Rat.mul_one] at h
  have α0 := Rat.le_trans a0 rate
  have ge : a^2≤α^2 := by
    have f := Rat.mul_le_mul_of_nonneg_left rate a0
    have r := Rat.mul_le_mul_of_nonneg_right rate α0
    grind only
  have k := Rat.mul_nonneg (Rat.mul_nonneg v2 pp) pp
  have b := Rat.mul_le_mul_of_nonneg_right h
    (Rat.mul_nonneg (Rat.mul_nonneg k e0) (Rat.pow_nonneg (n:=2) a0))
  have q := Rat.mul_le_mul_of_nonneg_right ge (Rat.mul_nonneg k e0)
  have t := Rat.mul_le_mul_of_nonneg_right es (Rat.mul_nonneg k (Rat.pow_nonneg (n:=2) α0))
  have i := Rat.mul_le_mul_of_nonneg_right ds v2
  have j := Rat.mul_le_mul_of_nonneg_right rare vn
  rw [Rat.div_mul_cancel (Rat.ne_of_gt vp)] at j
  have l := Rat.mul_le_mul_of_nonneg_right j (Rat.mul_nonneg vn f0)
  unfold insideSlope
  simp only [Rat.div_def]
  grind only

end Price


variable {g v K n : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {X : U.Scaffold v} {R : D.Expansion} (J : TipBook R X n)
    {c : Nat} {B : BulkPaint v g c} {A : BulkHubOffer B X.hub} (M : BulkSelection A)
    {q j m D₀ : Nat} {C α ρ δ e ζ : Rat}


open Price
variable {w d c₀ j₀ : Nat}

local notation "V" => (v:Rat)
local notation "tick" => pressureTick C α ρ J.M ζ c₀
local notation "row" => tick * rowSlope C
local notation "fee" => tick * marginSlope C α ρ J.M c₀

/-- All three physical-pressure tests at one structural accuracy, fixed
before choosing w, the segmentation parameter, and the atom size K. -/
theorem paid_physical_tests (few : g≤2*v) (w0 : 0<w) (c0 : 0≤C) (a0 : 0≤α)
    (p : 0<ρ) (z0 : 0<ζ) (rate : V*J.seat.p≤α) (infl : 0≤M.ζ) (zs : M.ζ≤tick)
    (ds : δ≤tick) (es : e≤tick) (e0 : 0≤e)
    (rare : ((J.a*D₀:Nat):Rat)/V≤tick)
    (quota : (q:Rat)/((2^B.rounds:Nat):Rat)≤tick)
    (guard : (j:Rat)/V≤tick) (blocked : (m:Rat)/V≤tick)
    (masks : ((j₀+3*m:Nat):Rat)/V≤tick) (rail : (d:Rat)/V≤tick)
    (host : 1/(w:Rat)≤tick) (tiny : 1/V≤tick) (bank : B.bank.scale*A.upper≤(c₀:Rat)) :
    0<tick ∧ tick≤1 ∧ 0≤row ∧ 0≤fee ∧ threeError v C δ e j₀ m≤row ∧
    rowLoss v d C row≤V/2 ∧
    V^2*(3*δ+(g:Rat)*(2*InteriorProbe.amplitude J.seat ρ)*e)+
      12*J.M*V*((J.a*D₀:Nat):Rat)+V^2*(fee)≤ρ*(V^2*(ζ/2)) ∧
    X.totalDebit J A M q j m α ρ ρ C δ e (row) tick tick tick w d c₀ D₀ ≤
      V^2*(fee)-V*(V*tick) := by
  have f0 := Rat.le_trans (by decide : (0:Rat)≤1) J.m1
  obtain ⟨t0,t1,rc,fc⟩ := pressure_tick c0 a0 p f0 z0 c₀
  have vn : 0≤V := Rat.natCast_nonneg
  have v2 : 0≤V^2 := Rat.pow_nonneg vn
  have s0 : 0≤J.seat.p := EdgeLaw.Envelope.rate0 J.v0 J.k0 J.m1
  refine ⟨t0,t1,Rat.le_of_lt (Rat.mul_pos t0 (row_pos c0).1),
    Rat.le_of_lt (Rat.mul_pos t0 (margin_pos c0 a0 p f0)),three_bound c0 ds es masks,?_,?_,?_⟩
  · apply Rat.le_trans (row_bound J.v0 c0 Rat.le_refl rail)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left rc vn) (by grind only)
  · have u := interior_bound J.v0 few p f0 (Rat.mul_nonneg vn s0) rate rare ds es e0
    have j := Rat.mul_le_mul_of_nonneg_left fc v2
    unfold InteriorProbe.amplitude
    grind only
  · apply Rat.le_trans (total_debit_scaled J M few w0 c0 a0 p infl (Rat.le_trans zs t1) zs
      ds es e0 rare quota guard blocked Rat.le_refl rail host tiny bank)
    unfold marginSlope
    grind only

end BHPT.AtomPrep.AtomDecomposition.Scaffold

namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion Scaffold.Price

variable {w L c : Nat} {C α ρ F ζ τ factor : Rat}

theorem width_cheap (τ0 : 0<τ) (fac0 : 0≤factor) (ζ0 : 0<ζ)
    (h : thinFactor τ factor ζ≤L) (high : 10*L*L≤w) :
    0<w ∧ 1/(w:Rat)≤τ := by
  obtain ⟨p,bound,_⟩ := thin_factor_spec τ0 fac0 ζ0 h
  have lw := Nat.le_trans (Nat.le_mul_of_pos_left L (Nat.mul_pos (by decide) p)) high
  have w0 := Nat.lt_of_lt_of_le p lw
  refine ⟨w0,Rat.le_of_mul_le_mul_right ?_ (Rat.natCast_pos.mpr w0)⟩
  rw [Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr w0))]
  exact Rat.le_trans (Rat.le_trans (by decide) bound)
    (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr lw) (Rat.le_of_lt τ0))

def structureTick (C α ρ F ζ : Rat) (c : Nat) :=
  min (bankTick C α ρ ζ (8+loadMultiple c+loadMultiple c)) (pressureTick C α ρ F ζ c)

theorem structure_tick (c0 : 0≤C) (a1 : 1≤α) (p : 0<ρ) (f0 : 0≤F) (z0 : 0<ζ) (c : Nat) :
    0<structureTick C α ρ F ζ c ∧
    structureTick C α ρ F ζ c≤bankTick C α ρ ζ (8+loadMultiple c+loadMultiple c) ∧
    structureTick C α ρ F ζ c≤pressureTick C α ρ F ζ c := by
  have s := bank_tick_pos c0 a1 p z0 (8+loadMultiple c+loadMultiple c)
  have t := (pressure_tick c0 (Rat.le_trans (by decide) a1) p f0 z0 c).1
  rw [structureTick,Rat.min_def]
  split <;> grind only

end BHPT.AtomPrep.Decomp.Stage
