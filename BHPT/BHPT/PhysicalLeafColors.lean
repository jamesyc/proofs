module
public import BHPT.PhysicalLeafRatios

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion TerminalMoments SmallMenu PinSample
variable {g n K w l c v : Nat} {F : Family g}

variable (c0 : 0<c)
local notation "A" => primaryFloor c
local notation "M" => primaryMax c
local notation "κ" => prepKappa c
local notation "χ" => prepChi c
local notation "α" => prepAmp c
local notation "γ" => prepGamma c c0

def prepEps :=
  pinch4 (min (A/10) γ) κ (spend γ (3/5+2*A⁻¹)) (spend γ (8*M*A⁻¹))

local notation "ε" => prepEps c0
local notation "ρ" => prepFloor c ε
local notation "σ" => prepSigma c ε
local notation "chart" => TipBook.Tape.chartRate ρ

structure FirstScales (c0 : 0<c) : Prop where
  eps : 0<prepEps c0
  ceiling : prepEps c0≤primaryFloor c/10
  credit : prepEps c0≤prepGamma c c0
  align : prepEps c0≤prepKappa c
  reserve : prepEps c0≤spend (prepGamma c c0) (3/5+2*(primaryFloor c)⁻¹)
  bias : primaryMax c*(2*prepEps c0*(primaryFloor c)⁻¹)≤prepGamma c c0/32
  sig : 0<prepSigma c (prepEps c0)
  floor : 0<prepFloor c (prepEps c0)
  norm : prepFloor c (prepEps c0)≤1
  chart0 : 0≤TipBook.Tape.chartRate (prepFloor c (prepEps c0))

theorem prep_first : FirstScales c0 := by
  have a := original_ranges c0
  have b := (prep_gamma_budget c0).1
  obtain ⟨p,u,w⟩ := narrow2 (show 0<A/10 from Rat.mul_pos a.stock (Rat.inv_pos.mpr (by decide))) b
  obtain ⟨e,h,k,r,f⟩ := narrow4 p a.k0 (spend_spec b (3/5+2*A⁻¹)).1 (spend_spec b (8*M*A⁻¹)).1
  have bias := (spend_spec b (8*M*A⁻¹)).2 ε (Rat.le_of_lt e) f _ Rat.le_refl
  have ed : 0<ε*prepDelta c := Rat.mul_pos e a.d0
  have s : 0<σ := Rat.mul_pos (narrow2 ed a.k0).1 (Rat.inv_pos.mpr (by decide))
  obtain ⟨i,l,_⟩ := narrow2
    (show 0<κ/20 from Rat.mul_pos a.k0 (Rat.inv_pos.mpr (by decide))) s
  obtain ⟨d,_,t⟩ := narrow2 ed i
  refine ⟨e,Rat.le_trans h u,Rat.le_trans h w,k,r,?_,s,d,Rat.le_trans (Rat.le_trans t l) ?_,
    Rat.add_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr d))⟩
  · simp only [Rat.div_def] at bias ⊢
    grind only
  · have kk := a.k1
    simp only [Rat.div_def]
    grind only

def prepMeter := matchingNat (max (2*chart^4) (3+2*(inflation (1-χ) 1*M)))

local notation "m" => prepMeter c0
local notation "ticket" => (ρ⁻¹*(ρ⁻¹*α))

theorem prep_meter (ζ : Rat) (u : ζ≤1) :
    2*chart^4≤(m:Rat) ∧ 3+2*(inflation (1-χ) ζ*M)≤(m:Rat) := by
  have a := original_ranges c0
  have p : 0<1-χ := by have := a.x1;grind only
  have low := Rat.mul_le_mul_of_nonneg_right
    (show 1+ζ≤1+1 from Rat.add_le_add_left.mpr u)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos p p)))
  have r := Rat.mul_le_mul_of_nonneg_right low (Rat.le_of_lt a.m0)
  have h : max (2*chart^4) (3+2*(inflation (1-χ) 1*M))≤(m:Rat) := (matchingNat_spec _).2
  change inflation (1-χ) ζ*M≤inflation (1-χ) 1*M at r
  rw [Rat.max_def] at h
  split at h <;> grind only

def prepTau :=
  pinch4 (γ/32) (spend γ ((m:Rat)+2*(prepMarks c:Rat))) (spend γ (2*ticket))
    (paymentTick γ A chart α ρ M m)

local notation "τ" => prepTau c0

theorem prep_tolerance :
    0<τ ∧ τ≤γ/32 ∧ τ≤1 ∧
    (m:Rat)*τ≤γ/8 ∧ 2*(prepMarks c:Rat)*τ≤γ/8 ∧
    (624/2617)*ticket*τ≤γ/16 ∧
    τ≤paymentTick γ A chart α ρ M m := by
  have g0 := (prep_gamma_budget c0).1
  have g1 := (prep_gamma_budget c0).2.1
  have d := spend_spec g0 ((m:Rat)+2*(prepMarks c:Rat))
  have t := spend_spec g0 (2*ticket)
  have e : 0<paymentTick γ A chart α ρ M m := (spend_spec g0 _).1
  obtain ⟨p,f,a,b,k⟩ := narrow4 (show 0<γ/32 from Rat.mul_pos g0 (Rat.inv_pos.mpr (by decide)))
    d.1 t.1 e
  have n := Rat.natCast_nonneg (a:=m)
  have o := Rat.natCast_nonneg (a:=prepMarks c)
  have r := Rat.le_of_lt (Rat.inv_pos.mpr (prep_first c0).floor)
  have y : 0≤ticket := Rat.mul_nonneg r (Rat.mul_nonneg r (Rat.le_trans (by decide)
    (original_ranges c0).amp))
  have s := d.2 τ (Rat.le_of_lt p) a (m:Rat) (by grind only)
  have z := d.2 τ (Rat.le_of_lt p) a (2*(prepMarks c:Rat)) (by grind only)
  have j := t.2 τ (Rat.le_of_lt p) b (2*((624/2617)*ticket)) (by
    have q := Rat.mul_le_mul_of_nonneg_right (by decide +kernel : (624:Rat)/2617≤1) y
    grind only)
  refine ⟨p,f,?_,by rw [Rat.mul_comm];exact s,by rw [Rat.mul_comm];exact z,?_,k⟩
  · change τ≤_ at f
    simp only [Rat.div_def] at f
    grind only
  · simp only [Rat.div_def] at j ⊢
    grind only

end BHPT.AtomPrep.Decomp.Stage
