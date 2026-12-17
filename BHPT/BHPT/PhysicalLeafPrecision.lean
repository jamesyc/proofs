module
public import BHPT.PhysicalLeafColors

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

local notation "ε" => prepEps c0
local notation "ρ" => prepFloor c ε
local notation "σ" => prepSigma c ε
local notation "chart" => TipBook.Tape.chartRate ρ

open Scaffold.Price
local notation "m" => prepMeter c0
local notation "τ" => prepTau c0
local notation "tick" => structureTick chart α ρ M ε m
local notation "base" => pressureTick chart α ρ M ε m
local notation "A₀" => (8+loadMultiple m+loadMultiple m)
local notation "μ" => ((1:Rat)/2)
local notation "peak" => (M+1+M/(4*((1-χ)*(1-χ))))
local notation "weight" => (ρ⁻¹*α)
local notation "fine" => drawTick chart α ρ μ ε A₀ K

def prepBill := min 1 tick
local notation "bill" => prepBill c0

def prepZeta := pinch4 τ σ tick
  (min (spend bill (α^3*ρ⁻¹*M)) (spend τ peak))
local notation "ζ" => prepZeta c0

theorem prep_bill :
    0<bill ∧ bill≤1 ∧ bill≤bankTick chart α ρ ε A₀ ∧ 0<base := by
  have f := prep_first c0
  have a := original_ranges c0
  obtain ⟨t,b,r⟩ := structure_tick f.chart0 a.amp f.floor (Rat.le_of_lt a.m0) f.eps m
  obtain ⟨e,p,q⟩ := narrow2 (by decide : (0:Rat)<1) t
  exact ⟨e,p,Rat.le_trans q b,by grind only⟩

theorem prep_inflation :
    0<ζ ∧ ζ≤σ ∧ ζ≤τ ∧ ζ≤1 ∧ ζ≤tick ∧ ζ*(α^3*ρ⁻¹*M)≤bill/4 ∧ ζ*peak≤τ := by
  have f := prep_first c0
  have a := original_ranges c0
  have t := (structure_tick f.chart0 a.amp f.floor (Rat.le_of_lt a.m0) f.eps m).1
  have d := (prep_bill c0).1
  obtain ⟨p,_,i,_⟩ := prep_tolerance c0
  have x := spend_spec d (α^3*ρ⁻¹*M)
  have y := spend_spec p peak
  obtain ⟨r,w,s⟩ := narrow2 x.1 y.1
  obtain ⟨h,l,b,j,q⟩ := narrow4 p f.sig t r
  have px := x.2 ζ (Rat.le_of_lt h) (Rat.le_trans q w) _ Rat.le_refl
  have py := y.2 ζ (Rat.le_of_lt h) (Rat.le_trans q s) _ Rat.le_refl
  refine ⟨h,b,l,Rat.le_trans l i,j,Rat.le_trans px ?_,Rat.le_trans py ?_⟩
  all_goals simp only [Rat.div_def];grind only

def prepLoad := max (thinFactor tick (linkFactor α ρ μ) ε)
  (primaryWidth τ m (matchingNat α))
local notation "L" => prepLoad c0

def prepWidth :=
  max (1944*c)
    (max ((8+3*loadMultiple m)*L)
    (max (10*L*L)
     (slotStructuralTariff α ρ μ (BulkBoard.edgePrecision ε α ρ A₀/2))))

local notation "W" => prepWidth c0
def prepAtoms := max W (minAtomSize W 1)

theorem prep_envelope :
    1944*c≤W ∧ (8+3*loadMultiple m)*L≤W ∧ (8+loadMultiple m)*L≤W ∧
    10*L*L≤W ∧ slotStructuralTariff α ρ μ (BulkBoard.edgePrecision ε α ρ A₀/2)≤W ∧
    thinFactor tick (linkFactor α ρ μ) ε≤L ∧ primaryWidth τ m (matchingNat α)≤L ∧
    W≤prepAtoms c0 ∧ minAtomSize W 1≤prepAtoms c0 := by
  have H := Nat.le_refl W
  unfold prepWidth at H
  rw [Nat.max_le,Nat.max_le,Nat.max_le] at H
  obtain ⟨j,p,u,y⟩ := H
  exact ⟨j,p,Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) p,u,y,
    Nat.le_max_left ..,Nat.le_max_right ..,Nat.le_max_left ..,Nat.le_max_right ..⟩

local notation "pin" => (PinToll.precision α ρ (inflation (1-χ) ζ*M) bill)

def catalogueSlope (y : Nat) (u o : Rat) :=
  4+(bulkCatalogueBound y u o:Rat)*((2*y+1:Nat):Rat)

def prepDraw (y : Nat) :=
  min (pinch4 (ζ/8) pin base (drawTick chart α ρ μ ε A₀ y))
    (min (spend 1 (catalogueSlope y α ρ)) (χ^3/8))

local notation "π" => prepDraw c0 K

theorem prep_draw :
    0<π ∧ π≤ζ/8 ∧ π≤pin ∧ π≤base ∧ π≤fine ∧
    μ+rowError K α ρ π π+π≤1 ∧ π≤χ^3/8 := by
  have f := prep_first c0
  have a := original_ranges c0
  have z := (prep_inflation c0).1
  have b := prep_bill c0
  have u : 0<1-χ := by have x := a.x1;grind only
  have i : 0≤inflation (1-χ) ζ*M := Rat.mul_nonneg
    (Rat.mul_nonneg (by grind only : (0:Rat)≤1+ζ) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos u u))))
    (Rat.le_of_lt a.m0)
  have p := PinToll.precision_pos (Rat.le_trans (by decide) a.amp) f.floor i b.1
  have e := (draw_tick_spec f.chart0 a.amp f.floor (by decide +kernel : (0:Rat)<μ) f.eps A₀ K).1
  obtain ⟨t,r,k,d,j⟩ := narrow4
    (show 0<ζ/8 from Rat.mul_pos z (Rat.inv_pos.mpr (by decide))) p b.2.2.2 e
  have w := spend_spec (by decide : (0:Rat)<1) (catalogueSlope K α ρ)
  obtain ⟨h,g,mx⟩ := narrow2 w.1
    (show 0<χ^3/8 from Rat.mul_pos (Rat.pow_pos a.x0) (Rat.inv_pos.mpr (by decide)))
  obtain ⟨y,l,o⟩ := narrow2 t h
  refine ⟨y,Rat.le_trans l r,Rat.le_trans l k,Rat.le_trans l d,Rat.le_trans l j,?_,Rat.le_trans o mx⟩
  have cost := w.2 π (Rat.le_of_lt y) (Rat.le_trans o g) _ Rat.le_refl
  unfold catalogueSlope at cost
  unfold rowError
  simp only [Rat.div_def] at cost ⊢
  grind only

end BHPT.AtomPrep.Decomp.Stage
