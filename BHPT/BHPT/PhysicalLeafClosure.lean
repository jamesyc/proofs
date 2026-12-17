module
public import BHPT.PhysicalLeafDraw
public import BHPT.SolStageTerminalCanonical
public import BHPT.SolStageTerminalGeometryPack

@[expose] public section
namespace BHPT.AtomPrep.Decomp.Stage
open FamilyAnchorState.NativeAnchorRun PinMerge PinColor Coins Nibble FamilyAnchorState AtomDecomposition BulkSnapshot Binary Expansion TerminalMoments SmallMenu PinSample
variable {g n c : Nat} {F : Family g}

variable {c0 : 0<c}
local notation "v" => (hostOrder n)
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


local notation "bill" => prepBill c0
local notation "ζ" => prepZeta c0
local notation "L" => prepLoad c0
local notation "W" => prepWidth c0
local notation "K" => prepAtoms c0
local notation "π" => prepDraw c0 K
local notation "H" => prepCoeff W K
local notation "Q" => 2*hubQuota W K v
local notation "D" => prepMask W K v
local notation "pair" => topCut W K v
local notation "coeff" => 3*scaleIndex K m (prepMarks c) H α ρ chart M
local notation "maxRate" => max weight (ρ⁻¹*α^2)

namespace SourceTape
variable {S : Stage F (prepAtoms c0) (prepWidth c0) 1 (hostOrder n)} {X : S.uncut.Scaffold (hostOrder n)} {crop : S.Crops}
    {R : (S.result crop).Expansion} {J : TipBook R X n}
    {C : SColorScale} {B : X.SourceDegreeBank J.book C} {T : TipBook.Tape J B.bank C}
    {Z : PocketMerge} (U : S.SourceTape X crop (J:=J) (B:=B) T Z c (prepDraw c0 (prepAtoms c0)) (prepEps c0) (prepZeta c0))
local notation "r" => X.bound.radius
local notation "t" => Z.steps
local notation "d" => Z.reach
local notation "k" => prepRadius Z
local notation "small" => (S.costed crop (Nat.le_refl 1))
local notation "pow" => (2^Z.steps:Nat)
local notation "formal" => ((Q:Nat):Rat)

include c0 U
set_option maxHeartbeats 1800000


local notation "tag" => (0:Fin 5)


theorem pack (G : PrepGates c0 v) (s : NormalStock n F)
    (height : prepTerminalGeometryCutoff c0≤v) : Nonempty (Packing n F) := by
  have fit : Fits n F := ⟨s.bounded,Nat.le_of_eq s.full⟩
  obtain ⟨Y,MR,paid⟩ := U.full_draw G s fit
  have geo := prep_terminal_geometry c0 S X crop T U height
  have sizes := U.paid_size G
  have tp := (prep_tolerance c0).1
  have gains : 1-π≤((2^t:Nat):Rat)*Z.lo^t := by
    have g := Z.gain
    have z := U.loss
    grind only
  exact S.pack_from_terminal_geometry crop X T t B.scale U.protect r Q D α (original_ranges c0).amp
    U.rate U.roster_cap U.thin U.actualOffer (exp:=3) small (U.public_ledger G s) fit Q U.low tag
    U.floor_le_one k ⟨0,J.v0⟩ d π π π μ Y MR.base (U.incoming G)
    (prep_star_ranges (original_ranges c0)).1 tp (U.actual_pressure G) (U.residual G) U.quota U.leaf
    paid MR Z.lo Z.keep_low Z.keep_high Z.lo_pos Z.lo_fit gains H 10 0 0 ((K+1:Nat):Rat)
    Rat.le_refl tp sizes.1 sizes.2 (Nat.le_trans (by decide) G.minOrder)
    U.sparse (S.caps crop) s.full γ geo

end SourceTape

/-- Explicit host-order threshold for the S branch, at arbitrary
fixed inverse density c. It includes the actual bulk matching,
two protected tests, all-way pressure calibration and endgame. -/
def leafParentCutoff (c : Nat) (p : 0<c) : Nat :=
  max (prepHostCutoff p) (prepTerminalGeometryCutoff p)

/-- The entire leaf-parent branch. The family and density are the
only combinatorial hypotheses. No scaffold, random run, regularity
properties or auxiliary degree bounds are supplied as assumptions. -/
theorem pack_leaf_parents (s : NormalStock n F) (c0 : 0<c)
    (supply : hostBudget n≤162*c*leafStock F)
    (height : leafParentCutoff c c0≤hostOrder n) : Nonempty (Packing n F) := by
  obtain ⟨h,e⟩ := Nat.max_le.mp height
  have a := prep_first c0
  have B := prep_gates c0 h
  obtain ⟨wC,_,_,_,_,_,_,_,capacity⟩ := prep_envelope c0
  obtain ⟨zp,zu,_⟩ := prep_inflation c0
  obtain ⟨S,X,Z,crop,R,J,C,O,T,Q₁⟩ :=
    source_tape (prep_draw («K»:=prepAtoms c0) c0).1 s c0 wC (Nat.le_refl _) capacity
      supply a.eps a.ceiling zp zu B.tape
  exact Q₁.pack B s e

end BHPT.AtomPrep.Decomp.Stage
