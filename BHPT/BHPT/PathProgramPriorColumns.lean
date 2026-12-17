module
public import BHPT.PathProgramPriorGeometry

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (l0 : 1≤l) (lv : 16≤(hostOrder n).log2)
    (c0 : 0<c) (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "Crop" => (A.S.trim A.C A.high A.ok)
local notation "prices'" => (A.prior_geometry s l0 lv)
local notation "f" => (PColorTargets.anchorFloor G)
local notation "chart" => (2+f⁻¹)
local notation "Ord" => SColorScale.ink.ordinaryEdge
local notation "Offer" => (A.offer c0 B T)
local notation "Cut" => (A.S.costed A.C A.high A.ok l0)
local notation "Uncut" => (A.S.uncut_costed l0)
local notation "Snapshot" => (A.priorSnapshot B T c0)
variable (prices : PathPrices U n a ζ G)

include prices in
theorem path_prior_floor_le : pathFloor c a≤f := by
  rw [←prices.floor]
  have r := G.joint_floor
  unfold PColorTargets.anchorFloor
  split <;> grind only

private theorem inverse_anti {x y : Rat} (x0 : 0<x) (le : x≤y) : y⁻¹≤x⁻¹ := by
  have y0 : 0<y := by grind only
  apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos x0 y0)
  have e := Rat.inv_mul_cancel y (Rat.ne_of_gt y0)
  have cancelX := Rat.inv_mul_cancel x (Rat.ne_of_gt x0)
  grind only

noncomputable def priorColumns : List (BulkColumn N g 5) :=
  A.X.pathPriorColorMenu (A.priorPaint B T) Snapshot Cut Uncut (Crop).recrop (prices').2.1 (prices').1
    (A.deck.batch.orders s) Offer (prices').2.2.1 D₀ A.frame.low D₀ A.incidence Ord
    (prior_floor_small c0 prices)

noncomputable def priorLinks : List (BulkColumn N g 5) :=
  A.S.pathLinkColumns A.X Offer D₀ A.frame.low D₀ A.incidence Ord

local notation "Prior" => (A.priorColumns s l0 lv c0 B T prices)
local notation "Links" => (A.priorLinks c0 B T)

theorem prior_columns_count : (Prior).length≤5*N+N*A.X.hub.length :=
  A.X.path_prior_menu_count (A.priorPaint B T) Snapshot Cut Uncut (Crop).recrop (prices').2.1 (prices').1
    (A.deck.batch.orders s) Offer (prices').2.2.1 D₀ A.frame.low D₀ A.incidence Ord
    (prior_floor_small c0 prices)

include s in
theorem prior_hubs_count (v2 : 2≤N) : A.X.hub.length≤N^3 :=
  unique_hub_count A.X.hub A.X.hub_key_nd v2 s.upper

variable (a0 : 0<a)
local notation "Wide" => (pathSamplerPrice w K c b N a)

include a0 in
theorem prior_columns_eligible :
    ∀ y∈Prior,y.Calibrated Wide ∧ y.Far (rosterHome A.X.hub) (prepRadius A.Z) ∧ y.arity+1≤Wide := by
  have W := (A.sampler_width c0 a0 b).1
  have low := inverse_anti (path_floor_pos c0 a0) (path_prior_floor_le prices)
  have chartLe : chart≤pathChart c a := by unfold pathChart TipBook.Tape.chartRate;grind only
  have chart0 : 0≤chart :=
    Rat.add_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr PColorTargets.anchor_floor_pos))
  have mono (j : Nat) : chart^j≤(pathChart c a)^j := by
    induction j with
    | zero => rw [Rat.pow_zero,Rat.pow_zero]; exact Rat.le_refl
    | succ j ih =>
      rw [Rat.pow_succ,Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih chart0)
        (Rat.mul_le_mul_of_nonneg_left chartLe (Rat.pow_nonneg (Rat.le_trans chart0 chartLe)))
  have mul := mono 2
  have pow := mono 4
  have x := Rat.mul_le_mul_of_nonneg_left mul (by decide : (0:Rat)≤2)
  have z := Rat.mul_le_mul_of_nonneg_left pow (by decide : (0:Rat)≤24)
  have y := Rat.mul_le_mul_of_nonneg_left z (Rat.natCast_nonneg (a:=2*A.X.gateWidth))
  have t := Rat.mul_le_mul_of_nonneg_left low (Rat.natCast_nonneg (a:=D₀))
  exact A.X.path_prior_menu_eligible (A.priorPaint B T) Snapshot Cut Uncut (Crop).recrop (prices').2.1 (prices').1
    (A.deck.batch.orders s) Offer (prices').2.2.1 D₀ A.frame.low D₀ A.incidence Ord
    (prior_floor_small c0 prices) Wide Wide (prepRadius A.Z) s.upper
    (Nat.le_of_eq A.frame.radius.symm)
    (T.path_anchor_far A.Z.steps B.scale A.priorBase A.X (Nat.le_of_eq A.frame.radius.symm))
    (by have d := W.rad;omega) W.bill (Rat.le_trans x W.paint) (Rat.le_trans y W.base)
    (Rat.le_trans t W.link) (by have t := W.wo;omega) W.wg (Nat.le_trans (by decide) W.low)

include s a0 in
theorem prior_links_eligible :
    (Links).length=N ∧ (∀ y∈Links,y.Calibrated Wide ∧
      y.Far (rosterHome A.X.hub) (prepRadius A.Z) ∧ y.arity+1≤Wide) := by
  have W := (A.sampler_width c0 a0 b).1
  exact A.S.path_link_columns_ready A.X Offer D₀ A.frame.low D₀ A.incidence Ord
    Wide Wide (prepRadius A.Z) s.upper W.degree (by have h := W.wo;omega)

end BHPT.AtomPrep.Parity.PathOpening
