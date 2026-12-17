module
public import BHPT.PathProgramPriorColumns
public import BHPT.PathCaseAOldPairBudget

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (l0 : 1≤l) (c0 : 0<c)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => (hostOrder n)
local notation "Q" => (2*hubQuota w K N)
local notation "Ord" => SColorScale.ink.ordinaryEdge
local notation "Offer" => (A.offer c0 B T)
local notation "fee" => (modest_short (A.S.uncut_costed l0) A.S.sound.no_hub (A.deck.batch.orders s) [] (by decide))
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)

def priorVarianceCap (c : Nat) : Nat := natCeil (3+96*(8*primaryMax c))

/-- Charge the entire original tariff here, not the trimmed primary
portion. This replaces the growing roster-quotient proxy by a constant. -/
noncomputable def priorVarianceColumns : List (BulkColumn N g 5) :=
  A.X.wideColumns fee Offer Q A.frame.low Q A.incidence Ord

local notation "Rows" => (A.priorVarianceColumns s l0 c0 B T)

theorem prior_variance_count : (Rows).length=N := by
  simp [priorVarianceColumns,Scaffold.wideColumns]

variable (a0 : 0<a)
local notation "Wide" => (pathSamplerPrice w K c b N a)

include a0 in
theorem prior_variance_eligible :
    ∀ y∈Rows,y.arity+1≤Wide ∧ y.Calibrated Wide ∧ y.Far (rosterHome A.X.hub) (prepRadius A.Z) := by
  have J := (A.sampler_width c0 a0 b).1
  have p := A.X.wide_columns_eligible fee Offer Q A.frame.low Q A.incidence Ord
    Wide Wide (prepRadius A.Z) s.upper J.bill (by have t := J.wo;omega)
  exact fun y m=>⟨p.2.2.2 y m,p.2.1 y m,p.2.2.1 y m⟩

theorem prior_variance_basis (prices : PathPrices U n a ζ G) (M : BulkSelection (A.offer c0 B T))
    {δ e : Rat} (e0 : 0≤e) (e1 : e≤1) (δ1 : δ≤1)
    (read : ∀ y∈A.priorVarianceColumns s l0 c0 B T,
      y.Read (T.bulkPaint A.Z.steps B.scale) M.d M.k M.ω M.σ δ e) :
    (M.namedStock rfl).DriftBasis (A.X.pinRow (A.S.D.tariff [])) (priorVarianceCap c) := by
  have f := (primary_floor_ranges c0).2.2.2.2.2.2
  have cap := prices.inflate c0
  have h0 : 0≤3+96*(8*primaryMax c) := by grind only
  obtain ⟨h,_⟩ := natCeil_between (3+96*(8*primaryMax c)) h0
  have fit : 3+96*((Paint).bank.scale*(Offer).upper)≤(priorVarianceCap c:Rat) := by
    have t : (Paint).bank.scale*(Offer).upper≤8*primaryMax c := by
      change B.bank.scale*primaryMax c≤_
      rw [B.scale]
      exact Rat.mul_le_mul_of_nonneg_right cap (by grind only)
    unfold priorVarianceCap
    grind only
  left
  intro y
  have drift := A.X.wide_drift fee Offer Q A.frame.low Q A.incidence Ord M rfl s.upper e0 e1 δ1 fit read y
  change (M.namedStock rfl).fixedDrift (A.X.pinRow (A.S.D.tariff [])) y≤_ at drift
  apply Rat.le_trans drift
  have q : 0≤(priorVarianceCap c:Rat)*(N:Rat) := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  grind only

end BHPT.AtomPrep.Parity.PathOpening
