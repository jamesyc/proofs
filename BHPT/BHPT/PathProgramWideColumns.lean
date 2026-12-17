module
public import BHPT.PathProgramPriorVariance
public import BHPT.PhysicalWideTape
public import BHPT.PhysicalCaptureScale

@[expose] public section

/-! One true ordinary color column at each host for the wide one-hop
tariff. The primary root-weight column is a different coefficient and
does not pay this tariff on the same paint tape. -/
namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot FamilyAnchorState NativeAnchorRun SmallMenu
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π δ : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (l0 : 1≤l)
    (c0 : 0<c) (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "r" => A.X.bound.radius
local notation "Qw" => (priorVarianceCap c)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Offer" => (A.offer c0 B T)
local notation "Wt" => (A.S.D.tariff [Hop.both])
include s l0 in
theorem native_wide_fee : A.S.D.Modest Wt (24*N) := by
  have fit (i : Fin g) : (A.deck.batch.family i).order≤N := by
    have g := A.guest_sizes s i
    unfold hostOrder
    omega
  exact modest_short (A.S.uncut_costed l0) A.X.valid.no_hub fit [Hop.both] (by decide)

noncomputable def priorWideTariffColumns : List (BulkColumn N g 5) :=
  A.X.wideColumns (A.native_wide_fee s l0) Offer D₀ A.frame.low D₀ A.incidence SColorScale.ink.ordinaryEdge

include s l0 in
theorem prior_wide_tariff_columns_count : (A.priorWideTariffColumns s l0 c0 B T).length=N := by
  simp [priorWideTariffColumns,Scaffold.wideColumns]

theorem prior_wide_tariff_columns_eligible (a0 : 0<a) (b : Nat) :
    ∀ y∈A.priorWideTariffColumns s l0 c0 B T,
      y.arity+1≤pathSamplerPrice w K c b N a ∧
      y.Calibrated (pathSamplerPrice w K c b N a) ∧ y.Far (rosterHome A.X.hub) (prepRadius A.Z) := by
  have W := (A.sampler_width c0 a0 b).1
  have room : D₀+2≤pathSamplerPrice w K c b N a := by have z := W.wo;omega
  have C := A.X.wide_columns_eligible (A.native_wide_fee s l0) Offer D₀ A.frame.low D₀ A.incidence
    SColorScale.ink.ordinaryEdge _ _ (prepRadius A.Z) s.upper W.bill room
  exact fun y h=>⟨C.2.2.2 y h,C.2.1 y h,C.2.2.1 y h⟩

variable (prices : PathPrices U n a ζ G) (M : BulkSelection (A.offer c0 B T))
set_option quotPrecheck false
local notation "Bank" => (M.namedStock (show (Offer).mask=A.X.actualPinPool A.J.pin.exceptional r from rfl))
variable (d1 : δ≤1) (e1 : A.Z.loss≤1)
    (read : ∀ y∈A.priorWideTariffColumns s l0 c0 B T,y.Read
      (T.bulkPaint A.Z.steps B.scale) M.d M.k M.ω M.σ δ A.Z.loss)

include prices d1 e1 read in
theorem native_wide_drift :
    ∀ y,(Bank).fixedDrift (A.X.pinRow Wt) y≤(Qw:Rat)*(N:Rat) := by
  have H := (primary_floor_ranges c0).2.2.2.2.2.2
  have e : (Paint).bank.scale*(Offer).upper≤8*primaryMax c := by
    change B.bank.scale*primaryMax c≤_
    rw [B.scale]
    exact Rat.mul_le_mul_of_nonneg_right (prices.inflate c0) (Rat.le_trans (by decide) H)
  have bound : 3+96*((Paint).bank.scale*(Offer).upper)≤(Qw:Rat) := by
    unfold priorVarianceCap
    have z := (natCeil_between (3+96*(8*primaryMax c)) (by grind only)).1
    grind only
  exact A.X.wide_drift (A.native_wide_fee s l0) Offer D₀ A.frame.low D₀ A.incidence SColorScale.ink.ordinaryEdge M rfl
    s.upper A.Z.loss_pos e1 d1 bound read
end BHPT.AtomPrep.Parity.PathOpening
