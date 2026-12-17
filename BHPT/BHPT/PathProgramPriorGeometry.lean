module
public import BHPT.PathProgramSampler
public import BHPT.PathCaseAOldChargeColumns
public import BHPT.PathCaseAPrePaintMenu
public import BHPT.PhysicalHubInvoice
public import BHPT.TerminalPhysicalDyadic

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
local notation "N" => hostOrder n
local notation "D₀" => (2*hubQuota w K (hostOrder n))
local notation "Crop" => (A.S.trim A.C A.high A.ok)

variable (s : NormalStock n F) (l0 : 1≤l)
include A s l0 in
theorem prior_geometry (lv : 16≤(N).log2) :
    (∀ i x,x∈((Crop).body i).newOrder→x∉((Crop).body i).old) ∧
    A.S.D.Modest (A.S.D.tariff [.direct]) (24*N) ∧
    A.S.D.Modest A.R.primaryWeight (24*N) ∧
    A.S.D.RowPrice (A.S.D.tariff []) N N (5*K) (12*N) ∧
    A.S.D.RowPrice (A.S.D.tariff [.direct]) N (N*N) 24 48 := by
  have v0 : 0<N := Nat.succ_pos _
  have base := A.S.uncut_costed l0
  have crop := A.S.costed A.C A.high A.ok l0
  have fit := A.deck.batch.orders s
  have nh := A.S.sound.no_hub
  refine ⟨?_,modest_short base nh fit [.direct] (by decide),
    A.X.primary_modest A.R base crop (Crop).recrop v0 fit,
    paired_source_price base fit nh s.upper v0 A.S.cap A.frame.sc.sparse,
    group_price base fit nh s.upper v0 lv [.direct] (by decide)⟩
  intro i x h
  exact (A.S.sound i).new_not_old h

variable (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
local notation "f" => (PColorTargets.anchorFloor G)
local notation "chart" => (2+f⁻¹)

def priorBase : Fin N→Rat := (A.J.law none).first

theorem prior_base_bounds (c0 : 0<c) (z : Fin N) : 0≤A.priorBase z ∧ A.priorBase z≤2 := by
  have v := A.J.marginals none z (A.J.normal_all z)
  have p := (primary_floor_ranges c0).2.2.2.2.1
  change 0≤(A.J.law none).first z ∧ (A.J.law none).first z≤2
  exact ⟨Rat.le_trans (Rat.le_of_lt p) v.1, Rat.le_trans v.2.1 (by grind only)⟩

theorem prior_base_sum : anchorSum A.priorBase=(N:Rat) :=
  (A.J.law none).first_sum

noncomputable def priorPaint :=
  T.pathActualAnchor A.Z.steps B.scale A.priorBase A.X

noncomputable def priorSnapshot (c0 : 0<c) : BulkSnapshot (T.bulkPaint A.Z.steps B.scale) (A.priorPaint B T)
    SColorScale.ink.ordinaryEdge G.physicalKeep chart f :=
  T.pathActualSnapshot A.Z.steps B.scale A.priorBase A.X (Nat.succ_pos _) (A.prior_base_bounds c0)

theorem prior_floor_small (c0 : 0<c) (prices : PathPrices U n a ζ G) : f≤1 := by
  have d := (primary_floor_ranges c0).2.2.2.2.2.1
  have low : f≤G.δ/2 := by unfold PColorTargets.anchorFloor;split <;> grind only
  rw [prices.delta] at low
  simp only [Rat.div_def] at low
  grind only

end BHPT.AtomPrep.Parity.PathOpening
