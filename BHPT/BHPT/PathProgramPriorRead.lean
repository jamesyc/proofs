module
public import BHPT.PathProgramPriorEnrollment
public import BHPT.PathProgramPriorFixed

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (l0 : 1≤l) (lv : 16≤Nat.log2 (hostOrder n))
    (c0 : 0<c) (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G)
local notation "N" => (hostOrder n)
local notation "D₀" => (2*hubQuota w K N)
local notation "Crop" => (A.S.trim A.C A.high A.ok)
local notation "price" => (A.prior_geometry s l0 lv)
local notation "f" => (PColorTargets.anchorFloor G)
local notation "Ord" => SColorScale.ink.ordinaryEdge
local notation "Offer" => (A.offer c0 B T)
local notation "Cut" => (A.S.costed A.C A.high A.ok l0)
local notation "Uncut" => (A.S.uncut_costed l0)
local notation "Snapshot" => (A.priorSnapshot B T c0)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "Prior" => (A.priorColumns s l0 lv c0 B T prices)

theorem prior_read (M : BulkSelection (A.offer c0 B T)) (δ : Rat)
    (r : ∀ y∈A.priorColumns s l0 lv c0 B T prices,
      y.Read (T.bulkPaint A.Z.steps B.scale) M.d M.k M.ω M.σ δ A.Z.loss) :
    (∀ z,((Offer).incomingColumn D₀ A.incidence Ord z).Read Paint M.d M.k M.ω M.σ δ A.Z.loss) ∧
    (∀ u∈A.X.wideColumns (price).2.2.1 Offer D₀ A.frame.low D₀ A.incidence Ord,
      u.Read Paint M.d M.k M.ω M.σ δ A.Z.loss) ∧
    (∀ z,(A.R.originalPrimarySlotColumn (A.priorPaint B T) z Snapshot Cut (price).1
      (A.deck.batch.orders s)).Read Paint M.d M.k M.ω M.σ δ A.Z.loss) ∧
    (∀ z b,(A.X.spineColumn (A.priorPaint B T) z Snapshot Uncut (Crop).recrop A.R Cut
      (price).2.1 b).Read Paint M.d M.k M.ω M.σ δ A.Z.loss) ∧
    (∀ z h,(A.priorPaint B T).staticSlot h.val.guest z=true→
      (Snapshot).tested (prior_floor_small c0 prices) z M h δ A.Z.loss) := by
  exact A.X.path_prior_color_reads (A.priorPaint B T) Snapshot Cut Uncut (Crop).recrop
    (price).2.1 (price).1 (A.deck.batch.orders s) Offer (price).2.2.1 D₀ A.frame.low D₀ A.incidence Ord
    (prior_floor_small c0 prices) M Prior (fun _ m=>m) r

end BHPT.AtomPrep.Parity.PathOpening
