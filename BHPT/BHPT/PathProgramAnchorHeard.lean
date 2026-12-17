module
public import BHPT.PathProgramNativeReportRows

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c) (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G)
local notation "N" => hostOrder n
local notation "Paint" => T.bulkPaint A.Z.steps B.scale
local notation "seat" => A.working c0 cut s stock fine
local notation "Writers" => A.priorWriters s c0 stock cut fine
local notation "PinP" => A.priorPaint B T
local notation "C₀" => (2+(PColorTargets.anchorFloor G)⁻¹)
local notation "Tuples" => A.priorTuples s c0 stock cut fine B T prices
local notation "Crop" => (A.S.trim A.C A.high A.ok)

/-- All final anchor conditional readings on the original chronology are
from the same pre-enrolled P tuple winner, including masked parent and
ordinary pair reports. The sketch's row budget is evaluated at the
run law 2*C₀⁴/N, not the independent atom-trial envelope. -/
theorem prior_native_report_quotes_from_heard (H : BulkBoard A.R N 5)
    (paint : H.paint=Paint) (ink : H.ink=SColorScale.ink) (roster : H.bank.roster=A.X.hub)
    (reach : H.reach=A.X.bound.radius) (palette : H.sparse=A.X.scaffoldPalette)
    (rate : H.p=(seat).p) (laws : ∀ a,(H.cell a).source=(seat).law a) (high : H.amp=pathAmp c)
    {d j m : Nat} {δ e : Rat}
    (heard : ∀ z,(A.priorSnapshot B T c0).Heard (hubIncidence (rosterHome A.X.hub))
      (prepRadius A.Z) z Writers K (pathAmp c) δ e H.status H.tape)
    (js : ∀ i,(A.X.occupied i).length+(A.X.bound.fixedDegree+1)^A.X.bound.radius≤j)
    (ms : ∀ z,(oldNeighbors A.X.skeletonEdges z).length+1≤m)
    (room : fullError N C₀ δ e j m*(N:Rat)+(d:Rat)*C₀^4≤(N:Rat)/2)
    (thin : H.Sparse) :
    ∀ i,H.AllRows (PinP) (prepRadius A.Z) d i (2*C₀^4/(N:Rat))
      (BulkBoard.quoteCost N C₀ H.amp δ e d j m H.radius (2*C₀^4/(N:Rat))) := by
  let z : Fin N := ⟨0,Nat.succ_pos _⟩
  have hq : hubIncidence (rosterHome A.X.hub)=H.geometry := by
    change _=hubIncidence (rosterHome H.bank.roster)
    rw [roster]
  have act : ∀ x y,y∉H.gate.banned (.inl x)→(PinP).queryEdge x y=true := by
    intro x y live
    apply T.path_anchor_active A.Z.steps B.scale A.priorBase A.X A.X.bound.radius x y
    change y∉(H.sparse.ground H.bank.roster H.reach).banned (.inl x) at live
    rwa [palette,roster,reach] at live
  exact H.path_quoted_from_same_heard Writers (A.priorSnapshot B T c0) (heard z)
    paint.symm (congrArg BulkInk.ordinaryEdge ink).symm hq high.symm rate.symm rfl rfl A.prior_base_sum
    (A.prior_pin_library_listed s c0 stock cut fine H rate laws).2 act
    (fun i=>Nat.le_trans (T.path_anchor_slot_loss A.Z.steps B.scale A.priorBase A.X i) (js i))
    (fun x=>Nat.le_trans (T.path_anchor_edge_loss A.Z.steps B.scale A.priorBase A.X x _ (Nat.le_refl _)) (ms x))
    (fun x=>H.ball thin (.inl x)) room

end BHPT.AtomPrep.Parity.PathOpening
