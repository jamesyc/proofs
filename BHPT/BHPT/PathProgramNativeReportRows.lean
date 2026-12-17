module
public import BHPT.PathProgramPriorPinLibrary
public import BHPT.PathCaseAReportHeard
public import BHPT.PathProgramPriorTupleRead
public import BHPT.PathCaseAPrimaryIdeal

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

theorem prior_native_report_base (H : BulkBoard A.R N 5)
    (law : ∀ a,(H.cell a).source=(seat).law a) (i : Fin g) : H.NewBase (PinP) i := by
  have e := (primary_floor_ranges c0).2.2.2.2
  have q : 0<primaryMin c/2 := Rat.mul_pos e.1 (Rat.inv_pos.mpr (by decide))
  have one : primaryMin c/2≤1 := by have := e.2.1; simp only [Rat.div_def]; grind only
  have m1 : 1≤primaryMax c+primaryMin c/2 := by have := e.2.2; grind only
  have el : ∀ t,(H.cell t).source=(A.tiltBook c0 cut s stock fine).cutLaw _ q one m1 (A.R.pinType A.X t) :=
    law
  intro t m x primary fresh
  apply A.X.path_new_base A.R H A.J _ (A.tiltBook c0 cut s stock fine) q one m1 el (fun _=>rfl)
    (fun j _ a=>(A.S.sound j).new_not_old a) i t m x primary fresh

/-- All final anchor conditional readings on the original chronology are
from the same pre-enrolled P tuple winner, including masked parent and
ordinary pair reports. The sketch's row budget is evaluated at the
run law 2*C₀⁴/N, not the independent atom-trial envelope. -/
theorem prior_native_report_quotes (H : BulkBoard A.R N 5)
    (paint : H.paint=Paint) (ink : H.ink=SColorScale.ink) (roster : H.bank.roster=A.X.hub)
    (reach : H.reach=A.X.bound.radius) (palette : H.sparse=A.X.scaffoldPalette)
    (rate : H.p=(seat).p) (laws : ∀ a,(H.cell a).source=(seat).law a) (high : H.amp=pathAmp c)
    {d j m : Nat} {δ e : Rat} (e0 : 0≤e)
    (read : ∀ t∈Tuples,
      Box (scoreOf (t.colorRows (Paint).stock H.status) H.tape-
        t.predictedTaggedMass (Paint).bank (Paint).rounds (Paint).stock
          (allNativePorts N g) (Paint).keepRate)
        (3*δ+((N^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e))))
    (js : ∀ i,(A.X.occupied i).length+(A.X.bound.fixedDegree+1)^A.X.bound.radius≤j)
    (ms : ∀ z,(oldNeighbors A.X.skeletonEdges z).length+1≤m)
    (room : fullError N C₀ δ e j m*(N:Rat)+(d:Rat)*C₀^4≤(N:Rat)/2)
    (thin : H.Sparse) :
    ∀ i,H.AllRows (PinP) (prepRadius A.Z) d i (2*C₀^4/(N:Rat))
      (BulkBoard.quoteCost N C₀ H.amp δ e d j m H.radius (2*C₀^4/(N:Rat))) := by
  have l := (A.prior_tuple_reads s c0 stock cut fine B T prices H.status H.tape δ e e0 read).2
  let z : Fin N := ⟨0,Nat.succ_pos _⟩
  have hq : hubIncidence (rosterHome A.X.hub)=H.geometry := by
    change _=hubIncidence (rosterHome H.bank.roster)
    rw [roster]
  have act : ∀ x y,y∉H.gate.banned (.inl x)→(PinP).queryEdge x y=true := by
    intro x y live
    apply T.path_anchor_active A.Z.steps B.scale A.priorBase A.X A.X.bound.radius x y
    change y∉(H.sparse.ground H.bank.roster H.reach).banned (.inl x) at live
    rwa [palette,roster,reach] at live
  exact H.path_quoted_from_same_heard Writers (A.priorSnapshot B T c0) (l z)
    paint.symm (congrArg BulkInk.ordinaryEdge ink).symm hq high.symm rate.symm rfl rfl A.prior_base_sum
    (A.prior_pin_library_listed s c0 stock cut fine H rate laws).2 act
    (fun i=>Nat.le_trans (T.path_anchor_slot_loss A.Z.steps B.scale A.priorBase A.X i) (js i))
    (fun x=>Nat.le_trans (T.path_anchor_edge_loss A.Z.steps B.scale A.priorBase A.X x _ (Nat.le_refl _)) (ms x))
    (fun x=>H.ball thin (.inl x)) room

end BHPT.AtomPrep.Parity.PathOpening
