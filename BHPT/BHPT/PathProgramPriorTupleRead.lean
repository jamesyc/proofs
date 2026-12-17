module
public import BHPT.PathProgramPriorEnrollment

@[expose] public section

namespace BHPT.AtomPrep.Parity.PathOpening
open Decomp Decomp.Stage PathCase StageG PinMerge PinColor Coins Nibble TerminalMoments
open AtomDecomposition AtomDecomposition.Scaffold Binary RawThin BulkSnapshot
variable {g n c d h w K k l b : Nat} {F : Family g} {P : (i : Fin g)→BarePacking (F i)}
    {U : Orders c d h} {a ζ ε π : Rat} {G : PColorScale}
    (A : PathOpening U P n w K l k (primaryMax c) ζ ε π)
    (s : NormalStock n F) (c0 : 0<c)
    (stock : hostBudget n≤162*c*bareStock F P)
    (cut : pathFillCutoff w K c≤hostOrder n) (fine : pathTiltSeed c≤h)
    (B : A.X.PathSourceBank A.J G) (T : PColorTargets B.bank G)
    (prices : PathPrices U n a ζ G)
local notation "N" => (hostOrder n)
local notation "r" => A.X.bound.radius
local notation "small" => (prepRadius A.Z)
local notation "α" => (pathAmp c)
local notation "Paint" => (T.bulkPaint A.Z.steps B.scale)
local notation "f" => (PColorTargets.anchorFloor G)
local notation "chart" => (2+f⁻¹)
local notation "Wide" => (pathSamplerPrice w K c b N a)
local notation "Cat" => (A.priorCatalogue s c0 stock cut fine B T prices)
local notation "Writers" => (A.priorWriters s c0 stock cut fine)
local notation "Snapshot" => (A.priorSnapshot B T c0)
local notation "Tuples" => (A.priorTuples s c0 stock cut fine B T prices)


theorem prior_tuple_reads (st : BulkStatus N g) (σ : BulkTape N g 5) (δ e : Rat) (e0 : 0≤e)
    (good : ∀ (t : AtomTupleForecast N g 5), t∈Tuples→
      Box (scoreOf (t.colorRows (Paint).stock st) σ-
        t.predictedTaggedMass (Paint).bank (Paint).rounds (Paint).stock
          (allNativePorts N g) (Paint).keepRate)
        (3*δ+((N^t.free:Nat):Rat)*(t.range*((t.tags.length:Rat)*e)))) :
    (Cat).Sample st σ δ e ∧
    ∀ z,(Snapshot).Heard (hubIncidence (rosterHome A.X.hub)) small z Writers K α δ e st σ := by
  have result := (Cat).path_tuple_split_sample (Snapshot).rate Writers (amp c).1 small st σ δ e good
  exact ⟨result.1,fun z=>(Snapshot).heard _ small z Writers K (amp c).1 e0 (result.2 z)⟩

end BHPT.AtomPrep.Parity.PathOpening
