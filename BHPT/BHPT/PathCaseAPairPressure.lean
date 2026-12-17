module
public import BHPT.PathCaseAPairColumnStock
public import BHPT.PathCaseAPairAssembly
public import BHPT.PathCaseANormalHeadroom

@[expose] public section

/-! The tested two-shore column and the arrival receipt are added before
charging the common physical edge. No independent draw or marked-slot
omission is used in this upper estimate. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g→Nat} (B : BulkBoard R v c) (M : B.Changes)

local notation "mark" => (fun a x=>SpurChain.marked (M a) x)

theorem path_native_report_read (f : Edge v) (v0 : 0<v)
    {ρ A : Rat} (supply : InkSupply B.paint B.ink B.ground ρ) (ρ0 : 0<ρ) (A0 : 0≤A)
    (cap : ∀ i y z,B.readSeat.pathPairInterior mark i y z≤A*(v:Rat))
    (d : Nat) (k : BulkKeep v g) (ω : PlanAddress (bulkPlanSize B.paint k)→Bool)
    (same : B.status=BulkGauge.state B.paint d k ω) (δ e : Rat) (e0 : 0≤e)
    (read : ∀ L∈PathInteriorProbe.menu B.ground B.paint B.ink B.readSeat mark supply ρ0 A0 v0 cap,
      L.Read B.paint d k ω B.tape δ e) :
    ((List.finRange g).map fun i=>B.pathReportInterior M i f.low f.high).sum≤
      ((List.finRange g).map fun i=>B.readSeat.pathPairInterior mark i f.low f.high).sum+
        ((v:Rat)^2)*(3*δ+(g:Rat)*(2*PathInteriorProbe.amplitude v A ρ)*e) := by
  let y := f.low
  let z := f.high
  let L := List.finRange g
  let u := (v:Rat)^2
  let p : Fin g→Rat := fun i=>B.pathReportInterior M i y z
  let q : Fin g→Rat := fun i=>B.readSeat.pathPairInterior mark i y z
  have h := PathInteriorProbe.upper B.ground B.paint B.ink B.readSeat mark y z _
    (PathInteriorProbe.amplitude_nonneg ρ0 A0 v0)
    (fun i=>PathInteriorProbe.coefficient B.ground B.paint B.ink B.readSeat mark supply ρ0 A0 v0 y z i (cap i y z))
    supply ρ0 d k ω B.tape δ e e0
    (read _ (PathInteriorProbe.menu_mem B.ground B.paint B.ink B.readSeat mark supply ρ0 A0 v0 cap y z))
  rw [←same] at h
  rw [List.map_congr_left (fun i _=>B.path_row_present M y z i)] at h
  change (L.map fun i=>p i/u).sum≤(L.map fun i=>q i/u).sum+_ at h
  have u0 : 0<u := Rat.pow_pos (Rat.natCast_pos.mpr v0)
  have unscale (a : Fin g→Rat) : u*(L.map fun i=>a i/u).sum=(L.map a).sum := by
    rw [←rat_sum_map_scale]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt u0)]
  have res := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt u0)
  rwa [Rat.mul_add,unscale,unscale] at res

theorem path_signed_measure_read (f : Edge v) (p I H x : Rat)
    (inside : ((List.finRange g).map fun i=>B.pathReportInterior M i f.low f.high).sum≤
      ((List.finRange g).map fun i=>B.readSeat.pathPairInterior mark i f.low f.high).sum+I)
    (arrival : (v:Rat)*(B.arrivalMeasure f.low f.high+B.arrivalMeasure f.high f.low)≤p+H)
    (ideal : ((List.finRange g).map fun i=>B.readSeat.pathPairInterior mark i f.low f.high).sum+
      p≤(v:Rat)^2*x) :
    B.pathReportMeasure M f≤(v:Rat)^2*x+(I+H) := by
  unfold pathReportMeasure
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
