module
public import BHPT.PathCaseAActualVolume
public import BHPT.PathCaseAPairAssembly
public import BHPT.AtomDecompItilt

@[expose] public section

namespace BHPT.AtomPrep.AtomDecomposition.Trim
open Coins Nibble Binary Decomp PathCase PinMerge PinColor Parity
variable {g K c n : Nat} {F : Family g} {D : AtomDecomposition F K}
    (Q : D.Trim) (I : D.Installed (hostOrder n))
    {P : (i : Fin g)→BarePacking (F i)} (C : Plans P) (ok : Q.Agrees C)
    {R : Q.body.Expansion} (B : BulkBoard R (hostOrder n) c)

theorem crop_report_count : ((Q.cropOccurrences I).length:Rat)=B.ordinaryEdges := by
  rw [show (Q.cropOccurrences I).length=((List.finRange Q.body.jobs.length).map
      (fun a=>(Q.templates I a).graph.edges.length)).sum from by
        simp only [cropOccurrences,List.length_flatMap,List.length_map]]
  rw [PinColor.cast_sum_nat,List.map_map]
  unfold BulkBoard.ordinaryEdges
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  have j := ((R.origin a).all_internal).length_eq
  change ((Q.body.job a).2.graph.edges.map (Edge.map (R.origin a).embedding)).length=
    (B.job a).graph.edges.length at j
  erw [List.length_map] at j
  exact congrArg (fun m : Nat=>(m:Rat)) j

include I ok in
theorem crop_stock_exact : B.ordinaryEdges+(D.prior.length:Rat)+(debit C:Rat)=(totalEdges F:Rat) := by
  have h := (Q.prior_crop_list I (exteriorOccurrences C) ((Leaf.occurrences_unique F).filter _)
    (fun o=>(Q.alive_iff C ok (o:=o)).symm)).length_eq
  rw [List.length_append] at h
  have e := congrArg (fun m : Nat => (m:Rat)) (debit_identity C)
  rw [←h,Rat.natCast_add,Rat.natCast_add,Q.crop_report_count I B] at e
  grind

include I ok in
theorem crop_volume_upper (stock : Fits n F) (U : Parity.Volume C n)
    (unpinned : U.unpinned=hostBudget n-D.pinMass)
    (prior : D.pinMass≤D.prior.length) :
    B.ordinaryEdges≤(U.ordinary:Rat)+(tipsDue C:Rat) := by
  have h := Q.crop_stock_exact I C ok B
  have u : U.unpinned+D.pinMass=hostBudget n := by
    have x := U.remains
    rw [unpinned] at x ⊢
    exact Nat.sub_add_cancel (by omega)
  have ord : U.ordinary+debit C+tipsDue C=U.unpinned := by
    unfold Parity.Volume.ordinary
    have x := U.room
    omega
  have H := congrArg (fun m : Nat=>(m:Rat)) (congrArg (·+D.pinMass) ord |>.trans u)
  simp only [Rat.natCast_add] at H
  have r := Rat.natCast_le_natCast.mpr prior
  have budget := Rat.natCast_le_natCast.mpr stock.2
  grind

end BHPT.AtomPrep.AtomDecomposition.Trim
