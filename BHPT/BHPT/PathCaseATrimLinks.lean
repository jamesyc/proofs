module
public import BHPT.TerminalOrdinaryDefect

@[expose] public section

namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} (B : BulkBoard R v c)

private theorem cast_if (m : Prop) [Decidable m] (a : Nat) :
    ((if m then a else 0 : Nat):Rat)=if m then (a:Rat) else 0 := by
  by_cases h : m <;> simp [h]

-- On a trim the link ledger is unchanged even though the original
-- leaf-terminal Sound contract no longer applies to a path interior.
theorem secondary_total_of_link_sum (cost : D.Costed w v limit)
    (links : ∀ i,((D i).anchors.map (D i).linkDegree).sum=2*(D i).linkCount) :
    ((List.finRange D.jobs.length).map (fun a => ((B.job a).graph.edges.length:Rat))).sum ≤
    ((List.finRange D.jobs.length).map (fun a => (RootedBulk.ordinarySize (S:=B.job a):Rat))).sum +
      2*(((List.finRange g).map fun i => (D i).linkCount).sum:Rat) := by
  have dual := rat_sum_map_le (List.finRange v) (fun y => (B.duals y:Rat))
    (fun y => (B.hostLedger y (fun i => (D i).linkDegree):Rat))
    (fun y _ => Rat.natCast_le_natCast.mpr (R.dual_ports cost B.label y))
  rw [B.duals_total] at dual
  have total := B.hostLedger_total (fun i => (D i).linkDegree)
  have a := rat_sum_map_le (List.finRange D.jobs.length)
    (fun j => ((B.job j).graph.edges.length:Rat))
    (fun j => (RootedBulk.ordinarySize (S:=B.job j):Rat)+
      if 2≤(B.job j).fixed then ((B.job j).fixed:Rat) else 0) (fun j _ => by
      have e := ((B.cell j).root.split_edges.length_eq)
      simp only [List.length_append,List.length_map,List.length_finRange] at e
      change (B.job j).inside.length+(B.job j).fixed=(B.job j).graph.edges.length at e
      rw [←e,RootedBulk.ordinarySize]
      rw [←cast_if,←Rat.natCast_add]
      apply Rat.natCast_le_natCast.mpr
      split <;> split <;> omega)
  rw [rat_sum_map_add] at a
  have sep : ((List.finRange g).map fun i => (((D i).anchors.map (D i).linkDegree).sum:Rat)).sum
      = 2*(((List.finRange g).map fun i => (D i).linkCount).sum:Rat) := by
    rw [List.map_congr_left (fun i _ => congrArg (fun x : Nat => (x:Rat)) (links i))]
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,rat_sum_map_scale,PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  have u : ((List.finRange g).map fun i =>
    (((D i).anchors.map (D i).linkDegree).sum:Rat)).sum =
      ((List.finRange g).map fun i => ((D i).anchors.map fun x => ((D i).linkDegree x:Rat)).sum).sum := by
    simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  rw [u] at sep
  rw [←sep]
  exact Rat.le_trans a (Rat.add_le_add_left.mpr (Rat.le_trans dual total))

theorem uncolored_defect_of_link_sum (cost : D.Costed w v limit)
    (links : ∀ i,((D i).anchors.map (D i).linkDegree).sum=2*(D i).linkCount)
    (y : Fin v) (q : Fin v→Rat) (M : Rat) (q0 : 0≤anchorSum q) (qcap : ∀ z,q z≤M)
    (bad : Fin D.jobs.length→Fin v→Bool)
    (sym : ∀ a z,bad a z=false→(B.cell a).source.joint (y,z)+(B.cell a).source.joint (z,y)=2*q z) :
    (B.ordinaryEdges-linkCharge D)*(2*anchorSum q) - 2*M*B.damagedRoles bad ≤
      (v:Rat)*(B.uncoloredDegree y+B.sourcePlan (fun _ => 1) y) := by
  let e := fun a : Fin D.jobs.length => (RootedBulk.ordinarySize (S:=B.job a):Rat)
  have h := rat_sum_map_le (List.finRange D.jobs.length)
    (fun a => e a*(2*anchorSum q)-2*M*(e a*(((List.finRange v).filter (bad a)).length:Rat)))
    (fun a => (v:Rat)*(((List.finRange (B.job a).free).map fun i =>
      (localDegree (B.job a) i:Rat)*(B.cell a).root.firstMass (B.cell a).trials y i).sum+
      if 0<(B.job a).fixed then (B.cell a).source.first y else 0))
    (fun a _ => by
      have l := B.local_flux_loss q M qcap a y (bad a) (sym a)
      have qn : 0≤e a := Rat.natCast_nonneg
      have j := Rat.mul_le_mul_of_nonneg_left l (Rat.mul_nonneg qn (by decide : (0:Rat)≤2))
      apply Rat.le_trans _ ((B.cell a).root.degree_ideal (B.cell a).trials y (B.cell a).incident (B.localFlux a y) (fun z => by
        unfold localFlux
        have u := Rat.mul_inv_cancel 2 (by decide)
        simp only [Rat.div_def]
        grind))
      grind)
  rw [rat_sum_map_sub,rat_sum_map_scale,rat_sum_map_scale,rat_sum_map_add] at h
  rw [B.uncolored_jobs]
  unfold sourcePlan
  simp only [Rat.mul_one]
  apply Rat.le_trans _ h
  rw [show (fun a : Fin D.jobs.length => e a*(2*anchorSum q))=
    (fun a => (2*anchorSum q)*e a) from funext (fun a => Rat.mul_comm ..),rat_sum_map_scale]
  have b := B.secondary_total_of_link_sum cost links
  change B.ordinaryEdges ≤ ((List.finRange D.jobs.length).map e).sum+linkCharge D at b
  have t := Rat.mul_le_mul_of_nonneg_left (show B.ordinaryEdges-linkCharge D≤((List.finRange D.jobs.length).map e).sum from by grind)
    (Rat.mul_nonneg (by decide : (0:Rat)≤2) q0)
  unfold damagedRoles
  rw [Rat.mul_comm (B.ordinaryEdges-linkCharge D)]
  grind
end BHPT.AtomPrep.PinMerge.BulkBoard
