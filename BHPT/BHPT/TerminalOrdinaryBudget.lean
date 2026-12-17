module
public import BHPT.TerminalOrdinaryHandshake
public import BHPT.AtomBulkFinishGateGap
public import BHPT.AtomDecompKfamily

@[expose] public section

/-! Charge the omitted secondary edges to the actual link count;
slot and anchor deviations remain separate. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp
variable {v g c K w : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {limit : Fin g → Nat} (B : BulkBoard R v c)

private theorem cast_if (m : Prop) [Decidable m] (a : Nat) :
    ((if m then a else 0 : Nat):Rat)=if m then (a:Rat) else 0 := by
  by_cases h : m <;> simp [h]

theorem duals_total :
    ((List.finRange v).map fun y => (B.duals y:Rat)).sum =
    ((List.finRange D.jobs.length).map fun a =>
      if 2≤(B.job a).fixed then ((B.job a).fixed:Rat) else 0).sum := by
  unfold duals
  simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  rw [rat_sum_map_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [rat_sum_map_swap]
  by_cases h : 2≤(B.job a).fixed
  · rw [ite_eq_left h]
    simp only [dualContact,h,true_and]
    have one (j : Fin (B.job a).fixed) :
        ((List.finRange v).map fun y => ((if (B.job a).anchor j=y then 1 else 0 : Nat):Rat)).sum=1 := by
      simp only [cast_if,Rat.natCast_ofNat]
      rw [List.map_congr_left (fun y _ => ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl))]
      exact Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange ((B.job a).anchor j)) (fun _ => 1)
    rw [List.map_congr_left (fun j _ => one j),rat_sum_const,List.length_finRange,Rat.mul_one]
  simp only [dualContact,h,false_and,ite_false,Rat.natCast_ofNat,rat_sum_const,Rat.mul_zero]

theorem hostLedger_total (price : (i : Fin g) → Fin (F i).order → Nat) :
    ((List.finRange v).map fun y => (B.hostLedger y price:Rat)).sum ≤
      ((List.finRange g).map fun i => ((D i).anchors.map fun x => (price i x:Rat)).sum).sum := by
  unfold hostLedger
  simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  rw [rat_sum_map_swap]
  apply rat_sum_map_le
  intro i _
  rw [rat_sum_map_swap]
  apply rat_sum_map_le
  intro x _
  by_cases h : x∈(D i).hubs
  · simp only [h,not_true_eq_false,and_false,ite_false,Rat.natCast_ofNat,rat_sum_const,Rat.mul_zero]
    exact Rat.natCast_nonneg
  simp only [h,not_false_eq_true,and_true,cast_if]
  rw [List.map_congr_left (fun y _ => ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl))]
  rw [Lens.one_site _ (List.nodup_finRange _) (List.mem_finRange (B.label i x)) (fun _ => (price i x:Rat))]
  exact Rat.le_refl

theorem secondary_total (cost : D.Costed w v limit) (valid : ∀ i,(D i).Sound) :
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
    rw [List.map_congr_left (fun i _ => congrArg (fun x : Nat => (x:Rat)) ((valid i).link_sum))]
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,rat_sum_map_scale,PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  have u : ((List.finRange g).map fun i =>
    (((D i).anchors.map (D i).linkDegree).sum:Rat)).sum =
      ((List.finRange g).map fun i => ((D i).anchors.map fun x => ((D i).linkDegree x:Rat)).sum).sum := by
    simp only [PinColor.cast_sum_nat,List.map_map,Function.comp_def]
  rw [u] at sep
  rw [←sep]
  exact Rat.le_trans a (Rat.add_le_add_left.mpr (Rat.le_trans dual total))

end BHPT.AtomPrep.PinMerge.BulkBoard
