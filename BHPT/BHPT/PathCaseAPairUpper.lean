module
public import BHPT.PathCaseAPairParentSum

@[expose] public section

/-! Assemble the ordinary double reports and marked parent reports on
one chronological receipt. An unmarked edge and a spur are disjoint
local components; both orientations are taken on the same stock. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

noncomputable def pathMarkedFare (a : Fin D.jobs.length) (t : LocalEdge (B.job a)) (z : Fin v) :=
  if h : (M a).marked t.low.val=true ∧ t.high.val<(B.job a).free
  then ((B.program.menu a).role B.status B.tape ⟨t.high.val,h.2⟩ z) else 0

noncomputable def pathOrdinaryFare (a : Fin D.jobs.length) (t : LocalEdge (B.job a)) (y z : Fin v) :=
  if (M a).marked t.low.val then 0 else (B.program.menu a).arc B.status B.tape t y z

theorem ordinary_fare_observed (i : Fin g) (y z : Fin v) :
    (B.ordinaryInner M i y z).observed=(v:Rat)^2*
      ((D.atGuest i).map fun a=>((B.job a).inside.map fun t=>B.pathOrdinaryFare M a t y z).sum).sum := by
  rw [BulkReport.observed,total,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←(B.cell a).root.inside_sum,←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  dsimp only [ordinaryInner,inner]
  by_cases h : x.val+1<(B.job a).free
  · let t := (B.cell a).root.trunkEdge x h
    have n := (B.cell a).root.trunk_inside x h
    rw [dite_eq_left h,path,dite_eq_left h,ite_eq_left h]
    unfold pathOrdinaryFare
    dsimp only [BulkDemand.actual,BulkDemand.two]
    rw [(double_size _ t.low.val t.high.val y z t.property n).2,BulkMenu.arc,edgeWord,dite_eq_left n]
    have child : t.low.val=x.val := rfl
    change _=(v:Rat)^2*(if (M a).marked t.low.val then _ else _)
    rw [child]
    split
    · simp only [Rat.zero_mul,Rat.mul_zero]
    · rw [Rat.one_mul]
      rfl
  · rw [dite_eq_right h,path,dite_eq_right h,ite_eq_right h,Rat.mul_zero]
    split <;> grind

theorem marked_fare_observed (i : Fin g) (z : Fin v) :
    B.actual i z (B.spurParents M)=
      ((D.atGuest i).map fun a=>((B.job a).inside.map fun t=>B.pathMarkedFare M a t z).sum).sum := by
  unfold actual total pathMarkedFare
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact (B.path_parent_multiplicity M a (fun x=>(B.program.menu a).role B.status B.tape x z)).symm

theorem path_inward_two_reports (live : B.Current M) (loose : ∀ a,(B.cell a).Loose (M a))
    (i : Fin g) (y z : Fin v) :
    (v:Rat)^2*B.inward M i y z≤(B.ordinaryInner M i y z).observed+
      leafPrice B.paint B.ink B.ground B.status B.tape i y z*((v:Rat)*B.actual i z (B.spurParents M))+
      B.pathEdgeRoleFee*B.pathInWidth i := by
  let p := leafPrice B.paint B.ink B.ground B.status B.tape i y z
  rw [B.ordinary_fare_observed M i y z,B.marked_fare_observed M i z]
  unfold inward pathInWidth
  rw [←Rat.mul_assoc p,←rat_sum_map_scale,←rat_sum_map_scale,←rat_sum_map_scale,←rat_sum_map_scale,
    ←rat_sum_map_add,←rat_sum_map_add]
  apply rat_sum_map_le
  intro a ma
  rw [←rat_sum_map_scale,←rat_sum_map_scale,
    ←rat_sum_map_scale (B.job a).inside (fun t=>B.pathMarkedFare M a t z) (p*(v:Rat)),
    Rat.mul_comm B.pathEdgeRoleFee,←rat_sum_const,←rat_sum_map_add,←rat_sum_map_add]
  apply rat_sum_map_le
  intro t mt
  have mem := (List.mem_filter.mp mt).1
  have n := of_decide_eq_true (List.mem_filter.mp mt).2
  have g := B.here ma
  have q := B.path_edge_forecast_upper M live loose a t mem n y z
  apply Rat.le_trans q
  unfold pathEdgeForecast pathOrdinaryFare pathMarkedFare
  change _+(B.pathEdgeRoleFee)≤_
  by_cases m : (M a).marked t.low.val=true
  · rw [ite_eq_left m,ite_eq_left m,dite_eq_left ⟨m,n⟩,g]
    unfold p
    grind
  · rw [ite_eq_right m,ite_eq_right m,dite_eq_right (fun h=>m h.1)]
    grind

end BHPT.AtomPrep.PinMerge.BulkBoard
