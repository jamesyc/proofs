module
public import BHPT.PathCaseABoardPressure

@[expose] public section

/-! Isolate the exact signed change to the P3 physical pressure on
the original atoms. A marking changes only the child-to-parent
hadronic component; the actual color toll and mask are identical. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition

variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion}
variable (B : BulkBoard R v c) (M : B.Changes)

noncomputable def pathArcBase (a : Fin D.jobs.length) (t : LocalEdge (B.job a)) (y z : Fin v) :=
  let L := B.cell a
  let X := double (B.job a).free t.low.val t.high.val y z
  L.ask B.status B.tape X (unitPrice L.root L.trials X (L.root.start L.trials.order_pos))

noncomputable def pathArcChange (a : Fin D.jobs.length) (t : LocalEdge (B.job a)) (y z : Fin v) :=
  let L := B.cell a
  let X := double (B.job a).free t.low.val t.high.val y z
  let Y := single (B.job a).free t.high.val z
  if (M a).marked t.low.val then
    if (L.ground.exclusions (B.job a)).pass (pins X) then
      (L.book false).toll B.status B.tape X*
        (unitPrice L.root L.trials Y (L.root.start L.trials.order_pos)-
          unitPrice L.root L.trials X (L.root.start L.trials.order_pos))
    else 0
  else 0

theorem path_arc_rejoin (a : Fin D.jobs.length) (t : LocalEdge (B.job a))
    (m : t∈(B.job a).graph.edges) (inside : t.high.val<(B.job a).free) (y z : Fin v) :
    B.pathEdgeAsk M a t y z=B.pathArcBase a t y z+B.pathArcChange M a t y z := by
  unfold pathEdgeAsk pathArcBase pathArcChange
  dsimp only
  rw [(M a).unit_double (B.cell a).trials t m inside y z]
  by_cases change : (M a).marked t.low.val=true
  · rw [ite_eq_left change,ite_eq_left change]
    unfold BulkLocal.ask
    split <;> grind
  · rw [ite_eq_right change,ite_eq_right change,Rat.add_zero]

noncomputable def pathInBase (i : Fin g) (y z : Fin v) :=
  ((D.atGuest i).map fun a=>((B.job a).inside.map fun t=>B.pathArcBase a t y z).sum).sum

noncomputable def pathInChange (i : Fin g) (y z : Fin v) :=
  ((D.atGuest i).map fun a=>((B.job a).inside.map fun t=>B.pathArcChange M a t y z).sum).sum

theorem path_in_rejoin (i : Fin g) (y z : Fin v) :
    B.pathInQuote M i y z=B.pathInBase i y z+B.pathInChange M i y z := by
  unfold pathInQuote pathInBase pathInChange
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact B.path_arc_rejoin M a t (List.mem_filter.mp ht).1
    (of_decide_eq_true (List.mem_filter.mp ht).2) y z

/-- Do not take absolute values on the two orientations before
combining the changes. Their sum is what the capacity needs. -/
theorem path_signed_physical_load (live : B.Current M) {w : Nat} {limit : Fin g→Nat}
    (cost : D.Costed w v limit) (f : Edge v) :
    (v:Rat)^2*B.wholeAt M f≤
      B.balance f (fun i=>B.pathInBase i f.low f.high+B.pathInBase i f.high f.low)+
      ((List.finRange g).map fun i=>B.pathInChange M i f.low f.high+B.pathInChange M i f.high f.low+
        2*B.pathRoleError*B.pathInWidth i).sum := by
  let debit i := B.pathInChange M i f.low f.high+B.pathInChange M i f.high f.low+
    2*B.pathRoleError*B.pathInWidth i
  let base i := B.pathInBase i f.low f.high+B.pathInBase i f.high f.low
  have seen (i : Fin g) :
      (v:Rat)^2*(B.inward M i f.low f.high+B.inward M i f.high f.low)≤base i+debit i := by
    have a := (B.path_inward_quote M live i f.low f.high).2
    have b := (B.path_inward_quote M live i f.high f.low).2
    rw [B.path_in_rejoin M i f.low f.high] at a
    rw [B.path_in_rejoin M i f.high f.low] at b
    unfold base debit
    grind
  have paid := B.full_bill M cost live f (fun i=>base i+debit i) seen
  unfold balance at paid ⊢
  rw [rat_sum_map_add] at paid
  change _ ≤ ((List.finRange g).map base).sum+_+((List.finRange g).map debit).sum
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
