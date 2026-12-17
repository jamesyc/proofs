module
public import BHPT.PathCaseABoardSlotPressure
public import BHPT.TerminalPhysicalMeasure

@[expose] public section

/-! Isolate the normal edge factor on the actual P3 stock without
taking absolute values by orientation. Both endpoints' slot reads,
the predecessor gate, and the Spurred ideal remain inside the measured
mass. The existing direct/secondary/debit ledger is not duplicated. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern Decomp AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

noncomputable def pathArcMeasure (a : Fin D.jobs.length) (t : LocalEdge (B.job a))
    (y z : Fin v) :=
  let L := B.cell a
  let X := double (B.job a).free t.low.val t.high.val y z
  if (L.ground.exclusions (B.job a)).pass (pins X) then
    ((L.book false).toll B.status B.tape (single (B.job a).free t.low.val y)*
      (L.book false).toll B.status B.tape (single (B.job a).free t.high.val z))*
      ((M a).unitPrice L.trials X (L.root.start L.trials.order_pos))
  else 0

theorem path_arc_measure (a : Fin D.jobs.length) (t : LocalEdge (B.job a))
    (here : t∈(B.job a).graph.edges) (inside : t.high.val<(B.job a).free) (y z : Fin v) :
    B.pathEdgeAsk M a t y z=
      edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge y z*B.pathArcMeasure M a t y z := by
  unfold pathEdgeAsk BulkLocal.ask pathArcMeasure
  dsimp only
  rw [(B.cell a).book false |>.double_toll B.status B.tape t here inside y z]
  change (if _ then edgeFactor _ _ _ (B.ink.edge (B.cell a).root false t) y z * _ * _ else 0)=_
  rw [show B.ink.edge (B.cell a).root false t=B.ink.ordinaryEdge from by
    unfold BulkInk.edge
    rw [ite_eq_right Bool.false_ne_true,ite_eq_left (Or.inl inside)]]
  split <;> grind

noncomputable def pathDirectedMeasure (i : Fin g) (y z : Fin v) :=
  ((D.atGuest i).map fun a=>((B.job a).inside.map fun t=>B.pathArcMeasure M a t y z).sum).sum

theorem path_directed_measure (i : Fin g) (y z : Fin v) :
    B.pathInQuote M i y z=
      edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge y z*B.pathDirectedMeasure M i y z := by
  unfold pathInQuote pathDirectedMeasure
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←rat_sum_map_scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact B.path_arc_measure M a t (List.mem_filter.mp ht).1
    (of_decide_eq_true (List.mem_filter.mp ht).2) y z

noncomputable def pathPhysicalMeasure (f : Edge v) :=
  ((List.finRange g).map fun i=>B.pathDirectedMeasure M i f.low f.high+
    B.pathDirectedMeasure M i f.high f.low).sum+
    (v:Rat)*(B.arrivalMeasure f.low f.high+B.arrivalMeasure f.high f.low)

noncomputable def pathPhysicalError (f : Edge v) :=
  ((List.finRange g).map fun i=>2*B.pathRoleError*B.pathInWidth i).sum+
    (v:Rat)*(B.hostDebt f.high+B.hostDebt f.low)

theorem path_physical_measure_exact (f : Edge v) :
    B.pathPhysicalBase f+B.pathPhysicalDebit M f=
      edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high*
        B.pathPhysicalMeasure M f+B.pathPhysicalError f := by
  let V := edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.low f.high
  have rev : edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge f.high f.low=V := by
    unfold V
    rw [edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high.symm,edgeFactor_of_ne _ _ _ _ _ _ f.low_ne_high,
      f.canonical_low_high,f.canonical_high_low]
  have door (y z : Fin v) :
      B.door y z=edgeFactor B.paint B.status B.tape B.ink.ordinaryEdge y z*
        B.arrivalMeasure y z+B.hostDebt z := by
    unfold door spread postedEdge arrivalMeasure
    split <;> simp only [Rat.mul_zero,Rat.zero_mul]
  let base i := B.pathInBase i f.low f.high+B.pathInBase i f.high f.low
  let chg i := B.pathInChange M i f.low f.high+B.pathInChange M i f.high f.low
  let ε i := 2*B.pathRoleError*B.pathInWidth i
  let meas i := B.pathDirectedMeasure M i f.low f.high+B.pathDirectedMeasure M i f.high f.low
  have inv (i : Fin g) : base i+chg i=V*meas i := by
    have lo := B.path_directed_measure M i f.low f.high
    have hi := B.path_directed_measure M i f.high f.low
    change B.pathInQuote M i f.low f.high=V*B.pathDirectedMeasure M i f.low f.high at lo
    rw [rev] at hi
    rw [B.path_in_rejoin] at lo hi
    unfold base chg meas
    grind
  let J := List.finRange g
  have rejoin : (J.map base).sum+(J.map chg).sum=V*(J.map meas).sum := by
    rw [←rat_sum_map_add,←rat_sum_map_scale]
    exact congrArg List.sum (List.map_congr_left (fun i _=>inv i))
  have debit : (J.map (fun i=>chg i+ε i)).sum=(J.map chg).sum+(J.map ε).sum :=
    rat_sum_map_add _ _ _
  change (J.map base).sum+(v:Rat)*(B.door f.low f.high+B.door f.high f.low)+
      (J.map (fun i=>chg i+ε i)).sum=
    V*((J.map meas).sum+(v:Rat)*(B.arrivalMeasure f.low f.high+B.arrivalMeasure f.high f.low))+
      ((J.map ε).sum+(v:Rat)*(B.hostDebt f.high+B.hostDebt f.low))
  rw [door f.low f.high,door f.high f.low,rev,debit]
  change _+(v:Rat)*(V*B.arrivalMeasure f.low f.high+B.hostDebt f.high+
    (V*B.arrivalMeasure f.high f.low+B.hostDebt f.low))+_ = _
  grind

end BHPT.AtomPrep.PinMerge.BulkBoard
