module
public import BHPT.PathCaseAPairLead

@[expose] public section

/-! The two banked reports have exactly the pre-draw spurred edge
ideal as combined goal, including polarity and multiplicity. -/
namespace BHPT.AtomPrep.PinMerge.BulkBoard
open Coins Nibble Binary BulkPattern PinColor Decomp AtomDecomposition
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (B : BulkBoard R v c) (M : B.Changes)

noncomputable def ordinaryLocalGoal (a : Fin D.jobs.length) (t : LocalEdge (B.job a)) (y z : Fin v) :=
  if (M a).marked t.low.val then 0
  else unitAverage (B.cell a).root (B.cell a).trials
    (double (B.job a).free t.low.val t.high.val y z)

noncomputable def parentLocalGoal (a : Fin D.jobs.length) (t : LocalEdge (B.job a)) (z : Fin v) :=
  if (M a).marked t.low.val=true ∧ t.high.val<(B.job a).free then
    ((B.cell a).source.orient ((B.cell a).root.polarity (B.cell a).trials t.high.val)).first z
  else 0

theorem ordinary_pair_goal (i : Fin g) (y z : Fin v) :
    (B.ordinaryInner M i y z).goal=
      ((D.atGuest i).map fun a=>((B.job a).inside.map fun t=>B.ordinaryLocalGoal M a t y z).sum).sum := by
  unfold BulkReport.goal total
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [←(B.cell a).root.inside_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  dsimp only [ordinaryInner,inner]
  by_cases h : x.val+1<(B.job a).free
  · let r := (B.cell a).root
    let t := r.trunkEdge x h
    rw [dite_eq_left h,path,dite_eq_left h,ite_eq_left h]
    unfold ordinaryLocalGoal
    dsimp only [BulkDemand.target,BulkDemand.two]
    have e : t.low.val=x.val := rfl
    change _ = if (M a).marked t.low.val then _ else _
    rw [e]
    split
    · rw [Rat.zero_mul]
    · rw [Rat.one_mul]
  · rw [dite_eq_right h,path,dite_eq_right h,ite_eq_right h]
    split <;> rw [Rat.zero_mul]

theorem marked_parent_goal (i : Fin g) (z : Fin v) :
    B.ideal i z (B.spurParents M)=
      ((D.atGuest i).map fun a=>((B.job a).inside.map fun t=>B.parentLocalGoal M a t z).sum).sum := by
  unfold ideal total parentLocalGoal
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  exact (B.path_parent_multiplicity M a (fun x=>
    ((B.cell a).source.orient ((B.cell a).root.polarity (B.cell a).trials x.val)).first z)).symm

theorem path_full_interior_ideal (i : Fin g) (y z : Fin v) :
    B.pathInteriorPredicted M i y z+B.pathInteriorPredicted M i z y=
      B.readSeat.pathPairInterior (fun a t=>(M a).marked t) i y z := by
  unfold pathInteriorPredicted SeatPlan.pathPairInterior
  rw [B.ordinary_pair_goal,B.ordinary_pair_goal,B.marked_parent_goal,B.marked_parent_goal,
    ←rat_sum_map_add,←rat_sum_map_add,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  change _=((B.job a).inside.map _).sum
  rw [←rat_sum_map_add,←rat_sum_map_add,←rat_sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have inside : t.high.val<(B.job a).free := of_decide_eq_true (List.mem_filter.mp ht).2
  have live := (List.mem_filter.mp ht).1
  have eq := B.path_ideal_two_words M a t live inside y z
  dsimp only at eq
  rw [(M a).unitAverage_pair (B.cell a).trials t live inside |>.choose_spec y z,
    (M a).unitAverage_pair (B.cell a).trials t live inside |>.choose_spec z y] at eq
  unfold ordinaryLocalGoal parentLocalGoal
  by_cases h : (M a).marked t.low.val=true
  · rw [ite_eq_left h,ite_eq_left h] at eq
    rw [ite_eq_left h,ite_eq_left ⟨h,inside⟩,ite_eq_left h,ite_eq_left ⟨h,inside⟩]
    rw [Rat.zero_add,Rat.zero_add]
    exact eq
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right (fun m=>h m.1),ite_eq_right (fun m=>h m.1),
      Rat.add_zero,Rat.add_zero]
    obtain ⟨c,plain⟩ := PinMerge.unitAverage_pair (B.cell a).root (B.cell a).trials t live inside
    rw [plain y z,plain z y]
    simp only [SeatPlan.pathPairKernel]
    change _=if (M a).marked t.low.val then _ else _
    rw [ite_eq_right h]
    change ((B.cell a).source.orient c).joint (z,y)+((B.cell a).source.orient c).joint (y,z)=
      (B.cell a).source.joint (y,z)+(B.cell a).source.joint (z,y)
    cases c
    · rfl
    · exact Rat.add_comm _ _

end BHPT.AtomPrep.PinMerge.BulkBoard
