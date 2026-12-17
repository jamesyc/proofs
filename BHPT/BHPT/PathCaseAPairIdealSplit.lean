module
public import BHPT.PathCaseAPairPressure
public import BHPT.TerminalPhysicalIdeal

@[expose] public section

/-! Exact stock before sampling: marked leaf interiors replace the joint
law, not the additive two-shore demand. Anchored primary arcs contribute
one unchanged joint score, while secondary arcs are not being charged
as ordinary pairs. -/
namespace BHPT.AtomPrep.PinMerge.SeatPlan
open Coins Nibble Binary BulkPattern AtomDecomposition Decomp PinColor
variable {v g c K : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} (S : SeatPlan R v) (mark : Fin D.jobs.length→Nat→Bool)

noncomputable def pathMarkRows (a : Fin D.jobs.length) :=
  (BulkSeed.emptyRow (R:=R) (S.witness a) a).inside.filter fun t=>mark a t.low.val

noncomputable def pathMarkPatch (a : Fin D.jobs.length) (y z : Fin v) :=
  ((S.pathMarkRows mark a).map fun t=>
    S.pathPairKernel mark a y z t.low.val t.high.val-BulkBoard.joint (S.law a) y z).sum

theorem path_mark_patch_split (a : Fin D.jobs.length) (y z : Fin v) :
    let V := (BulkSeed.emptyRow (R:=R) (S.witness a) a).inside
    (V.map fun t=>S.pathPairKernel mark a y z t.low.val t.high.val).sum=
      (V.length:Rat)*BulkBoard.joint (S.law a) y z+S.pathMarkPatch mark a y z := by
  intro V
  let q := BulkBoard.joint (S.law a) y z
  have eq : (V.map fun t=>S.pathPairKernel mark a y z t.low.val t.high.val).sum =
      (V.map fun t=>q+(if mark a t.low.val then S.pathPairKernel mark a y z t.low.val t.high.val-q else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro t _
    by_cases h : mark a t.low.val=true
    · rw [ite_eq_left h]
      grind
    · rw [ite_eq_right h,Rat.add_zero,pathPairKernel,ite_eq_right h]
  rw [eq,rat_sum_map_add,rat_sum_const]
  unfold pathMarkPatch pathMarkRows
  rw [show V=(BulkSeed.emptyRow (R:=R) (S.witness a) a).inside from rfl]
  congr 1
  exact (sum_filter_as_ite _ _ _).symm

theorem path_contact_ideal_split (H : BulkBoard R v c) (seat : H.before=S) (f : Edge v) :
    ((List.finRange g).map fun i=>S.pathPairInterior mark i f.low f.high).sum+S.pairTarget f=
    ((List.finRange D.jobs.length).map fun a=>
      (RootedBulk.ordinarySize (S:=H.job a):Rat)*BulkBoard.joint (S.law a) f.low f.high+
        S.pathMarkPatch mark a f.low f.high).sum := by
  have stock := H.ideal_contact_count f
  rw [←S.pairTarget_agrees H seat f,seat] at stock
  have rows : ((List.finRange g).map fun i=>S.pathPairInterior mark i f.low f.high).sum=
      ((List.finRange g).map fun i=>S.interiorLoad i f.low f.high).sum+
        ((List.finRange D.jobs.length).map fun a=>S.pathMarkPatch mark a f.low f.high).sum := by
    unfold pathPairInterior interiorLoad
    rw [BulkBoard.all_guests,BulkBoard.all_guests,←rat_sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    exact S.path_mark_patch_split mark a f.low f.high
  have h (a : Fin D.jobs.length) : (H.cell a).source=S.law a :=
    congrArg (fun T : SeatPlan R v=>T.law a) seat
  simp only [h] at stock
  rw [rows,rat_sum_map_add]
  grind

end BHPT.AtomPrep.PinMerge.SeatPlan
