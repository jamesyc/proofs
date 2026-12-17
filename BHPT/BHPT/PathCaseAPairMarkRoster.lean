module
public import BHPT.PathCaseAPairIdealSplit
public import BHPT.PathCaseAMarkClosure

@[expose] public section

namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge AtomDecomposition PathCase.PTilt
variable {g K w l v c n A : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion}
    (B : BulkBoard R v c) (clean : R.clean (S.flagged C high ok))
local notation "Bod" => AtomDecomposition.Trim.body (S.trim C high ok)
local notation "M" => S.pathChanges C high ok clean B
local notation "mark" => (fun a x=>SpurChain.marked (M a) x)

theorem path_mark_patch_roster (y z : Fin v) :
    ((List.finRange (Bod).jobs.length).map fun a=>B.readSeat.pathMarkPatch mark a y z).sum=
      ((tipList C).map fun t=>
        let a := (S.locator C high ok t).1
        let p := (R.origin a).up (S.tip_parent C high ok t)
        (B.cell a).root.firstMass (B.cell a).trials y p+
          (B.cell a).root.firstMass (B.cell a).trials z p-BulkBoard.joint (B.cell a).source y z).sum := by
  let φ (a : Fin (Bod).jobs.length) (x : Fin (B.job a).free) :=
    if h : x.val+1<(B.job a).free then
      let p : Fin (B.job a).free := ⟨_,((B.cell a).root.order _ h).2⟩
      (B.cell a).root.firstMass (B.cell a).trials y p+
        (B.cell a).root.firstMass (B.cell a).trials z p-BulkBoard.joint (B.cell a).source y z
    else 0
  let score (q : (Bod).Cell) := φ q.1 ((R.origin q.1).up q.2)
  have per (a : Fin (Bod).jobs.length) :
      B.readSeat.pathMarkPatch mark a y z=
      (((List.finRange ((Bod).job a).2.free.length).filter (fun x=>S.flagged C high ok ⟨a,x⟩)).map
        (fun x=>score ⟨a,x⟩)).sum := by
    let L := B.cell a
    let O := R.origin a
    unfold SeatPlan.pathMarkPatch SeatPlan.pathMarkRows
    rw [sum_filter_as_ite,sum_filter_as_ite]
    change ((B.job a).inside.map (fun e=>if (M a).marked e.low.val then
      B.readSeat.pathPairKernel mark a y z e.low.val e.high.val-BulkBoard.joint L.source y z
      else 0)).sum=_
    rw [←L.root.inside_sum]
    have p : (((List.finRange O.sorted.free.length).map O.down)).Perm
        (List.finRange ((Bod).job a).2.free.length) := by
      apply (List.perm_ext_iff_of_nodup
        (List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne e=>ne (O.down_inj e)))) (List.nodup_finRange _)).mpr
      intro x
      exact ⟨fun _=>List.mem_finRange _,fun _=>List.mem_map.mpr ⟨O.up x,List.mem_finRange _,O.down_up x⟩⟩
    rw [←rat_sum_perm p,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    have f := S.pathChanges_canonical C high ok clean B a x
    change (M a).marked x.val=S.flagged C high ok ⟨a,O.down x⟩ at f
    change _=(if S.flagged C high ok ⟨a,O.down x⟩ then φ a (O.up (O.down x)) else 0)
    rw [←f]
    erw [O.up_down]
    by_cases h : x.val+1<(B.job a).free
    · rw [dite_eq_left h]
      change (if (M a).marked x.val then B.readSeat.pathPairKernel mark a y z
        x.val (L.root.parent x.val)-_ else 0)=_
      by_cases m : (M a).marked x.val=true
      · rw [ite_eq_left m,ite_eq_left m]
        unfold φ SeatPlan.pathPairKernel
        rw [dite_eq_left h,ite_eq_left m]
        have vp := (L.root.order _ h).2
        rw [dite_eq_left (show L.root.parent x.val<(BulkSeed.emptyRow (R:=R) (B.readSeat.witness a) a).free from vp)]
        have law (u : Fin v) : (B.readSeat.profile a ⟨L.root.parent x.val,vp⟩).first u=
            L.root.firstMass L.trials u ⟨L.root.parent x.val,vp⟩ := by
          unfold SeatPlan.profile SeatPlan.side RootedBulk.firstMass L
          dsimp only [BulkBoard.readSeat]
          rw [B.shape a]
          rfl
        rw [law,law]
      · rw [ite_eq_right m,ite_eq_right m]
    · rw [dite_eq_right h]
      have m : (M a).marked x.val≠true := by
        intro hit
        have a' := O.mark_end (fun t=>S.flagged C high ok ⟨a,t⟩) (clean a)
          (S.nonport C high ok a) (S.leaf_cell C high ok a) (f ▸ hit)
        exact h a'.1
      rw [ite_eq_right m]
  rw [List.map_congr_left (fun a _=>per a)]
  have rejoin : (((S.cells C high ok).filter (S.flagged C high ok)).map score).sum=
      ((List.finRange (Bod).jobs.length).map (fun a=>
        (((List.finRange ((Bod).job a).2.free.length).filter (fun x=>S.flagged C high ok ⟨a,x⟩)).map
          (fun x=>score ⟨a,x⟩)).sum)).sum := by
    rw [sum_filter_as_ite]
    unfold Program.cells
    rw [bulk_sum_flat]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    rw [sum_filter_as_ite,List.map_map]
    rfl
  rw [←rejoin,S.cell_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  let a := (S.locator C high ok t).1
  let O := R.origin a
  let x := O.up (S.locator C high ok t).2
  let p := O.up (S.tip_parent C high ok t)
  have flag : S.flagged C high ok ⟨a,O.down x⟩=true := by
    rw [O.down_up]
    exact (S.flags C high ok _).mpr ⟨t,rfl⟩
  have endm := O.mark_end (fun t=>S.flagged C high ok ⟨a,t⟩) (clean a)
    (S.nonport C high ok a) (S.leaf_cell C high ok a) flag
  obtain ⟨h,pr,_,eq⟩ := O.upward x.val endm.1
  have adj := O.down_adj.mpr pr
  rw [O.down_up] at adj
  have same := (S.parent_unique C high ok t (O.down h)).mp adj
  have hp : h=p := (O.up_down h).symm.trans (congrArg O.up same)
  have parent : (B.cell a).root.parent x.val=p.val := by
    rw [B.shape a]
    exact eq.symm.trans (congrArg Fin.val hp)
  change φ a x=_
  unfold φ
  rw [dite_eq_left (show x.val+1<(B.job a).free from endm.1)]
  have he : (⟨(B.cell a).root.parent x.val,((B.cell a).root.order _ endm.1).2⟩ : Fin (B.job a).free)=p := Fin.ext parent
  rw [he]

end BHPT.AtomPrep.Parity.Program
