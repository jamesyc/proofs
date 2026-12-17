module
public import BHPT.PathCaseADegreeCensor
public import BHPT.PathCaseASpurLeaf

@[expose] public section

/-! Convert the signed marked correction back to the exact original
tip roster. There is no multiplication of errors by the atom size. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge
variable {g K w l v c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R v c) (M : B.Changes)
    (canonical : ∀ a (x : Fin (B.job a).free), B.tagged M a x =
      S.flagged C high ok ⟨a,(R.origin a).down x⟩)

include canonical in
theorem path_degree_mark_roster (y : Fin v) :
    B.pathDegreeCorrection M y =
      ((tipList C).map fun t =>
        let a := (S.locator C high ok t).1
        let x := (R.origin a).up (S.locator C high ok t).2
        1-(B.cell a).root.firstMass (B.cell a).trials y x).sum := by
  let f (z : (S.trim C high ok).body.Cell) :=
    1-(B.cell z.1).root.firstMass (B.cell z.1).trials y ((R.origin z.1).up z.2)
  have h : (((S.cells C high ok).filter (S.flagged C high ok)).map f).sum =
      B.pathDegreeCorrection M y := by
    rw [sum_filter_as_ite]
    unfold Program.cells BulkBoard.pathDegreeCorrection
    rw [bulk_sum_flat]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    let O := R.origin a
    have p : (((List.finRange O.sorted.free.length).map O.down)).Perm
        (List.finRange ((S.trim C high ok).body.job a).2.free.length) := by
      apply (List.perm_ext_iff_of_nodup
        (List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun ne e=>ne (O.down_inj e)))) (List.nodup_finRange _)).mpr
      intro x
      exact ⟨fun _=>List.mem_finRange _,fun _=>List.mem_map.mpr ⟨O.up x,List.mem_finRange _,O.down_up x⟩⟩
    rw [List.map_map,←rat_sum_perm p]
    change (List.map _ ((List.finRange O.sorted.free.length).map O.down)).sum=_
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    change (if S.flagged C high ok ⟨a,O.down x⟩ then f ⟨a,O.down x⟩ else 0)=
      (if B.tagged M a x then 1-(B.cell a).root.firstMass (B.cell a).trials y x else 0)
    have e : B.tagged M a x=S.flagged C high ok ⟨a,O.down x⟩ := canonical a x
    rw [e]
    dsimp only [f]
    have u : (R.origin a).up (O.down x)=x := O.up_down x
    rw [u]
  rw [←h,S.cell_sum]


theorem path_mark_complement (clean : R.clean (S.flagged C high ok))
    (y : Fin v) (t : Tip C) :
    let a := (S.locator C high ok t).1
    let x := (R.origin a).up (S.locator C high ok t).2
    let p := (R.origin a).up (S.tip_parent C high ok t)
    (B.cell a).root.firstMass (B.cell a).trials y x+
      (B.cell a).root.firstMass (B.cell a).trials y p =
      (B.cell a).source.first y+(B.cell a).source.second y := by
  let a := (S.locator C high ok t).1
  let O := R.origin a
  let x := O.up (S.locator C high ok t).2
  let p := O.up (S.tip_parent C high ok t)
  change (B.cell a).root.firstMass (B.cell a).trials y x+
      (B.cell a).root.firstMass (B.cell a).trials y p = _
  have flag : S.flagged C high ok ⟨a,O.down x⟩=true := by
    rw [O.down_up]
    exact (S.flags C high ok _).mpr ⟨t,rfl⟩
  have k := O.mark_end (fun t => S.flagged C high ok ⟨a,t⟩) (clean a)
    (S.nonport C high ok a) (S.leaf_cell C high ok a) flag
  obtain ⟨z,hz,ltz,_⟩ := O.upward x.val k.1
  have adj : O.sorted.localGraph.Adj x z := hz
  have adj' := O.down_adj.mpr adj
  rw [O.down_up] at adj'
  have e := (S.parent_unique C high ok t (O.down z)).mp adj'
  have zp : z=p := (O.up_down z).symm.trans (congrArg O.up e)
  subst z
  have xp : x.val<p.val := ltz
  have G : (B.job a).graph.Adj (Fin.castAdd (B.job a).fixed x) (Fin.castAdd (B.job a).fixed p) :=
    O.sorted.template_internal adj
  obtain ⟨f,m,orient⟩ := G
  have low : f.low.val=x.val ∧ f.high.val=p.val := by
    rcases orient with orient|orient
    · exact ⟨congrArg Fin.val orient.1.symm,congrArg Fin.val orient.2.symm⟩
    · have j := congrArg Fin.val orient.1
      have k := congrArg Fin.val orient.2
      change x.val=f.high.val at j
      change p.val=f.low.val at k
      rw [k,j] at xp
      exact False.elim (Nat.lt_asymm xp f.property)
  have turn := (B.cell a).root.inside_alternates (B.cell a).trials f m
    (low.2 ▸ p.isLt)
  rw [low.1,low.2] at turn
  unfold RootedBulk.firstMass
  rw [turn]
  cases (B.cell a).root.polarity (B.cell a).trials p.val
  · rfl
  · exact Rat.add_comm ..

end BHPT.AtomPrep.Parity.Program
