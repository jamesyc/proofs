module
public import BHPT.PathCaseP2MarkedMass
public import BHPT.PathCaseP2MarkedCensus

@[expose] public section

/-! The live marked incidence is attached to the same trimmed job
table as the request census. The coefficient is exactly two tips
per original open path, with no extra abstract row-weight input. -/
namespace BHPT.AtomPrep.Parity.Program
open Decomp PathCase Coins Nibble PinMerge
variable {g K w l v c : Nat} {F : Family g} {W : Batch F}
    (S : Program W K w l v) {P : (i : Fin g)→BarePacking (W.family i)}
    (C : Plans P) (high : 2≤baseCut w K v) (ok : ∀ i,(S.plans i).Allowed (C i))
    {R : (S.trim C high ok).body.Expansion} (B : BulkBoard R v c) (M : B.Changes)
    (canonical : ∀ a (x : Fin (B.job a).free),B.tagged M a x =
      S.flagged C high ok ⟨a,(R.origin a).down x⟩)

include canonical in
theorem nominal_actual_tip_count (i : Fin g) :
    B.markedNominal M i = ((2*(C i).count:Nat):Rat) := by
  rw [BulkBoard.markedNominal,B.all_total]
  let f (z : (S.trim C high ok).body.Cell) := if (B.job z.1).guest=i then (1:Rat) else 0
  have h : (((S.cells C high ok).filter (S.flagged C high ok)).map f).sum =
      ((List.finRange (S.trim C high ok).body.jobs.length).map fun a =>
        ((List.finRange (B.job a).free).map fun x =>
          if (B.job a).guest=i then indicator (B.tagged M a x) else 0).sum).sum := by
    rw [sum_filter_as_ite]
    unfold Program.cells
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
      (if (B.job a).guest=i then indicator (B.tagged M a x) else 0)
    have j : B.tagged M a x=S.flagged C high ok ⟨a,O.down x⟩ := canonical a x
    rw [j]
    by_cases e : (B.job a).guest=i <;> cases S.flagged C high ok ⟨a,O.down x⟩ <;> simp [f,e,indicator]
  rw [←h,S.cell_sum]
  have e (t : Tip C) :
      f (S.locator C high ok t)=if decide (t.1.1=i) then 1 else 0 := by
    have u : (B.job (S.locator C high ok t).1).guest=t.1.1 :=
      congrArg Sigma.fst (S.located C high ok t)
    simp [f,u]
  rw [List.map_congr_left (fun t _=>e t),←sum_filter_as_ite,rat_sum_const,row_tip_length,Rat.mul_one]

end BHPT.AtomPrep.Parity.Program
