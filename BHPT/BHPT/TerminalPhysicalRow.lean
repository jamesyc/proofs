module
public import BHPT.TerminalPhysicalPaid

@[expose] public section

/-! Actual upper half of (F). Retain each direct predecessor label. Only
the current admissibility restriction is dropped, by nonnegativity. A
separate comparison is still needed to replace the predecessor tags. -/
namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun

open PinMerge Coins Nibble AtomDecomposition
variable {v g K d c r pair cap b : Nat} {F : Family g} {D : AtomDecomposition F K}
    {O : Fin g→List (Fin v)} {E : List (Edge v)} {p C η : Rat} {good : D.Sound}
    {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}

def rowLoss (v d : Nat) (C η : Rat) := η*(v:Rat)+(d:Rat)*C^4

theorem row_loss_nonneg (v d : Nat) (c0 : 0≤C) (e0 : 0≤η) :
    0≤rowLoss v d C η := Rat.add_nonneg (Rat.mul_nonneg e0 Rat.natCast_nonneg)
    (Rat.mul_nonneg Rat.natCast_nonneg (Rat.pow_nonneg c0))

theorem charge_chosen_host (f : Fin v→Rat) (Y : Fin v→Bool) (z : Fin v)
    (cap : ∀ y,0≤f y ∧ f y≤C^4) (e0 : 0≤η)
    (small : anchorReject Y≤d) (c0 : 0≤C)
    (full : Box (anchorSum f-(v:Rat)) (η*(v:Rat)))
    (prob : 0≤anchorMeasure f Y z ∧ anchorMeasure f Y z≤p) :
    (v:Rat)*anchorMeasure f Y z ≤ f z+rowLoss v d C η*p := by
  have raw := (anchor_denom_bounds f Y _ _ cap full).1
  have shrink := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr small)
    (Rat.pow_nonneg (n:=4) c0)
  have loss := row_loss_nonneg v d c0 e0
  have h : (v:Rat)-rowLoss v d C η ≤ anchorSum (anchorNum f Y) := by
    unfold rowLoss
    grind
  have z0 := (cap z).1
  have k : anchorSum (anchorNum f Y)*anchorMeasure f Y z≤f z := by
    unfold anchorMeasure
    by_cases h : anchorSum (anchorNum f Y)=0
    · rw [h,Rat.zero_mul]
      exact z0
    rw [Rat.mul_comm (anchorNum f Y z),←Rat.mul_assoc,Rat.mul_inv_cancel _ h,Rat.one_mul]
    unfold anchorNum
    split
    · exact Rat.le_refl
    exact z0
  have a := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h prob.1) k
  have b := Rat.mul_le_mul_of_nonneg_left prob.2 loss
  grind

/-- A remaining charge array indexed by the actual unplaced original names.
It is independent of how the drawing schedule interleaves the guests. -/
noncomputable def futureBill (A : NativeAnchorState D v O E) (fee : SourceFare F) :=
  ((List.finRange g).map fun i =>
    (((D i).newOrder.drop (A.cur.A i).1).map (fee i)).sum).sum

theorem bill_empty (done : A.cur.done) (fee : SourceFare F) : futureBill A fee=0 := by
  unfold futureBill
  simp only [done _,List.drop_length,List.map_nil,List.sum_nil,rat_sum_const,Rat.mul_zero]

theorem bill_draw (j : Fin g) {hk} (row : A.cur.AnchorRow j hk p)
    {u} (pos : 0<row.mass u) (fee : SourceFare F) :
    futureBill A fee=fee j ((D j).current (A.cur.A j).1 hk)+
      futureBill (A.next good j row u pos) fee := by
  let Q := A.next good j row u pos
  let f (X : NativeAnchorState D v O E) (i : Fin g) :=
    (((D i).newOrder.drop (X.cur.A i).1).map (fee i)).sum
  let hit := fee j ((D j).current (A.cur.A j).1 hk)
  have one (i) : f A i=(if i=j then hit else 0)+f Q i := by
    have depth := congrFun (A.cur.slot_depth_step good j (row.paid u pos).val) i
    by_cases e : i=j
    · subst i
      have n : (Q.cur.A j).1=(A.cur.A j).1+1 := by
        simpa only [SmallCore.bump,ite_true] using! depth
      unfold f
      rw [n,List.drop_eq_getElem_cons hk,List.map_cons,List.sum_cons,ite_eq_left rfl]
      rfl
    have n : (Q.cur.A i).1=(A.cur.A i).1 := by
      simpa only [SmallCore.bump,ite_eq_right (Ne.symm e),Nat.add_zero] using! depth
    unfold f
    rw [ite_eq_right e,Rat.zero_add,n]
  change ((List.finRange g).map (f A)).sum=hit+((List.finRange g).map (f Q)).sum
  rw [List.map_congr_left (fun i _=>one i),rat_sum_map_add,
    Lens.one_site _ (List.nodup_finRange g) (List.mem_finRange j) (fun _=>hit)]

def directIndex (D : AtomDecomposition F K) (label : (i : Fin g)→Fin (F i).order→Fin v)
    (i : Fin g) (x : Fin (F i).order) := ((D i).direct x).map (label i)

theorem direct_read (N : NativeAnchorRun good p A W) (reach : N.Reaches Z tr)
    (i : Fin g) (hk : (A.cur.A i).1 < (D i).newOrder.length) :
    directIndex D Z.cur.label i ((D i).current (A.cur.A i).1 hk) =
      (A.cur.A i).2.directLabels hk :=
  List.map_congr_left (fun _ m=> BulkPulse.retained N reach
    ((D i).all_earlier_placed (good i) _ hk (List.mem_append_left _ m)))

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
