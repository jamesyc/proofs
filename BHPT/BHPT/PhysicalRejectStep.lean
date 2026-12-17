module
public import BHPT.PhysicalRejectionLedger

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge Coins Nibble AtomDecomposition Binary
variable {v g K c r pair cap b d : Nat} {F : Family g} {D : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)} {p C η : Rat}
    {good : D.Sound} {A Z : NativeAnchorState D v O E} {W : List (Fin g)} {tr : Trace v}
    {T : AnchorTags v g} {i : Fin g}

theorem masked_cap (bound : T.Bounded C) (vis : Active F)
    (z : Fin v) (f : SourceFare F) (x : Fin (F i).order) (f0 : 0≤f i x)
    (label : (i : Fin g)→Fin (F i).order→Fin v)
    (short : ((D i).direct x).length≤2) :
    maskedFare D T z f label vis i x≤C^4*f i x := by
  have eq (L : List (Fin (F i).order)) :
      (L.map fun a=>gate T z (vis i a) (label i a)).prod=
        (((L.filter (vis i)).map (label i)).map fun y=>T.direct y z).prod := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      unfold gate at ih
      cases t : vis i a <;> simp only [List.map_cons,List.prod_cons,gate,List.filter_cons,t,
        Bool.false_eq_true,ite_false,ite_true,Rat.one_mul,ih]
  have len : ((((D i).direct x).filter (vis i)).map (label i)).length≤2 := by
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) short
  have a := Rat.mul_le_mul_of_nonneg_right (T.raw_interval bound i _ len z).2 f0
  rw [maskedFare,eq,baseFare]
  rw [AnchorTags.raw] at a
  apply Rat.le_trans _ a
  grind only

theorem masked_at_gate (H : BulkBoard R v c) (path : H.Rails r pair cap b d i)
    (ok : A.ShortReady H.bank.roster H.reach pair cap b)
    (N : NativeAnchorRun good p A W) (hit : N.Reaches Z tr)
    {hk} (row : A.cur.AnchorRow i hk p) (z : Fin v)
    (allowed : A.cur.S.allowed i ((A.cur.A i).2.predecessorGuard hk)
       ((A.cur.A i).2.earlierLabels hk) ((A.cur.A i).2.directLabels hk) z=true)
    (f : SourceFare F) :
    maskedFare D row.tags z f Z.cur.label (activeGuard H r z Z.cur.label) i
        ((D i).current (A.cur.A i).1 hk)=
      row.tags.raw i ((A.cur.A i).2.directLabels hk) z*f i ((D i).current (A.cur.A i).1 hk) := by
  classical
  have live {y} (m : y∈(D i).direct ((D i).current (A.cur.A i).1 hk)) :
      activeGuard H r z Z.cur.label i y=true := by
    rw [activeGuard]
    split
    · obtain ⟨_,a,t,_⟩ := AnchorGuardStock.rules allowed
      rw [ok.2.2.2.1,ok.2.2.2.2.1] at a t
      unfold watching watchAt
      apply decide_eq_true
      refine ⟨fun e=> a (radius_widen path.radius e),?_⟩
      intro u mem near
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mem
      have member : q∈((D i).earlier ((D i).current (A.cur.A i).1 hk)).flatMap (D i).direct :=
        List.mem_flatMap.mpr ⟨y,List.mem_append_left _ m,mq⟩
      rw [BulkPulse.retained _ hit ((D i).direct_predecessors_of_predecessors_placed
        (good i) _ hk member)] at near
      exact t _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,member,rfl⟩))
        (radius_widen path.radius near)
    rfl
  rw [maskedFare,baseFare,←direct_read N hit i hk,AnchorTags.raw,directIndex,List.map_map]
  have e (y) (m : y∈(D i).direct ((D i).current (A.cur.A i).1 hk)) :
      gate row.tags z (activeGuard H r z Z.cur.label i y) (Z.cur.label i y)=
        ((fun t=>row.tags.direct t z) ∘ Z.cur.label i) y := by
    rw [gate,ite_eq_left (live m)];rfl
  rw [List.map_congr_left e]
  grind only

theorem measure_kept (f : Fin v→Rat) (Y : Fin v→Bool) (z : Fin v)
    (cap : ∀ y,0≤f y ∧ f y≤C^4) (e0 : 0≤η)
    (full : Box (anchorSum f-(v:Rat)) (η*(v:Rat)))
    (prob : 0≤anchorMeasure f Y z ∧ anchorMeasure f Y z≤p)
    {u : Fin v} (pos : 0<anchorMeasure f Y u) (keep : Y z=true) :
    f z≤(v:Rat)*anchorMeasure f Y z+η*(v:Rat)*p := by
  have h := (anchor_denom_bounds f Y _ _ cap full).2
  have nz : anchorSum (anchorNum f Y)≠0 := by
    intro e
    rw [anchorMeasure,e,Rat.inv_zero,Rat.mul_zero] at pos
    exact Rat.lt_irrefl pos
  have t : anchorMeasure f Y z*anchorSum (anchorNum f Y)=f z := by
    rw [anchorMeasure,Rat.mul_assoc,Rat.inv_mul_cancel _ nz,Rat.mul_one]
    exact ite_eq_left keep
  have k := Rat.mul_le_mul_of_nonneg_left h prob.1
  have a := Rat.mul_le_mul_of_nonneg_left prob.2 (Rat.mul_nonneg e0 (Rat.natCast_nonneg (a:=v)))
  grind only

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
