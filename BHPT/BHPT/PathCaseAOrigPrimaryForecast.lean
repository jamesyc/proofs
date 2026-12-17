module
public import BHPT.PhysicalPrimaryForecast
public import BHPT.PathCaseAOrigDrift

@[expose] public section

namespace BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
open PinMerge Coins Nibble AtomDecomposition Binary BulkSnapshot
variable {v g K c r pair cap b d : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {O : Fin g→List (Fin v)} {E : List (Edge v)} {p C η : Rat}
    {good : U.Sound} {A Z : NativeAnchorState U v O E} {W : List (Fin g)} {tr : Trace v}
    {i : Fin g}
theorem masked_at_original_gate (H : BulkBoard R v c) (path : H.OriginalRails U r pair cap b d i)
    (dom : D.Recrop U)
    (ok : A.ShortReady H.bank.roster H.reach pair cap b)
    (N : NativeAnchorRun good p A W) (hit : N.Reaches Z tr)
    {hk} (row : A.cur.AnchorRow i hk p) (z : Fin v)
    (allowed : A.cur.S.allowed i ((A.cur.A i).2.predecessorGuard hk)
       ((A.cur.A i).2.earlierLabels hk) ((A.cur.A i).2.directLabels hk) z=true)
    (f : SourceFare F) :
    maskedFare U row.tags z f Z.cur.label (activeGuard H r z Z.cur.label) i
        ((U i).current (A.cur.A i).1 hk)=
      row.tags.raw i ((A.cur.A i).2.directLabels hk) z*f i ((U i).current (A.cur.A i).1 hk) := by
  classical
  have live {y} (m : y∈(U i).direct ((U i).current (A.cur.A i).1 hk)) :
      activeGuard H r z Z.cur.label i y=true := by
    rw [activeGuard]
    split
    · obtain ⟨_,a,t,_⟩ := AnchorGuardStock.rules allowed
      rw [ok.2.2.2.1,ok.2.2.2.2.1] at a t
      unfold watching watchAt directIndex
      rw [dom.direct i]
      apply decide_eq_true
      refine ⟨fun e=> a (radius_widen path.radius e),?_⟩
      intro u mem near
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mem
      have member : q∈((U i).earlier ((U i).current (A.cur.A i).1 hk)).flatMap (U i).direct :=
        List.mem_flatMap.mpr ⟨y,List.mem_append_left _ m,mq⟩
      rw [BulkPulse.retained _ hit ((U i).direct_predecessors_of_predecessors_placed
        (good i) _ hk member)] at near
      exact t _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,member,rfl⟩))
        (radius_widen path.radius near)
    rfl
  rw [maskedFare,baseFare,←direct_read N hit i hk,AnchorTags.raw,directIndex,List.map_map]
  have e (y) (m : y∈(U i).direct ((U i).current (A.cur.A i).1 hk)) :
      gate row.tags z (activeGuard H r z Z.cur.label i y) (Z.cur.label i y)=
        ((fun t=>row.tags.direct t z) ∘ Z.cur.label i) y := by
    rw [gate,ite_eq_left (live m)];rfl
  rw [List.map_congr_left e]
  grind only

variable (H : BulkBoard R v c) (P : NativeAnchorPaint v g c)
    (path : ∀ i,H.OriginalRails U r pair cap b d i) (dom : D.Recrop U)
    (bounded : ((aux P).tags H.status H.tape).Bounded C)
    (full : ∀ i (Y : Trace v),Y.length≤2→FixedQueryGood H.geometry r i Y→
      Box (anchorSum (((aux P).tags H.status H.tape).raw i Y)-(v:Rat)) (η*(v:Rat)))
    (e0 : 0≤η) (p0 : 0≤p)
    (N : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (ok : H.OriginalPosted P pair cap b N) (reach : N.Reaches Z tr)

include path dom bounded full e0 p0 bal ok reach in
theorem forecast_on_original (z : Fin v) (w : SourceWeight F) :
    futureBill A (maskedFare U ((aux P).tags H.status H.tape) z (asFare w) Z.cur.label
      (activeGuard H r z Z.cur.label)) ≤
      (v:Rat)*primaryExpected w z N tr+
      ((scheduledWeights U w W).sum:Rat)*(η*(v:Rat)*p)+C^4*futureBill A (lostFare Z z w) := by
  induction N generalizing tr with
  | finish Z done =>
    rw [bill_empty done,bill_empty done,primaryExpected,Rat.mul_zero]
    change 0≤0+((0:Nat):Rat)*_+_
    rw [Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero,Rat.mul_zero,Rat.add_zero]
    exact Rat.le_refl
  | draw Q i W hk row next ih =>
    cases tr with
    | nil => exact False.elim reach
    | cons u tail =>
      obtain ⟨pos,rest⟩ := reach
      have suf := ih u pos (Q.cur.todo_balance_step good i bal (row.paid u pos).val)
        (ok.2.2 u pos) rest
      have hit : (NativeAnchorRun.draw Q i W hk row next).Reaches Z (u::tail) := ⟨pos,rest⟩
      obtain ⟨far,_⟩ := (path i).support good ok.1 hk
      have j := (good i).earlierSmall ((U i).current (Q.cur.A i).1 hk)
      simp only [AnchorTopology.earlier,List.length_append] at j
      have two : ((Q.cur.A i).2.directLabels hk).length≤2 := by
        change (((U i).direct ((U i).current (Q.cur.A i).1 hk)).map (Q.cur.A i).2.label).length≤2
        rw [List.length_map]
        omega
      have bound := ((aux P).tags H.status H.tape).raw_interval bounded i _ two
      have same := ok.2.1.1
      let x := (U i).current (Q.cur.A i).1 hk
      let T := (aux P).tags H.status H.tape
      let vis := activeGuard H r z Z.cur.label
      have v0 : 0≤(v:Rat) := Rat.natCast_nonneg
      have w0 : 0≤(w i x:Rat) := Rat.natCast_nonneg
      have j : maskedFare U T z (asFare w) Z.cur.label vis i x≤
          (v:Rat)*(row.mass z*(w i x:Rat))+(w i x:Rat)*(η*(v:Rat)*p)+C^4*lostFare Z z w i x := by
        by_cases m : z∈guards Z i x
        · rw [lostFare,ite_eq_left m]
          have h0 := Rat.add_nonneg (Rat.mul_nonneg v0 (Rat.mul_nonneg (row.bounds z).1 w0))
            (Rat.mul_nonneg w0 (Rat.mul_nonneg (Rat.mul_nonneg e0 v0) p0))
          have short : ((U i).direct x).length≤2 := by
            have h := (good i).earlierSmall x
            simp only [AnchorTopology.earlier,List.length_append] at h
            omega
          exact Rat.le_trans (masked_cap bounded vis z (asFare w) x w0 _ short)
            (by unfold asFare; grind only)
        have allow : Q.cur.S.allowed i ((Q.cur.A i).2.predecessorGuard hk)
            ((Q.cur.A i).2.earlierLabels hk) ((Q.cur.A i).2.directLabels hk) z=true :=
          decide_eq_true fun t=>m (reject_at _ hit i hk t)
        have h := full i _ two far
        rw [←same] at h bound
        have a := measure_kept _ _ z bound e0 h (row.bounds z) pos allow
        have e := masked_at_original_gate H (path i) dom ok.1 _ hit row z allow (asFare w)
        unfold T
        rw [←same,e,
          lostFare,ite_eq_right m, Rat.mul_zero,Rat.add_zero]
        change (row.tags.raw i _ z)*(asFare w i x)≤(v:Rat)*(row.mass z*(w i x:Rat))+(w i x:Rat)*(η*(v:Rat)*p)
        change _ ≤ (v:Rat)*row.mass z+_ at a
        have b := Rat.mul_le_mul_of_nonneg_right a w0
        unfold asFare
        unfold x at *
        grind only
      rw [primaryExpected,dite_eq_left pos,Rat.mul_add,next_source_at w i hk,
        Q.cur.scheduled_weights_step w i W bal hk,List.sum_cons,Rat.natCast_add,Rat.add_mul,
        bill_draw (good:=good) i row pos,bill_draw (good:=good) i row pos]
      have step := rat_add_le j suf
      unfold x vis T at step
      exact Rat.le_trans step (by grind only)

end BHPT.AtomPrep.FamilyAnchorState.NativeAnchorRun
