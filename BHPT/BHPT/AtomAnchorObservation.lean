module
public import BHPT.AtomSkeletonWeightedScale

@[expose] public section

/-! Genuine new-anchor observations of fixed original source weights.
A subsequently selected small host set is served by the simultaneous
prelisted rows, without changing the conditional law. -/
namespace BHPT.AtomPrep.FamilyAnchorState

open PinMerge Coins Nibble
variable {g K v : Nat} {F : Family g} {D : AtomDecomposition F K}
variable {O : Fin g→List (Fin v)} {E : List (Edge v)}

abbrev SourceWeight (F : Family g) := (i : Fin g)→Fin (F i).order→Nat

def measuredRow (S : FamilyAnchorState D v O E) (w : SourceWeight F)
    (Y : List (Fin v)) (i : Fin g) : Nat :=
  (((D i).placedIDs (S.A i).1).map (fun a => if S.label i a∈Y then w i a else 0)).sum

def measuredWeight (S : FamilyAnchorState D v O E) (w : SourceWeight F) (Y : List (Fin v)) : Nat :=
  Series (S.measuredRow w Y)

theorem measured_row_advance (S : FamilyAnchorState D v O E) (good : D.Sound)
    (i j : Fin g) {tag : AnchorTags v g} {hk : (S.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (S.A i).2 S.S i tag hk (O i) E charge)
    (w : SourceWeight F) (Y : List (Fin v)) :
    (S.advance good i R).measuredRow w Y j = S.measuredRow w Y j+
      (if i=j then (if R.site∈Y then w i ((D i).current (S.A i).1 hk) else 0) else 0) := by
  have depth := congrFun (S.slot_depth_step good i R) j
  by_cases g : i=j
  · subst j
    have next : ((S.advance good i R).A i).1=(S.A i).1+1 := by
      simpa only [SmallCore.bump,ite_true] using depth
    unfold measuredRow
    rw [next,(D i).placed_succ _ hk,List.map_append,List.sum_append]
    have fixed : (((D i).placedIDs (S.A i).1).map
        (fun a => if (S.advance good i R).label i a∈Y then w i a else 0)).sum =
        (((D i).placedIDs (S.A i).1).map
        (fun a => if S.label i a∈Y then w i a else 0)).sum := by
      congr 1
      apply List.map_congr_left
      intro a ha
      have immutable := S.previous_label good i i R ha
      change (S.advance good i R).label i a=S.label i a at immutable
      rw [immutable]
    have fresh : (S.advance good i R).label i ((D i).current (S.A i).1 hk)=R.site := S.next_label good i R
    rw [fixed,List.map_singleton,List.sum_singleton,fresh,ite_eq_left rfl]
  · have d : ((S.advance good i R).A j).1=(S.A j).1 := by
      simpa only [SmallCore.bump,ite_eq_right g,Nat.add_zero] using depth
    unfold measuredRow
    rw [d,ite_eq_right g,Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro a h
    have p := S.previous_label good i j R h
    change (S.advance good i R).label j a=S.label j a at p
    rw [p]

theorem weight_advance (S : FamilyAnchorState D v O E) (good : D.Sound)
    (i : Fin g) {tag : AnchorTags v g} {hk : (S.A i).1<(D i).newOrder.length} {charge}
    (R : OriginalAnchorReceipt (S.A i).2 S.S i tag hk (O i) E charge)
    (w : SourceWeight F) (Y : List (Fin v)) :
    (S.advance good i R).measuredWeight w Y=S.measuredWeight w Y+
      (if R.site∈Y then w i ((D i).current (S.A i).1 hk) else 0) := by
  let amt := if R.site∈Y then w i ((D i).current (S.A i).1 hk) else 0
  have e : (S.advance good i R).measuredRow w Y=
      SmallCore.bump (S.measuredRow w Y) i amt :=
    funext (fun j => S.measured_row_advance good i j R w Y)
  change Series _=Series (S.measuredRow w Y)+amt
  rw [e,SmallCore.bump_total]

def scheduledWeights (D : AtomDecomposition F K) (w : SourceWeight F) :
    List (Fin g)→List Nat
  | [] => []
  | i::tail =>
      (if k : (D i).newOrder.length-Binary.load (i::tail) id i<(D i).newOrder.length then
        w i ((D i).current _ k) else 0)::scheduledWeights D w tail

theorem scheduled_weights_length (D : AtomDecomposition F K) (w : SourceWeight F) (W : List (Fin g)) :
    (scheduledWeights D w W).length=W.length := by
  induction W with
  | nil => rfl
  | cons i tail ih => simp only [scheduledWeights,List.length_cons,ih]

theorem scheduled_weights_step (S : FamilyAnchorState D v O E) (w : SourceWeight F) (i : Fin g)
    (tail : List (Fin g)) (h : S.todoBalance (i::tail)) (hk : (S.A i).1<(D i).newOrder.length) :
    scheduledWeights D w (i::tail)=w i ((D i).current (S.A i).1 hk)::scheduledWeights D w tail := by
  have pos : (D i).newOrder.length-Binary.load (i::tail) id i=(S.A i).1 := by
    have e := h i
    omega
  simp only [scheduledWeights,pos,dite_eq_left hk]

namespace NativeAnchorRun
open BHPT.SmallCore.ForestRun (weightedHits)
variable {p : Rat} {good : D.Sound} {A : NativeAnchorState D v O E} {W : List (Fin g)}

theorem actual_weighted_mean (R : NativeAnchorRun good p A W)
    (bal : A.cur.todoBalance W) (w : SourceWeight F) (Y : List (Fin v)) (f : Nat→Rat) :
    R.mean (fun S _ => f (S.cur.measuredWeight w Y))=
      R.mean (fun _ tr => f (A.cur.measuredWeight w Y+weightedHits Y (scheduledWeights D w W) tr)) := by
  induction R generalizing f with
  | finish => simp only [mean,weightedHits,scheduledWeights,Nat.add_zero]
  | draw P i W hk row next ih =>
    simp only [mean,anchorSum]
    congr 1
    apply List.map_congr_left
    intro u _
    by_cases h : 0<row.mass u
    · rw [dite_eq_left h,dite_eq_left h]
      let paid := (row.paid u h).val
      have eq := (row.paid u h).property
      have bal' := P.cur.todo_balance_step good i bal paid
      rw [ih u h bal' f]
      congr 1
      apply congrArg (next u h).mean
      funext S tr
      have now := P.cur.weight_advance good i paid w Y
      change ((P.next good i row u h).cur.measuredWeight w Y) =
        P.cur.measuredWeight w Y+(if paid.site∈Y then w i ((D i).current (P.cur.A i).1 hk) else 0) at now
      rw [now,eq,P.cur.scheduled_weights_step w i W bal hk]
      simp only [weightedHits,Nat.add_assoc]
    · rw [dite_eq_right h,dite_eq_right h]

theorem actual_weighted_dyadic_tail (R : NativeAnchorRun good p A W) (bal : A.cur.todoBalance W)
    (w : SourceWeight F) (Y : List (Fin v)) (p0 : 0≤p)
    (s : Rat) (s0 : 0≤s) (width : ∀ b∈scheduledWeights D w W,(b:Rat)*s≤1/2)
    (low high d bits limit : Nat) (rise : 1≤(low:Rat)*s)
    (fall : (high:Rat)*(2*s*((Y.length:Rat)*p))≤1/2)
    (sumCap : (scheduledWeights D w W).sum≤high*d) (target : low*(d+bits)≤limit) :
    (2:Rat)^bits*R.mean (fun S _ => indicator (decide (A.cur.measuredWeight w Y+limit≤S.cur.measuredWeight w Y)))≤1 := by
  rw [R.actual_weighted_mean bal w Y (fun n => indicator (decide (A.cur.measuredWeight w Y+limit≤n)))]
  simp only [Nat.add_le_add_iff_left]
  exact R.dyadic_weighted_tail Y (scheduledWeights D w W) (scheduled_weights_length D w W)
    p0 s s0 width low high d bits limit rise fall sumCap target

end NativeAnchorRun
end BHPT.AtomPrep.FamilyAnchorState
