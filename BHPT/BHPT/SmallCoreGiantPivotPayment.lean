module
public import BHPT.SmallCoreGiantPivotHall

@[expose] public section

namespace BHPT.SmallCore.MultiLeaf
open Assisted
variable {F : Family g} {v : Nat} (P : Frames F (Edge.graphComplete v))

def pendingAt (rows : List (Receipt P)) (x : Fin v) : List (Fin (tape P).length) :=
  ((List.finRange (tape P).length).filter (fun i => decide (i∉rows.map Prod.fst))).filter
    (fun i => decide (tailOf P i=x))

def pivotBan (rows : List (Receipt P)) (i : Fin g) : List (Fin v) :=
  placedTargets P i++rowTargets P rows i

theorem pending_at_exact (rows : List (Receipt P)) (x : Fin v) (e : Fin (tape P).length) :
    e∈pendingAt P rows x ↔ e∉rows.map Prod.fst ∧ tailOf P e=x := by
  simp [pendingAt,And.comm]

/-- Direct leaves at one planted pivot, paid in physical R heads.
The finished bill holds distinct real heads even across different
guests sharing that pivot label. Old fringe payments and all
already live low-branch images are excluded. -/
theorem pay_pivot_native (E : List (Edge v)) (nd : E.Nodup)
    (rows : List (Receipt P)) (S R : List (Fin v))
    (apart : ∀ x∈R,x∉S) (rn : R.Nodup) (x : Fin v) (xs : x∈S)
    (total : (pendingAt P rows x).length≤(liveHeads E R x).length)
    (solo : ∀ e∈pendingAt P rows x,
      (bucket (pendingAt P rows x) (copies P).left ((copies P).left e)).length≤
        (Hall.without (liveHeads E R x) (pivotBan P rows ((copies P).left e))).length)
    (disj : ∀ e∈pendingAt P rows x,∀ f∈pendingAt P rows x,
      (copies P).left e≠(copies P).left f→
      ∀ y∈liveHeads E R x,y∈pivotBan P rows ((copies P).left e)→
        y∉pivotBan P rows ((copies P).left f)) :
    ∃ B : (StageCopies P (pendingAt P rows x)).LeafBill (debitForest (Edge.graphComplete v) E)
      (stageAllowed P E rows R (pendingAt P rows x)),
      (E++B.spent).Nodup ∧ ∀ e∈B.spent,e.low∈S ∨ e.high∈S := by
  let L := pendingAt P rows x
  let ban (i : Fin g) := (pivotBan P rows i).filter (fun y => decide (y∈liveHeads E R x))
  have Lnd : L.Nodup := ((List.nodup_finRange _).filter _).filter _
  have hnd : (liveHeads E R x).Nodup := Hall.without_nodup rn
  have bans (i : Fin g) :
      Hall.without (liveHeads E R x) (ban i)=Hall.without (liveHeads E R x) (pivotBan P rows i) := by
    apply List.filter_congr
    intro y ym
    simp [ban,ym]
  have one (a : Fin (tape P).length) (am : a∈L) :
      (bucket L (copies P).left ((copies P).left a)).length≤
        (Hall.without (liveHeads E R x) (ban ((copies P).left a))).length := by
    rw [bans]
    exact solo a am
  have ds (a : Fin (tape P).length) (am : a∈L) (b : Fin (tape P).length) (bm : b∈L)
      (ne : (copies P).left a≠(copies P).left b) (z : Fin v) (zm : z∈ban ((copies P).left a)) :
      z∉ban ((copies P).left b) := by
    intro zh
    exact disj a am b bm ne z (of_decide_eq_true (List.mem_filter.mp zm).2)
      (List.mem_filter.mp zm).1 (List.mem_filter.mp zh).1
  obtain ⟨T⟩ := disjoint_bans_hall L (liveHeads E R x) (copies P).left ban Lnd hnd total one ds
  let head (e : Fin L.length) := T.pick ⟨L.get e,List.get_mem _ _⟩
  have unique {e f : Fin L.length} (h : head e=head f) : e=f := by
    apply Fin.ext
    exact Lnd.eq_of_getElem_eq e.isLt f.isLt (congrArg Subtype.val (T.injective h))
  have atX (e : Fin L.length) : (StageCopies P L).right e=x :=
    (pending_at_exact P rows x _ |>.mp (List.get_mem L e)).2
  have out (e : Fin L.length) : head e∉S := apart _ (Hall.mem_without.mp
    (T.legal ⟨L.get e,List.get_mem _ _⟩).1).1
  let B : (StageCopies P L).LeafBill (debitForest (Edge.graphComplete v) E) (stageAllowed P E rows R L) :=
    ⟨head,fun e => by
      have h := T.legal ⟨L.get e,List.get_mem _ _⟩
      unfold stageAllowed
      rw [atX]
      exact Hall.mem_without.mpr ⟨h.1,fun bad =>
        h.2 (List.mem_filter.mpr ⟨bad,decide_eq_true h.1⟩)⟩,
      fun e => by
        rw [atX]
        exact live_heads_adj E R (fun eq => out e (eq ▸ xs)) (T.legal ⟨L.get e,List.get_mem _ _⟩).1,
      fun _ _ _ h => unique h,
      fun _ _ _ h => unique h,
      fun e f h _ => out f ((atX e ▸ h) ▸ xs)⟩
  refine ⟨B,List.nodup_append.mpr ⟨nd,B.spent_nodup,fun e em f fm eq =>
    (mem_debitForest.mp (B.spent_sub fm)).2 (eq ▸ em)⟩,?_⟩
  intro e em
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp em
  exact (ofDistinct_incident _).elim (fun a => Or.inl (a ▸ ((atX i).symm ▸ xs)))
    (fun a => Or.inr (a ▸ ((atX i).symm ▸ xs)))

end BHPT.SmallCore.MultiLeaf
