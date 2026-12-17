module
public import BHPT.SmallCoreCourtPivots

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {spare : Nat}

namespace Court
variable (V : Z.Court spare) {E : List (Edge (m+1+p))}

variable {V} {q : binQuota n F m D}
namespace Progress
variable (W : V.Progress q E)


abbrev unpaid := (List.finRange (tape V.frames).length).filter
  (fun e => decide (e∉W.rows.map Prod.fst))

theorem due {e : Fin (tape V.frames).length} : e∈W.unpaid ↔ e∉W.rows.map Prod.fst := by
  simp [unpaid]

theorem unpaid_nd : W.unpaid.Nodup := (List.nodup_finRange _).filter _

abbrev loss (i : Fin V.groups.length) :=
  headLoss Z.regLabels (placedTargets V.frames i) +
    headLoss Z.regLabels (rowTargets V.frames W.rows i)

variable (L : List (Fin (tape V.frames).length))

theorem paint (ln : L.Nodup) (sub : L⊆W.unpaid)
    (zone : ∀ e∈L,tailOf V.frames e∈Z.fringeLabels) (k : Nat)
    (guests : ∀ e∈L,(bucket L (copies V.frames).left ((copies V.frames).left e)).length≤k)
    (tails : ∀ e∈L,(pendingAt V.frames [] (tailOf V.frames e)).length≤k)
    (fits : ∀ e∈L,k+(targetsInto W.ledger Z.regLabels (tailOf V.frames e)).length+
        W.loss ((copies V.frames).left e)≤Z.regLabels.length) :
    ∃ W' : V.Progress q E,W'.rows.map Prod.fst=W.rows.map Prod.fst++L := by
  have fresh (e) (em : e∈L) := W.due.mp (sub em)
  have left (i : Fin V.groups.length) : (StageCopies V.frames L).leftDegree i≤k := by
    apply Nat.le_trans (Nat.le_of_eq (BlockEligibility.Internal.restrict_degree L (copies V.frames).left i))
    cases h : bucket L (copies V.frames).left i with
    | nil => exact Nat.zero_le _
    | cons e es =>
      have em : e∈bucket L (copies V.frames).left i := h.symm ▸ List.mem_cons_self
      have eq : (copies V.frames).left e=i := of_decide_eq_true (List.mem_filter.mp em).2
      rw [←h,←eq]
      exact guests _ (List.mem_filter.mp em).1
  have right (x : Fin (m+1+p)) : (StageCopies V.frames L).rightDegree x≤k := by
    apply Nat.le_trans (Nat.le_of_eq (BlockEligibility.Internal.restrict_degree L (tailOf V.frames) x))
    by_cases h : ∃ e∈L,tailOf V.frames e=x
    · obtain ⟨e,em,rfl⟩ := h
      refine Nat.le_trans (List.Nodup.length_le_of_subset (ln.filter _) ?_) (tails e em)
      intro u um
      exact (pending_at_exact _ _ _ _).mpr ⟨by simp,of_decide_eq_true (List.mem_filter.mp um).2⟩
    · have z : bucket L (tailOf V.frames) x=[] := by
        apply List.filter_eq_nil_iff.mpr
        exact fun e em eq => h ⟨e,em,of_decide_eq_true eq⟩
      rw [z]; exact Nat.zero_le _
  obtain ⟨B,_,_,_⟩ := W.valid.pay _ Z.fringeLabels Z.regLabels
    (fun _ h => Z.reg_off_fringe h) (Z.block_labels_nd (List.nodup_finRange _)) L ln fresh
    (fun i => zone _ (List.get_mem _ i)) k left right
    (fun i => by rw [Nat.add_assoc];exact fits _ (List.get_mem _ i))
  let W' := W.advance L B ln fresh zone
  have eq : W'.rows=W.rows++W.receipts L B := (List.append_assoc _ _ _).symm
  exact ⟨W',by rw [eq,List.map_append,W.receipt_ids]⟩

theorem seat_image {i : Fin V.groups.length} (h : i.val<V.seats.length) :
    V.groups.get i=V.seats[i.val].group := by
  change (V.seats.map Crown.group++V.sides)[i.val]=_
  rw [List.getElem_append_left (by simpa using h),List.getElem_map]

theorem side_image {i : Fin V.groups.length} (h : ¬i.val<V.seats.length) :
    V.groups.get i∈V.sides := by
  change (V.seats.map Crown.group++V.sides)[i.val]∈_
  rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h)]
  exact List.getElem_mem _

abbrev loadAt (i : Fin V.groups.length) :=
  (bucket W.unpaid (copies V.frames).left i).length

theorem seat_budget (input : SortedInput F n m) (i : Fin V.groups.length)
    (h : i.val<V.seats.length) : W.loadAt i+W.loss i ≤ n := by
  have nd : (W.rows.map Prod.fst++W.unpaid).Nodup := List.nodup_append.mpr
    ⟨W.valid.IDs,W.unpaid_nd,fun _ am _ bm e => (W.due.mp bm) (e ▸ am)⟩
  let c := V.seats[i.val]
  have hit : c.center∈placedTargets V.frames i := by
    change c.center∈(V.groups.get i).poses
    rw [seat_image h]
    exact c.planted
  have budget := V.seat_limit c.used input _ nd i hit
  have count : (bucket (W.rows.map Prod.fst) (copies V.frames).left i).length=
      (rowTargets V.frames W.rows i).length := by
    simp only [bucket,List.filter_map,List.length_map,rowTargets,Function.comp_def]
  have sub : headLoss Z.regLabels (rowTargets V.frames W.rows i)≤
      (rowTargets V.frames W.rows i).length := List.length_filter_le _ _
  have eq : bucket (W.rows.map Prod.fst++W.unpaid) (copies V.frames).left i =
      bucket (W.rows.map Prod.fst) (copies V.frames).left i ++
      bucket W.unpaid (copies V.frames).left i := List.filter_append _ _
  rw [eq,List.length_append,count] at budget
  unfold loadAt loss
  omega

end Progress
end Court
end BHPT.SmallCore.Regular.Layout
