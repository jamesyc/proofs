module
public import BHPT.SmallCoreCourtProgress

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


structure Served (done : List (Fin (m+1))) : Prop where
  past : ∀ a∈W.fresh,∃ x∈done,tailOf V.frames a.1=activeHost p x
  total : ∀ x∈done, ∀ e,tailOf V.frames e=activeHost p x → e∈W.rows.map Prod.fst

abbrev still (x : Fin (m+1)) := pendingAt V.frames W.rows (activeHost p x)

theorem still_clean (x : Fin (m+1)) : (W.still x).Nodup :=
  ((List.nodup_finRange _).filter _).filter _

theorem spent_slot (thin : 30*β≤1) {x : Fin (m+1)} (xm : x∈excluded F m D) :
    (V.heads q x).length+(W.still x).length≤(V.tickets x).length := by
  let paid := (V.firstRows q x).map Prod.fst
  have len : paid.length=(V.heads q x).length := by
    rw [show paid=_ from V.row_ids q x,List.length_take,Nat.min_eq_left (V.enough_heads q thin xm)]
  have cover : paid⊆W.rows.map Prod.fst := by
    intro u h
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨a,List.mem_append_left _ (List.mem_flatMap.mpr ⟨x,xm,am⟩),rfl⟩
  have nd : (paid++W.still x).Nodup := by
    refine List.nodup_append.mpr ⟨?_,W.still_clean x,?_⟩
    · rw [show paid=_ from V.row_ids q x]
      exact (List.take_sublist _ _).nodup (((List.nodup_finRange _).filter _).filter _)
    · rintro a am b bm rfl
      exact (pending_at_exact _ _ _ _|>.mp bm).1 (cover am)
  have sub : paid++W.still x ⊆ V.tickets x := by
    intro e em
    rcases List.mem_append.mp em with h|h
    · rw [show paid=_ from V.row_ids q x] at h
      exact (List.take_sublist _ _).subset h
    · exact (pending_at_exact _ _ _ _).mpr ⟨by simp,(pending_at_exact _ _ _ _|>.mp h).2⟩
  simpa only [List.length_append,len] using nd.length_le_of_subset sub

variable {W} {done : List (Fin (m+1))} (S : W.Served done)
  (sub : done⊆excluded F m D) {x : Fin (m+1)} (xm : x∈excluded F m D) (xn : x∉done)
include S xn in
theorem untouched (xm : x∈excluded F m D) :
    liveHeads W.ledger Z.regLabels (activeHost p x)=liveHeads E Z.regLabels (activeHost p x) := by
  have xf := Z.primary_sub_fringe (List.mem_map.mpr ⟨x,xm,rfl⟩)
  rw [liveHeads,W.target_untouched xf]
  · rfl
  intro a am atX
  obtain ⟨z,zm,az⟩ := S.past _ am
  exact xn ((show z=x from Fin.ext (congrArg (fun u : Fin (m+1+p) => u.val)
    (az.symm.trans atX))) ▸ zm)

include S sub xm xn in
theorem no_repeat {i : Fin V.groups.length} (ix : activeHost p x∈placedTargets V.frames i)
    {y : Fin (m+1+p)} (yr : y∈Z.regLabels) :
    y∉rowTargets V.frames W.rows i := by
  intro h
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp h
  obtain ⟨aa,eq⟩ := List.mem_filter.mp am
  rcases List.mem_append.mp aa with first|new
  · exact Z.reg_off_fringe yr (V.fringe_row_inside q first).2
  obtain ⟨z,zm,az⟩ := S.past a new
  have old := V.pivot_entry _ az
  rw [of_decide_eq_true eq] at old
  obtain ⟨_,hx,_⟩ := V.find xm _ ix
  obtain ⟨_,hz,_⟩ := V.find (sub zm) _ old
  exact xn ((hz.symm.trans hx) ▸ zm)

include S sub xm xn in
theorem individual (input : SortedInput F n m)
    (space : n≤(liveHeads W.ledger Z.regLabels (activeHost p x)).length)
    {e : Fin (tape V.frames).length} (em : e∈W.still x) :
    (bucket (W.still x) (copies V.frames).left ((copies V.frames).left e)).length≤
      (Hall.without (liveHeads W.ledger Z.regLabels (activeHost p x))
        (pivotBan V.frames W.rows ((copies V.frames).left e))).length := by
  let i := (copies V.frames).left e
  let palette := liveHeads W.ledger Z.regLabels (activeHost p x)
  let deny := (placedTargets V.frames i).filter (fun y => decide (y∈Z.regLabels))
  have ix := V.pivot_entry _ (pending_at_exact _ _ _ _|>.mp em).2
  have eq : Hall.without palette deny=Hall.without palette (pivotBan V.frames W.rows i) := by
    apply List.filter_congr
    intro y ym
    have yr := (Hall.mem_without.mp ym).1
    have no := no_repeat S sub xm xn ix yr
    simp [deny,pivotBan,yr,no,i]
  have bound := mask_length palette deny (Hall.without_nodup (Z.block_labels_nd (List.nodup_finRange _)))
  change palette.length≤(Hall.without palette deny).length+deny.length at bound
  rw [eq] at bound
  have cap := V.seat_limit xm input (W.still x) (W.still_clean x) i ix
  exact Nat.le_of_add_le_add_right (Nat.le_trans cap (Nat.le_trans space bound))

include S sub xm xn in
theorem pivot_step (A : V.Opening E) (input : SortedInput F n m) (host : m+1+p=2*n+1)
    (thin : 100*Z.fringeLabels.length≤n) (ss : 10*spare≤n) (rate : 30*β≤1) :
    ∃ W' : V.Progress q E, W'.Served (x::done) := by
  have xf := Z.primary_sub_fringe (List.mem_map.mpr ⟨x,xm,rfl⟩)
  have total : (W.still x).length≤(liveHeads W.ledger Z.regLabels (activeHost p x)).length := by
    rw [untouched S xn xm]
    exact Nat.le_of_add_le_add_left (Nat.le_trans (W.spent_slot rate xm)
      (V.paid_total A input host q xm))
  have space : n≤(liveHeads W.ledger Z.regLabels (activeHost p x)).length := by
    rw [untouched S xn xm]
    exact V.paid_solo A input host thin ss xm
  have apart (e : Fin (tape V.frames).length) (em : e∈W.still x)
      (f : Fin (tape V.frames).length) (fm : f∈W.still x)
      (ne : (copies V.frames).left e≠(copies V.frames).left f)
      (y : Fin (m+1+p)) (ym : y∈liveHeads W.ledger Z.regLabels (activeHost p x))
      (he : y∈pivotBan V.frames W.rows ((copies V.frames).left e))
      (hf : y∈pivotBan V.frames W.rows ((copies V.frames).left f)) : False := by
    have yr := (Hall.mem_without.mp ym).1
    have a := V.pivot_entry _ (pending_at_exact _ _ _ _|>.mp em).2
    have b := V.pivot_entry _ (pending_at_exact _ _ _ _|>.mp fm).2
    exact V.seat_disjoint xm ne a b _ yr
      ((List.mem_append.mp he).resolve_right (no_repeat S sub xm xn a yr))
      ((List.mem_append.mp hf).resolve_right (no_repeat S sub xm xn b yr))
  obtain ⟨B,_,_⟩ := pay_pivot_native V.frames W.ledger W.valid.hostND W.rows Z.fringeLabels
    Z.regLabels (fun _ h => Z.reg_off_fringe h) (Z.block_labels_nd (List.nodup_finRange _))
    (activeHost p x) xf total (fun _ em => individual S sub xm xn input space em) apart
  let W' := W.advance (W.still x) B (W.still_clean x)
    (fun _ h => (pending_at_exact _ _ _ _|>.mp h).1)
    (fun _ h => (pending_at_exact _ _ _ _|>.mp h).2.symm ▸ xf)
  have more : (W.receipts (W.still x) B).map Prod.fst=W.still x := W.receipt_ids _ B
  refine ⟨W',?_,?_⟩
  · intro a am
    rcases List.mem_append.mp am with old|new
    · obtain ⟨z,zm,atZ⟩ := S.past _ old
      exact ⟨z,List.mem_cons_of_mem _ zm,atZ⟩
    have m : a.1∈W.still x := by rw [←more]; exact List.mem_map_of_mem new
    exact ⟨x,List.mem_cons_self,(pending_at_exact _ _ _ _|>.mp m).2⟩
  · intro y ym e same
    have eq : W'.rows=W.rows++W.receipts (W.still x) B := List.append_assoc _ _ _ |>.symm
    rw [eq,List.map_append,more,List.mem_append]
    rcases List.mem_cons.mp ym with eq|prior
    · subst y
      by_cases h : e∈W.rows.map Prod.fst
      · exact .inl h
      · exact .inr ((pending_at_exact _ _ _ _).mpr ⟨h,same⟩)
    · exact .inl (S.total y prior e same)

theorem serve (V : Z.Court spare) (q : binQuota n F m D)
    (A : V.Opening E) (input : SortedInput F n m) (host : m+1+p=2*n+1)
    (thin : 100*Z.fringeLabels.length≤n) (ss : 10*spare≤n) (rate : 30*β≤1)
    (xs : List (Fin (m+1))) (nd : xs.Nodup) (sub : xs⊆excluded F m D) :
    ∃ W : V.Progress q E, W.Served xs := by
  induction xs with
  | nil =>
    refine ⟨Progress.initial A q rate,fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons x xs ih =>
    have st : xs⊆excluded F m D := fun _ h => sub (List.mem_cons_of_mem _ h)
    obtain ⟨nx,nt⟩ := List.nodup_cons.mp nd
    obtain ⟨W,S⟩ := ih nt st
    exact pivot_step S st (sub List.mem_cons_self) nx A input host thin ss rate

end Progress
end Court
end BHPT.SmallCore.Regular.Layout
