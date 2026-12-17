module
public import BHPT.SmallCoreCourtStages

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


abbrev light (i : Fin V.groups.length) :=
  decide (i.val<V.seats.length ∧ W.loadAt i≤9*n/10)

abbrev secondary (V : Z.Court spare) (i : Fin V.groups.length) :=
  decide (i.val<V.seats.length)

variable {W} (S : W.Served (excluded F m D)) (out : V.OutletRates E)
    (input : SortedInput F n m) (host : m+1+p=2*n+1)
    (thin : 100*Z.fringeLabels.length≤n)

include S out input host thin in
theorem paint_light :
    ∃ W' : V.Progress q E, W'.rows.map Prod.fst=W.rows.map Prod.fst++W.strip W.light := by
  let L := W.strip W.light
  have rate (e) (em : e∈L) :
      tailOf V.frames e∈Z.fringeLabels ∧
      (targetsInto W.ledger Z.regLabels (tailOf V.frames e)).length=0 ∧
      100*(pendingAt V.frames [] (tailOf V.frames e)).length≤51*n := by
    have s := (primary_done S).outlet (List.mem_filter.mp em).1
      ((of_decide_eq_true (List.mem_filter.mp em).2).1)
    have zone := Hall.mem_without.mp (Z.donor_sub_outer s.1)
    have none (a) (am : a∈W.fresh) (eq : tailOf V.frames a.1=tailOf V.frames e) : False := by
      obtain ⟨x,xm,tx⟩ := S.past a am
      exact zone.2 (List.mem_map.mpr ⟨x,xm,tx.symm.trans eq⟩)
    obtain ⟨clear,cap⟩ := out _ s
    exact ⟨zone.1, by rw [W.target_untouched zone.1 none,clear];rfl,cap⟩
  apply W.paint L (W.unpaid_nd.filter _) (fun _ em => (List.mem_filter.mp em).1)
    (fun e em => (rate e em).1) (9*n/10)
  · intro e em
    exact Nat.le_trans (W.strip_cap _ _) (of_decide_eq_true (List.mem_filter.mp em).2).2
  · intro e em
    have := (rate e em).2.2
    omega
  intro e em
  have := (rate e em).2.1
  have total := Z.regular_cover_count.trans host
  have budget := W.seat_budget input _ (of_decide_eq_true (List.mem_filter.mp em).2).1
  omega

include S out input host thin in
theorem paint_seats :
    ∃ W' : V.Progress q E, W'.Awaiting ∧
       ∀ e∈W'.unpaid, ¬ ((copies V.frames).left e).val<V.seats.length := by
  obtain ⟨W₁,eq⟩ := paint_light S out input host thin
  have start := (primary_done S).after eq
    (fun _ em => (of_decide_eq_true (List.mem_filter.mp em).2).1)
  let L := W₁.strip (secondary V)
  have seat (e) (em : e∈L) : ((copies V.frames).left e).val<V.seats.length :=
    of_decide_eq_true (List.mem_filter.mp em).2
  have donor (e) (em : e∈L) := start.outlet (List.mem_filter.mp em).1 (seat _ em)
  have fringe (e) (em : e∈L) :=
    (Hall.mem_without.mp (Z.donor_sub_outer (donor _ em).1)).1
  have color : ∃ W' : V.Progress q E,
      W'.rows.map Prod.fst=W₁.rows.map Prod.fst++W₁.strip (secondary V) := by
    apply W₁.paint L (W₁.unpaid_nd.filter _) (fun _ em => (List.mem_filter.mp em).1) fringe n
    · intro e em
      exact Nat.le_trans (W₁.strip_cap _ _) (Nat.le_trans (Nat.le_add_right _ _)
        (W₁.seat_budget input _ (seat _ em)))
    · intro e em
      have := (out _ (donor _ em)).2
      omega
    intro e em
    obtain ⟨no,unchanged⟩ := untouched_load eq (List.mem_filter.mp em).1
    have big : ¬ W₁.loadAt ((copies V.frames).left e)≤9*n/10 := by
      rw [unchanged]
      exact fun h => no (decide_eq_true ⟨seat _ em,h⟩)
    have h := W₁.painted_loss (fringe _ em)
    obtain ⟨clear,cap⟩ := out _ (donor _ em)
    rw [clear,List.length_nil] at h
    have total := Z.regular_cover_count.trans host
    have budget := W₁.seat_budget input _ (seat _ em)
    omega
  obtain ⟨W₂,t⟩ := color
  exact ⟨W₂,start.after t seat,fun _ em h => (untouched_load t em).1 (decide_eq_true h)⟩

end Progress
end Court
end BHPT.SmallCore.Regular.Layout
