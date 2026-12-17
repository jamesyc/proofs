module
public import BHPT.SmallCoreCourtSecondary

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {spare : Nat}

namespace Court
variable (V : Z.Court spare) {E : List (Edge (m+1+p))}


/-- All of the terms on this interface are read from the initial
physical stock, not from any subsequent coloring. A side host may also
carry secondary demand exactly when the larger loss allowance is used. -/
structure SideRates (E : List (Edge (m+1+p))) (k : Nat) : Prop where
  small : ∀ b∈V.sides, b.frame.pending.length≤k
  off : ∀ b∈V.sides,b.poses⊆Z.fringeLabels
  degree : ∀ b∈V.sides,∀ y∈b.tails,(pendingAt V.frames [] y).length≤k
  room : ∀ b∈V.sides,∀ y∈b.tails,
    k+(targetsInto E Z.regLabels y).length≤Z.regLabels.length
  shared : ∀ b∈V.sides,∀ y∈b.tails,V.Outlet y →
    k+(targetsInto E Z.regLabels y).length+(pendingAt V.frames [] y).length≤Z.regLabels.length

variable {V} {q : binQuota n F m D}
namespace Progress
variable {W : V.Progress q E} (T : W.Awaiting) {k : Nat} (rates : V.SideRates E k)

include T in
theorem fresh_location {a} (am : a∈W.fresh)
    (off : tailOf V.frames a.1∉primaryLabels F m p D) :
    V.Outlet (tailOf V.frames a.1) := by
  have h := T.seats a.1 (List.mem_map_of_mem (List.mem_append_right _ am))
  have mark := LeafGroup.tail_list V.groups a.1
  rw [seat_image h] at mark
  let c := V.seats[((copies V.frames).left a.1).val]
  refine ⟨?_,c,List.getElem_mem _,mark⟩
  rcases c.tails _ mark with r|d
  · exact False.elim (off (r.symm ▸ c.planted_here))
  exact d

include T rates in
theorem side_loss {i : Fin V.groups.length} (h : ¬i.val<V.seats.length) : W.loss i=0 := by
  have old : headLoss Z.regLabels (placedTargets V.frames i)=0 := by
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    exact fun _ ym yes => Z.reg_off_fringe (of_decide_eq_true yes) (rates.off _ (side_image h) ym)
  have no : rowTargets V.frames W.rows i=[] := by
    rw [rowTargets,List.map_eq_nil_iff]
    apply List.filter_eq_nil_iff.mpr
    intro a am hit
    exact h ((of_decide_eq_true hit) ▸ T.seats _ (List.mem_map_of_mem am))
  rw [loss,old,no];rfl

include T rates in
theorem paint_sides
    (only : ∀ e∈W.unpaid, ¬ ((copies V.frames).left e).val<V.seats.length) :
    ∃ W' : V.Progress q E,∀ e,e∈W'.rows.map Prod.fst := by
  have side (e) (em : e∈W.unpaid) := side_image (only _ em)
  have zone (e) (em : e∈W.unpaid) : tailOf V.frames e∈Z.fringeLabels :=
    rates.off _ (side _ em) ((V.groups.get _).tails_live (LeafGroup.tail_list V.groups e))
  have color : ∃ W' : V.Progress q E,
      W'.rows.map Prod.fst=W.rows.map Prod.fst++W.unpaid := by
    apply W.paint W.unpaid W.unpaid_nd (fun _ h => h) zone k
    · intro e em
      exact Nat.le_trans (LeafGroup.guest_cap V.groups W.unpaid W.unpaid_nd _)
        (rates.small _ (side e em))
    · intro e em
      exact rates.degree _ (side e em) _ (LeafGroup.tail_list V.groups e)
    intro e em
    rw [side_loss T rates (only _ em),Nat.add_zero]
    by_cases y : V.Outlet (tailOf V.frames e)
    · have lim := rates.shared _ (side e em) _ (LeafGroup.tail_list V.groups e) y
      have h := W.painted_loss (zone _ em)
      rw [Nat.add_assoc] at lim
      exact Nat.le_trans (Nat.add_le_add_left h _) lim
    have free (a) (am : a∈W.fresh) (eq : tailOf V.frames a.1=tailOf V.frames e) : False := by
      have off := T.primaries _ em
      exact y (eq ▸ fresh_location T am (eq.symm ▸ off))
    rw [W.target_untouched (zone _ em) free]
    exact rates.room _ (side e em) _ (LeafGroup.tail_list V.groups e)
  obtain ⟨W',eq⟩ := color
  refine ⟨W',fun e => ?_⟩
  rw [eq,List.mem_append,W.due]
  exact Classical.em _

theorem finish_all (V : Z.Court spare) (q : binQuota n F m D)
    (A : V.Opening E) (input : SortedInput F n m) (host : m+1+p=2*n+1)
    (thin : 100*Z.fringeLabels.length≤n) (ss : 10*spare≤n) (rate : 30*β≤1)
    (out : V.OutletRates E) (sides : V.SideRates E k) :
    ∃ W : V.Progress q E,∀ e,e∈W.rows.map Prod.fst := by
  obtain ⟨W,prim⟩ := serve V q A input host thin ss rate (excluded F m D)
    ((List.nodup_finRange _).filter _) (fun _ h => h)
  obtain ⟨W',T,only⟩ := paint_seats prim out input host thin
  exact paint_sides T sides only

end Progress
end Court
end BHPT.SmallCore.Regular.Layout
