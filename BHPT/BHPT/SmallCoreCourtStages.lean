module
public import BHPT.SmallCoreCourtPaint

@[expose] public section

namespace BHPT.SmallCore.Regular.Layout
open MultiLeaf Assisted
variable {F : Family g} {D : List (Fin g)} {G : Family (m+1)} {n R p : Nat}
  {δ β : Rat} {qual : Fin (m+1)→Bool} {Z : Layout G F D n R δ β p qual} {spare : Nat}

namespace Court
variable (V : Z.Court spare) {E : List (Edge (m+1+p))}


/-- The only secondary sites of a pivot-bearing guest. -/
def Outlet (y : Fin (m+1+p)) : Prop :=
  y∈Z.donorLabels ∧ ∃ c∈V.seats, y∈c.group.tails

def OutletRates (E : List (Edge (m+1+p))) : Prop :=
  ∀ y,V.Outlet y → targetsInto E Z.regLabels y=[] ∧
    100*(pendingAt V.frames [] y).length≤51*n

variable {V} {q : binQuota n F m D}
namespace Progress
variable (W : V.Progress q E)

structure Awaiting : Prop where
  primaries : ∀ e∈W.unpaid,tailOf V.frames e∉primaryLabels F m p D
  seats : ∀ e∈W.rows.map Prod.fst, ((copies V.frames).left e).val<V.seats.length

variable {W} {W' : V.Progress q E}

theorem primary_done (h : W.Served (excluded F m D)) : W.Awaiting := by
  constructor
  · intro e em y
    obtain ⟨x,xm,z⟩ := List.mem_map.mp y
    exact W.due.mp em (h.total x xm _ z.symm)
  intro e em
  obtain ⟨a,am,rfl⟩ := List.mem_map.mp em
  have t : tailOf V.frames a.1∈primaryLabels F m p D := by
    rcases List.mem_append.mp am with u|u
    · exact (V.fringe_row_inside q u).1
    obtain ⟨x,xm,z⟩ := h.past _ u
    exact List.mem_map.mpr ⟨x,xm,z.symm⟩
  obtain ⟨x,xm,z⟩ := List.mem_map.mp t
  obtain ⟨k,_⟩ := V.find xm _ (V.pivot_entry _ z.symm)
  exact k

theorem Awaiting.after (h : W.Awaiting) {L : List (Fin (tape V.frames).length)}
    (eq : W'.rows.map Prod.fst=W.rows.map Prod.fst++L)
    (isSeat : ∀ e∈L,((copies V.frames).left e).val<V.seats.length) :
    W'.Awaiting := by
  constructor
  · intro e em
    exact h.primaries _ (W.due.mpr (fun he => W'.due.mp em (eq ▸ List.mem_append_left L he)))
  intro e em
  rw [eq,List.mem_append] at em
  exact em.elim (h.seats e) (isSeat e)

theorem Awaiting.outlet (h : W.Awaiting) {e : Fin (tape V.frames).length}
    (em : e∈W.unpaid) (s : ((copies V.frames).left e).val<V.seats.length) :
    V.Outlet (tailOf V.frames e) := by
  have mark := LeafGroup.tail_list V.groups e
  rw [seat_image s] at mark
  refine ⟨?_,_,List.getElem_mem s,mark⟩
  rcases V.seats[((copies V.frames).left e).val].tails _ mark with r|d
  · exact False.elim (h.primaries e em (r.symm ▸ V.seats[((copies V.frames).left e).val].planted_here))
  exact d

abbrev strip (W : V.Progress q E) (test : Fin V.groups.length→Bool) :=
  W.unpaid.filter (fun e => test ((copies V.frames).left e))

theorem strip_cap (W : V.Progress q E) (test : Fin V.groups.length→Bool)
    (i : Fin V.groups.length) :
    (bucket (W.strip test) (copies V.frames).left i).length≤W.loadAt i :=
  (List.Sublist.filter _ List.filter_sublist).length_le

theorem untouched_load {test : Fin V.groups.length→Bool}
    (eq : W'.rows.map Prod.fst=W.rows.map Prod.fst++W.strip test)
    {e : Fin (tape V.frames).length} (em : e∈W'.unpaid) :
    test ((copies V.frames).left e) ≠ true ∧
      W'.loadAt ((copies V.frames).left e)=W.loadAt ((copies V.frames).left e) := by
  have clear := W'.due.mp em
  rw [eq,List.mem_append] at clear
  have t : test ((copies V.frames).left e) ≠ true :=
    fun yes => clear (.inr (List.mem_filter.mpr ⟨W.due.mpr (fun h => clear (.inl h)),yes⟩))
  refine ⟨t,?_⟩
  unfold loadAt bucket unpaid
  rw [List.filter_filter,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro d _
  by_cases s : (copies V.frames).left d=(copies V.frames).left e
  · have no : d∉W.strip test := fun h => t (s ▸ (List.mem_filter.mp h).2)
    have iff : d∈W'.rows.map Prod.fst ↔ d∈W.rows.map Prod.fst := by
      rw [eq,List.mem_append,or_iff_left no]
    simp only [iff]
  simp [s]

theorem painted_loss (W : V.Progress q E) {x : Fin (m+1+p)} (xf : x∈Z.fringeLabels) :
    (targetsInto W.ledger Z.regLabels x).length ≤
      (targetsInto E Z.regLabels x).length+(pendingAt V.frames [] x).length := by
  rw [ledger,target_into_append,target_into_append,V.prepaid_zero,List.append_nil,List.length_append]
  exact Nat.add_le_add_left (W.demand_cap xf) _

end Progress
end Court
end BHPT.SmallCore.Regular.Layout
