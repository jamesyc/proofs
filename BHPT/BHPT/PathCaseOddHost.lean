module
public import BHPT.PathCaseHallMoments
public import BHPT.PathCaseTestTransfer

@[expose] public section

/-! Real Stage-C demand at the distinguished odd host. The selected
objects are physical edges incident with that host. Thus "each
neighbor covered" implies "each incident edge paid" exactly. -/

namespace BHPT.PathCase
open BHPT.SmallCore

variable {v g : Nat}

structure OddRow (g : Nat) where
  anchored : List (Fin g)
  passing : List (Fin g)
  anchorDistinct : anchored.Nodup
  passDistinct : passing.Nodup
  separate : ∀ i∈anchored, i∉passing

namespace OddRow

variable (J : OddRow g)

inductive Role (J : OddRow g)
  | anchored : Fin J.anchored.length → Role J
  | passing : Fin J.passing.length × Bool → Role J
  deriving DecidableEq

def roleGuest : J.Role → Fin g
  | .anchored i => J.anchored.get i
  | .passing i => J.passing.get i.1

def roles : List J.Role :=
  (List.finRange J.anchored.length).map Role.anchored ++
    (List.finRange J.passing.length).flatMap fun i => [.passing (i,false),.passing (i,true)]

theorem roles_nd : J.roles.Nodup := by
  unfold roles
  apply List.nodup_append.mpr
  refine ⟨List.pairwise_map.mpr ((List.nodup_finRange _).imp (fun n e => n (Role.anchored.inj e))),?_,?_⟩
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => by simp,?_⟩
    apply (List.nodup_finRange _).imp
    intro a b ne x hx y hy eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
      exact ne (congrArg Prod.fst (Role.passing.inj eq))
  · intro a ha b hb eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,k⟩ := List.mem_flatMap.mp hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with rfl|rfl <;> cases eq

theorem role_mem (a : J.Role) : a∈J.roles := by
  unfold roles
  cases a with
  | anchored i =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  | passing p =>
    apply List.mem_append_right _
    exact List.mem_flatMap.mpr ⟨p.1,List.mem_finRange p.1,by
      obtain ⟨i,b⟩ := p
      cases b <;> simp⟩

theorem roles_length : J.roles.length = J.anchored.length + 2*J.passing.length := by
  unfold roles
  rw [List.length_append,List.length_map,List.length_finRange,List.length_flatMap]
  have h {α : Type} (W : List α) (f : α → J.Role) (h' : α → J.Role) :
      (W.map fun a => [f a,h' a].length).sum = 2*W.length := by
    induction W with
    | nil => rfl
    | cons a W ih =>
      simp only [List.map_cons,List.length_cons,List.length_nil,List.sum_cons] at ih ⊢
      omega
  rw [h,List.length_finRange]

def oddEdges (H : Graph v) (o : Fin v) : List (Edge v) :=
  H.edges.filter (Graph.incident o)

theorem oddEdges_nd (H : Graph v) (o : Fin v) : (oddEdges H o).Nodup := H.nodup.filter _

def other (o : Fin v) (e : Edge v) : Fin v := if o=e.low then e.high else e.low

theorem other_incidence {H : Graph v} {o : Fin v} {e : Edge v} (h : e∈oddEdges H o) :
    (o=e.low ∧ other o e=e.high) ∨ (o=e.high ∧ other o e=e.low) := by
  have m : o=e.low ∨ o=e.high := of_decide_eq_true (List.mem_filter.mp h).2
  by_cases b : o=e.low
  · exact .inl ⟨b,by simp [other,b]⟩
  · exact .inr ⟨m.resolve_left b,by simp [other,b]⟩

theorem odd_edge_for_other {H : Graph v} {o : Fin v} {e : Edge v} (h : e∈oddEdges H o) :
    ∃ e' : Edge v, e'=e ∧ H.Adj o (other o e) :=
  ⟨e,rfl,⟨e,(List.mem_filter.mp h).1,other_incidence h⟩⟩

theorem other_inj {H : Graph v} {o : Fin v} {e f : Edge v}
    (h : e∈oddEdges H o) (k : f∈oddEdges H o) (m : other o e=other o f) : e=f := by
  rcases other_incidence h with a|a <;> rcases other_incidence k with b|b
  · exact Subtype.ext (Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans (m.trans b.2)))
  · have e1 := e.property
    have f1 := f.property
    have y : e.high=f.low := a.2.symm.trans (m.trans b.2)
    have x : e.low=f.high := a.1.symm.trans b.1
    change e.low.val<e.high.val at e1
    change f.low.val<f.high.val at f1
    rw [x,y] at e1
    omega
  · have e1 := e.property
    have f1 := f.property
    have y : e.low=f.high := a.2.symm.trans (m.trans b.2)
    have x : e.high=f.low := a.1.symm.trans b.1
    change e.low.val<e.high.val at e1
    change f.low.val<f.high.val at f1
    rw [x,y] at e1
    omega
  · exact Subtype.ext (Prod.ext (a.2.symm.trans (m.trans b.2)) (a.1.symm.trans b.1))

def legal (o : Fin v) (W : Fin g → Fin v → Bool) (a : J.Role) (e : Edge v) : Prop :=
  W (J.roleGuest a) (other o e)=true

instance (o : Fin v) (W : Fin g → Fin v → Bool) : DecidableRel (J.legal o W) :=
  fun a e => inferInstanceAs (Decidable (W (J.roleGuest a) (other o e)=true))

structure OddReceipt (H : Graph v) (o : Fin v) (W : Fin g → Fin v → Bool) where
  selection : Hall.Selection (J.legal o W) J.roles (oddEdges H o)
  exact : (J.roles.attach.map selection.pick).Perm (oddEdges H o)

theorem oddReceipt (H : Graph v) (o : Fin v) (W : Fin g → Fin v → Bool)
    (exactQuota : J.anchored.length+2*J.passing.length=H.degree o)
    (hall : Hall.CutCondition (J.legal o W) J.roles (oddEdges H o)) :
    Nonempty (J.OddReceipt H o W) := by
  obtain ⟨m⟩ := Hall.solve (J.legal o W) J.roles_nd (oddEdges_nd H o) hall
  let E := J.roles.attach.map m.pick
  have a : J.roles.attach.Nodup := by
    have n : (J.roles.attach.map Subtype.val).Nodup := by rw [List.attach_map_subtype_val]; exact J.roles_nd
    exact (List.pairwise_map.mp n).imp fun ne h => ne (congrArg Subtype.val h)
  have nd : E.Nodup := List.pairwise_map.mpr (a.imp fun ne e => ne (m.injective e))
  have sub : E⊆oddEdges H o := by
    intro e he
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp he
    exact (m.legal r).1
  have e := Hall.perm_without (oddEdges_nd H o) nd sub
  have h := e.length_eq
  have b : E.length = (oddEdges H o).length := by
    unfold E
    rw [List.length_map,List.length_attach,J.roles_length,exactQuota]
    rfl
  rw [List.length_append,b] at h
  have nil : Hall.without (oddEdges H o) E = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨⟨m,by simpa only [nil,List.append_nil] using e⟩⟩

/-- At a distinguished host in the actual B state, only the requests
whose paths already have that host as endpoint require one incident
edge; every selected other row consumes two. -/
theorem oddQuota {H : Graph v} {o : Fin v} {P : List (Fin v × Fin v)}
    (h : LedgerParity H P) (owned : J.anchored.length=endIncidence o P)
    (le : J.anchored.length ≤ H.degree o) :
    J.anchored.length+2*((H.degree o-J.anchored.length)/2)=H.degree o := by
  have e := h o
  change H.degree o % 2 = endIncidence o P % 2 at e
  omega

/-- Paying the literal odd-receipt edge stock leaves no unspent edge
at the omitted site. -/
theorem no_odd_neighbor {H H' : Graph v} {o : Fin v} (R : List (Edge v))
    (paid : H.edges.Perm (H'.edges++R)) (q : oddEdges H o⊆R)
    (edges : (H'.edges++R).Nodup) : ∀ x, ¬H'.Adj o x := by
  intro x h
  obtain ⟨e,he,ep⟩ := h
  have old := paid.symm.subset (List.mem_append_left _ he)
  have f : e∈oddEdges H o := by
    refine List.mem_filter.mpr ⟨old,?_⟩
    exact decide_eq_true (ep.elim (fun h => .inl h.1) (fun h => .inr h.1))
  exact (List.nodup_append.mp edges).2.2 e he e (q f) rfl

end OddRow
end BHPT.PathCase
