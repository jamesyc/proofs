module
public import BHPT.BinaryResources
public import BHPT.NibbleUniformMatching

@[expose] public section

namespace BHPT.Binary

open Nibble Coins
variable {v g : Nat}

theorem Ticket.eq_of_request_edge {t u : Ticket v g} (hr : t.request=u.request) (ha : t.edge=u.edge) : t=u := by
  cases t
  cases u
  simp [Ticket.request,Ticket.edge] at *
  grind

theorem Ticket.eq_of_request_slot {t u : Ticket v g} (hr : t.request=u.request) (hs : t.slot=u.slot) : t=u := by
  cases t
  cases u
  simp [Ticket.request,Ticket.slot] at *
  grind

theorem Ticket.eq_of_edge_slot {t u : Ticket v g} (ha : t.edge=u.edge) (hs : t.slot=u.slot) : t=u := by
  cases t
  cases u
  simp [Ticket.edge,Ticket.slot] at *
  grind

/-- Any two distinct typed resources determine the assignment. This is
the exact structural reason the S codegree has one term rather than a
sum over the number of guests. -/
theorem Ticket.two_resources_inj {t u : Ticket v g} {x y : Fin (ResourceCount v g)}
    (ne : x≠y) (xt : x∈t.resources) (yt : y∈t.resources) (xu : x∈u.resources) (yu : y∈u.resources) :
    t=u := by
  simp only [Ticket.resources,List.mem_cons,List.not_mem_nil,or_false] at xt yt
  rcases xt with rfl|rfl|rfl <;> rcases yt with rfl|rfl|rfl
  · exact False.elim (ne rfl)
  · exact Ticket.eq_of_request_edge ((u.exact_request _).mp xu) ((u.exact_arc _).mp yu)
  · exact Ticket.eq_of_request_slot ((u.exact_request _).mp xu) ((u.exact_slot _).mp yu)
  · exact Ticket.eq_of_request_edge ((u.exact_request _).mp yu) ((u.exact_arc _).mp xu)
  · exact False.elim (ne rfl)
  · exact Ticket.eq_of_edge_slot ((u.exact_arc _).mp xu) ((u.exact_slot _).mp yu)
  · exact Ticket.eq_of_request_slot ((u.exact_request _).mp yu) ((u.exact_slot _).mp xu)
  · exact Ticket.eq_of_edge_slot ((u.exact_arc _).mp yu) ((u.exact_slot _).mp xu)
  · exact False.elim (ne rfl)

theorem ticket_pair_bound (T : List (Ticket v g)) (nd : T.Nodup) (a : Fin T.length→Rat) (M : Rat)
    (M0 : 0≤M) (W : ∀ e,a e≤M) (x y : Fin (ResourceCount v g)) :
    pairMass (List.finRange T.length) (addressIncidence (initial (ticketHypergraph T))) a x y≤M := by
  let C (e : Fin T.length) :=
    decide (x≠y ∧ addressIncidence (initial (ticketHypergraph T)) x e=true ∧
      addressIncidence (initial (ticketHypergraph T)) y e=true)
  let L := (List.finRange T.length).filter C
  have eq e f (he : e∈L) (hf : f∈L) : e=f := by
    have p : x≠y ∧ addressIncidence (initial (ticketHypergraph T)) x e=true ∧
        addressIncidence (initial (ticketHypergraph T)) y e=true := of_decide_eq_true (List.mem_filter.mp he).2
    have q : x≠y ∧ addressIncidence (initial (ticketHypergraph T)) x f=true ∧
        addressIncidence (initial (ticketHypergraph T)) y f=true := of_decide_eq_true (List.mem_filter.mp hf).2
    have support (h : addressIncidence (initial (ticketHypergraph T)) x e=true) :
        x∈T[e].resources := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    have support' (z : Fin (ResourceCount v g)) (k : Fin T.length)
        (h : addressIncidence (initial (ticketHypergraph T)) z k=true) :
        z∈T[k].resources := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    have e' := Ticket.two_resources_inj p.1 (support p.2.1) (support' y e p.2.2)
       (support' x f q.2.1) (support' y f q.2.2)
    exact Fin.ext (nd.eq_of_getElem_eq e.isLt f.isLt e')
  have cap : L.length≤1 := by
    cases h : L with
    | nil => simp
    | cons e E =>
      cases E with
      | nil => simp
      | cons f F =>
        have h1 : e∈L := by rw [h]; simp
        have h2 : f∈L := by rw [h]; simp
        have lND : L.Nodup := (List.nodup_finRange _).filter _
        rw [h] at lND
        exact False.elim ((List.nodup_cons.mp lND).1 (eq f e h2 h1 ▸ List.mem_cons_self ..))
  have upper := rat_sum_map_le L a (fun _ => M) (fun e _ => W e)
  rw [rat_sum_const] at upper
  have lim := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cap) M0
  unfold pairMass
  have e := sum_filter_as_ite (List.finRange T.length) C a
  simp only [C,decide_eq_true_eq] at e
  rw [←e]
  exact Rat.le_trans upper (by simpa using lim)

end BHPT.Binary
