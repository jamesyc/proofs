module
public import BHPT.BinaryInput

@[expose] public section

/-! The independent-sampling and nibble theorems need only supply the
literal partial edge and request ledger, loads, and switch witnesses. -/
namespace BHPT.Binary

variable {v g : Nat}

structure PartialPayment
    (Q : List (Request v g)) (A : List (Directed v))
    (allowed reserved : Fin g × Fin v → Bool) where
  paid : List (Ticket v g)
  reqNodup : Q.Nodup
  arcNodup : A.Nodup
  reqUsed : (paid.map Ticket.request).Nodup
  arcUsed : (paid.map Ticket.edge).Nodup
  reqSubset : paid.map Ticket.request ⊆ Q
  arcSubset : paid.map Ticket.edge ⊆ A
  slotUsed : (paid.map Ticket.slot).Nodup
  legal : ∀ p∈paid, allowed p.slot = true
  free : ∀ p∈paid, reserved p.slot = false
  balanced : ∀ x, load Q Prod.fst x = load A Prod.fst x

namespace PartialPayment
variable {Q : List (Request v g)} {A : List (Directed v)}
    {allowed reserved : Fin g × Fin v → Bool}

def requestRest (P : PartialPayment Q A allowed reserved) := complement Q (P.paid.map Ticket.request)
def arcRest (P : PartialPayment Q A allowed reserved) := complement A (P.paid.map Ticket.edge)

theorem request_partition (P : PartialPayment Q A allowed reserved) :
    (P.paid.map Ticket.request++P.requestRest).Perm Q :=
  complement_partition P.reqNodup P.reqUsed P.reqSubset

theorem arc_partition (P : PartialPayment Q A allowed reserved) :
    (P.paid.map Ticket.edge++P.arcRest).Perm A :=
  complement_partition P.arcNodup P.arcUsed P.arcSubset

theorem common_tail (L : List (Ticket v g)) (x : Fin v) :
    load (L.map Ticket.request) Prod.fst x = load (L.map Ticket.edge) Prod.fst x :=
  by
    simp only [load,count,List.filter_map,List.length_map,Ticket.request,Ticket.edge,Function.comp_def]
    apply congrArg List.length
    apply List.filter_congr
    intro t _
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => decide_eq_true (of_decide_eq_true h),fun h => decide_eq_true (of_decide_eq_true h)⟩

def unpaired (P : PartialPayment Q A allowed reserved) : Unpaired v g where
  original := P.paid
  requests := P.requestRest
  edges := P.arcRest
  allowed := allowed
  reserved := reserved
  requestDistinct := P.request_partition.symm.nodup P.reqNodup
  edgeDistinct := P.arc_partition.symm.nodup P.arcNodup
  oldSlots := P.slotUsed
  oldAllowed := P.legal
  oldUnreserved := P.free
  balanced := by
    intro x
    have hq := load_perm P.request_partition Prod.fst x
    have ha := load_perm P.arc_partition Prod.fst x
    rw [load_append] at hq ha
    have hc := common_tail P.paid x
    have hb := P.balanced x
    omega

end PartialPayment

structure CompletePayment
    (Q : List (Request v g)) (A : List (Directed v))
    (allowed : Fin g × Fin v → Bool) where
  tickets : List (Ticket v g)
  requests : (tickets.map Ticket.request).Perm Q
  arcs : (tickets.map Ticket.edge).Perm A
  distinctSlots : (tickets.map Ticket.slot).Nodup
  legal : ∀ t∈tickets, allowed t.slot = true

/-- Finish any literal partially paid ledger when the switch witnesses are
present. No graph edges or guest-tip slots are silently omitted. -/
theorem PartialPayment.complete {Q : List (Request v g)} {A : List (Directed v)}
    {allowed reserved : Fin g × Fin v → Bool}
    (P : PartialPayment Q A allowed reserved) (H F : Nat) (pos : 0<F)
    (ht : ∀ x, load P.requestRest Prod.fst x ≤ H)
    (hg : ∀ i, load P.requestRest Prod.snd i ≤ H)
    (hx : ∀ x, load P.arcRest Prod.snd x ≤ H)
    (many : ∀ t : Ticket v g, t.request∈P.requestRest → t.edge∈P.arcRest →
      3*H+2*F+2*(2*P.requestRest.length/F) <
        (switchWitnesses P.paid allowed reserved t).length) :
    Nonempty (CompletePayment Q A allowed) := by
  obtain ⟨C⟩ := P.unpaired.repair H F pos ht hg hx many
  exact ⟨⟨C.assignments,C.exactRequests.trans P.request_partition,
    C.exactEdges.trans P.arc_partition,C.uniqueSlots,C.legal⟩⟩

end BHPT.Binary
