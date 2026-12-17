module
public import BHPT.NibbleRound
public import BHPT.BinaryAssembly

@[expose] public section

/-! Exact resource projection for the S terminal hypergraph. A selected
assignment occupies one request, one directional physical edge and one
guest-tip slot. The matching theorem, not an average, enforces each ledger. -/
namespace BHPT.Binary

variable {v g w m : Nat}

structure Encoding (G : Nibble.Hypergraph w m) (Q : List (Request v g))
    (A : List (Directed v)) (allow reserve : Fin g×Fin v→Bool) where
  ticket : Fin m→Ticket v g
  requestToken : Request v g→Fin w
  arcToken : Directed v→Fin w
  slotToken : (Fin g×Fin v)→Fin w
  reqIn : ∀ e, (ticket e).request∈Q
  arcIn : ∀ e, (ticket e).edge∈A
  legal : ∀ e, allow (ticket e).slot=true
  notReserved : ∀ e, reserve (ticket e).slot=false
  reqSupport : ∀ e, requestToken (ticket e).request∈G.support e
  arcSupport : ∀ e, arcToken (ticket e).edge∈G.support e
  slotSupport : ∀ e, slotToken (ticket e).slot∈G.support e

/-- If one resource label agrees, the exact matching forces the two
assignment edges to be the same. This requires no independence assertion
about cells or about the observable tests which selected the matching. -/
theorem resource_nodup {G : Nibble.Hypergraph w m}
    (S : Nibble.State G) (key : Fin m→α) (address : α→Fin w)
    (in_support : ∀ e, address (key e)∈G.support e) :
    (S.matching.map key).Nodup := by
  apply List.pairwise_map.mpr
  apply S.disjoint.imp
  intro a b apart eq
  have ha : address (key a)∈G.support a := in_support a
  have hb : address (key a)∈G.support b := (congrArg address eq).symm ▸ in_support b
  exact apart _ ha hb

def Encoding.payment {G : Nibble.Hypergraph w m} {Q : List (Request v g)}
    {A : List (Directed v)} {allow reserve : (Fin g×Fin v)→Bool}
    (E : Encoding G Q A allow reserve) (S : Nibble.State G)
    (qND : Q.Nodup) (aND : A.Nodup) (out : ∀ y, load Q Prod.fst y=load A Prod.fst y) :
    PartialPayment Q A allow reserve where
  paid := S.matching.map E.ticket
  reqNodup := qND
  arcNodup := aND
  reqUsed := by
    rw [List.map_map]
    change (S.matching.map (fun a => (E.ticket a).request)).Nodup
    exact resource_nodup S _ E.requestToken E.reqSupport
  arcUsed := by
    rw [List.map_map]
    change (S.matching.map (fun a => (E.ticket a).edge)).Nodup
    exact resource_nodup S _ E.arcToken E.arcSupport
  slotUsed := by
    rw [List.map_map]
    change (S.matching.map (fun a => (E.ticket a).slot)).Nodup
    exact resource_nodup S _ E.slotToken E.slotSupport
  reqSubset := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact E.reqIn a
  arcSubset := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact E.arcIn a
  legal := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact E.legal a
  free := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact E.notReserved a
  balanced := out

end BHPT.Binary
