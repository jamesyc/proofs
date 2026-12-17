module
public import BHPT.TicketLeafCompletion
public import BHPT.NibbleCalibratedRun

@[expose] public section

namespace BHPT.Binary

open Nibble
variable {v g : Nat}

inductive TerminalLabel (v g : Nat) where
  | tail : Fin v→TerminalLabel v g
  | guest : Fin g→TerminalLabel v g
  | tip : Fin v→TerminalLabel v g
  | witness : Ticket v g→TerminalLabel v g

/-- Exactly the switch tasks whose request and physical arc could be
simultaneously pending. No unmatched pairing has been fixed in advance. -/
def taskLabels (Q : List (Request v g)) (A : List (Directed v)) : List (TerminalLabel v g) :=
  Q.flatMap fun q => ((A.filter (outgoingMask q.1)).map fun a =>
    .witness ⟨q.1,q.2,a.2⟩)

def everyLabel (Q : List (Request v g)) (A : List (Directed v)) : List (TerminalLabel v g) :=
  (List.finRange v).map TerminalLabel.tail ++ (List.finRange g).map TerminalLabel.guest ++
     (List.finRange v).map TerminalLabel.tip ++ taskLabels Q A

theorem task_label_mem (Q : List (Request v g)) (A : List (Directed v)) (t : Ticket v g)
    (hq : t.request∈Q) (ha : t.edge∈A) : TerminalLabel.witness t∈everyLabel Q A := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨t.request,hq,List.mem_map.mpr ⟨t.edge,List.mem_filter.mpr ⟨ha,?_⟩,?_⟩⟩
  · exact decide_eq_true rfl
  · cases t
    rfl

noncomputable def ticketTest (T : List (Ticket v g)) (Q : List (Request v g)) (A : List (Directed v))
    (allow reserve : Fin g×Fin v→Bool) :
    TerminalLabel v g→ProductTest (ResourceCount v g) T.length
  | .tail x => vacancyTests (Q.filter fun r => decide (r.1=x)) requestCode
  | .guest i => vacancyTests (Q.filter fun r => decide (r.2=i)) requestCode
  | .tip x => vacancyTests (A.filter (incomingMask x)) (fun a => arcCode a g)
  | .witness t => taskWitnessTest T A allow reserve t

noncomputable def initializedTicketTest (T : List (Ticket v g)) (Q : List (Request v g))
    (A : List (Directed v)) (allow reserve : Fin g×Fin v→Bool) (a : Fin T.length→Rat)
    (k : TerminalLabel v g) : ProductTest (ResourceCount v g) T.length :=
  (ticketTest T Q A allow reserve k).map (fun t => t.map (initialiseFactor (ticketHypergraph T) a))

theorem ticketTests_realized (T : List (Ticket v g)) (Q : List (Request v g))
    (A : List (Directed v)) (allow reserve : Fin g×Fin v→Bool) (a : Fin T.length→Rat)
    (k : TerminalLabel v g) (S : State (ticketHypergraph T)) :
    actualTest S (initializedTicketTest T Q A allow reserve a k) =
      actualTest S (ticketTest T Q A allow reserve k) :=
  initialise_actual_test S a (ticketTest T Q A allow reserve k)

def testThreshold (v H U : Nat) (k : TerminalLabel v g) : Rat :=
  match k with
  | .witness _ => ((3*H+2*U+2*(2*(v*H)/U):Nat):Rat)
  | _ => (H:Rat)

def marginDirection (k : TerminalLabel v g) (eps value threshold : Rat) : Prop :=
  match k with
  | .witness _ => threshold+eps<value
  | _ => value+eps≤threshold

end BHPT.Binary

namespace BHPT.Leaf

open Binary Nibble
variable {m n : Nat} {F : Family m}

/-- Upstream work must provide initial weighted expectations with room
for the verified rounding error. Once the same matching preserves these
scores for all terminal labels, the original guests pack. This lemma is
not an existence claim for that upstream fractional frame or matching. -/
theorem finish_rounded_ticket_tests (P : Frames F (hostOrder n))
    (A : List (Directed (hostOrder n))) (A_nd : A.Nodup)
    (allow reserve : Fin m×Fin (hostOrder n)→Bool)
    (T : List (Ticket (hostOrder n) m))
    (okTickets : ∀ t∈T,t.request∈requests P ∧ t.edge∈A ∧ allow t.slot=true ∧ reserve t.slot=false)
    (balance : ∀ x,load (requests P) Prod.fst x=load A Prod.fst x)
    (compatible : Compatible P allow) (leafEdges : LeafEdges P)
    (oldDistinct : (oldNames P).Nodup) (restDistinct : (A.map Orientation.name).Nodup)
    (disjoint : ∀ e∈oldNames P,e∉A.map Orientation.name)
    (H U : Nat) (U0 : 0<U) (a : Fin T.length→Rat) (err : Rat)
    (S : State (ticketHypergraph T))
    (margin : ∀ k∈everyLabel (requests P) A, marginDirection k err
      (referenceTest (initializedTicketTest T (requests P) A allow reserve a k))
      (testThreshold (hostOrder n) H U k))
    (rounded : ∀ k∈everyLabel (requests P) A, Box
      (actualTest S (initializedTicketTest T (requests P) A allow reserve a k)-
        referenceTest (initializedTicketTest T (requests P) A allow reserve a k)) err) :
    Nonempty (Packing n F) := by
  have tail x : TerminalLabel.tail x∈everyLabel (requests P) A :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩)))
  have guest i : TerminalLabel.guest i∈everyLabel (requests P) A :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)))
  have tip x : TerminalLabel.tip x∈everyLabel (requests P) A :=
    List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))
  apply finish_ticket_matching P A A_nd allow reserve T okTickets balance compatible leafEdges oldDistinct
    restDistinct disjoint H U U0 S
  · intro x
    have q := margin _ (tail x)
    have r := (rounded _ (tail x)).2
    rw [ticketTests_realized] at r
    change referenceTest _+err≤(H:Rat) at q
    change (actualTest S (vacancyTests ((requests P).filter (requestTailMask x)) requestCode))-
      referenceTest _≤err at r
    grind
  · intro i
    have q := margin _ (guest i)
    have r := (rounded _ (guest i)).2
    rw [ticketTests_realized] at r
    change referenceTest _+err≤(H:Rat) at q
    change (actualTest S (vacancyTests ((requests P).filter (requestGuestMask i)) requestCode))-
      referenceTest _≤err at r
    grind
  · intro x
    have q := margin _ (tip x)
    have r := (rounded _ (tip x)).2
    rw [ticketTests_realized] at r
    change referenceTest _+err≤(H:Rat) at q
    change actualTest S (vacancyTests (A.filter (incomingMask x)) (fun a => arcCode a m))-referenceTest _≤err at r
    grind
  · intro t hq ha
    have k := task_label_mem (requests P) A t hq ha
    have q := margin _ k
    have r := (rounded _ k).1
    rw [ticketTests_realized] at r
    change ((3*H+2*U+2*(2*(hostOrder n*H)/U):Nat):Rat)+err<referenceTest _ at q
    change -err≤actualTest S (taskWitnessTest T A allow reserve t)-referenceTest _ at r
    grind

end BHPT.Leaf
