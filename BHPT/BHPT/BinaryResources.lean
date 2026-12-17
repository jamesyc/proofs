module
public import BHPT.BinaryNibble

@[expose] public section

namespace BHPT.Binary

section Codes
variable {v g : Nat}

/-- Injective mixed-radix labeling used only to enumerate typed resources. -/
def pairCode (a : Fin v) (b : Fin g) : Fin (v*g) :=
  ⟨a.val*g+b.val,by
    have up := Nat.mul_le_mul_right g (show a.val+1≤v by omega)
    have st : a.val*g+b.val<(a.val+1)*g := by
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_lt_add_left b.isLt _
    exact Nat.lt_of_lt_of_le st up⟩

theorem pairCode_inj {a c : Fin v} {b d : Fin g} (h : pairCode a b=pairCode c d) :
    a=c ∧ b=d := by
  have val := congrArg Fin.val h
  change a.val*g+b.val=c.val*g+d.val at val
  have step (a : Fin v) (b : Fin g) (c : Fin v) (d : Fin g) (h : a.val<c.val) :
      a.val*g+b.val<c.val*g+d.val := by
    have st : a.val*g+b.val<(a.val+1)*g := by
      rw [Nat.add_mul,Nat.one_mul]
      exact Nat.add_lt_add_left b.isLt _
    exact Nat.lt_of_lt_of_le st (Nat.le_trans (Nat.mul_le_mul_right g (by omega)) (Nat.le_add_right ..))
  have aeq : a.val=c.val := by
    rcases Nat.lt_trichotomy a.val c.val with l|e|r
    · exact False.elim ((Nat.ne_of_lt (step a b c d l)) val)
    · exact e
    · exact False.elim ((Nat.ne_of_lt (step c d a b r)) val.symm)
  rw [aeq] at val
  exact ⟨Fin.ext aeq,Fin.ext (by omega)⟩

abbrev ResourceCount (v g : Nat) := v*g+v*v+g*v

def requestCode (q : Request v g) : Fin (ResourceCount v g) :=
  ((pairCode q.1 q.2).castAdd (v*v)).castAdd (g*v)

def arcCode (a : Directed v) (g : Nat) : Fin (ResourceCount v g) :=
  (Fin.natAdd (v*g) (pairCode a.1 a.2)).castAdd (g*v)

def slotCode (r : Fin g×Fin v) : Fin (ResourceCount v g) :=
  Fin.natAdd (v*g+v*v) (pairCode r.1 r.2)

theorem requestCode_inj {q u : Request v g} (h : requestCode q=requestCode u) : q=u := by
  have eq := congrArg Fin.val h
  have h' : pairCode q.1 q.2=pairCode u.1 u.2 := Fin.ext eq
  exact Prod.ext (pairCode_inj h').1 (pairCode_inj h').2

theorem arcCode_inj {a b : Directed v} (h : arcCode a g=arcCode b g) : a=b := by
  have eq := congrArg Fin.val h
  change v*g+(pairCode a.1 a.2).val=v*g+(pairCode b.1 b.2).val at eq
  have h' : pairCode a.1 a.2=pairCode b.1 b.2 := Fin.ext (by omega)
  exact Prod.ext (pairCode_inj h').1 (pairCode_inj h').2

theorem slotCode_inj {a b : Fin g×Fin v} (h : slotCode a=slotCode b) : a=b := by
  have eq := congrArg Fin.val h
  change v*g+v*v+(pairCode a.1 a.2).val=v*g+v*v+(pairCode b.1 b.2).val at eq
  have h' : pairCode a.1 a.2=pairCode b.1 b.2 := Fin.ext (by omega)
  exact Prod.ext (pairCode_inj h').1 (pairCode_inj h').2

theorem request_arc_ne (q : Request v g) (a : Directed v) : requestCode q≠arcCode a g := by
  intro h
  have val := congrArg Fin.val h
  change (pairCode q.1 q.2).val=v*g+(pairCode a.1 a.2).val at val
  have charged := (pairCode q.1 q.2).isLt
  omega

theorem request_slot_ne (q : Request v g) (r : Fin g×Fin v) : requestCode q≠slotCode r := by
  intro h
  have val := congrArg Fin.val h
  change (pairCode q.1 q.2).val=v*g+v*v+(pairCode r.1 r.2).val at val
  have charged := (pairCode q.1 q.2).isLt
  omega

theorem arc_slot_ne (a : Directed v) (r : Fin g×Fin v) : arcCode a g≠slotCode r := by
  intro h
  have val := congrArg Fin.val h
  change v*g+(pairCode a.1 a.2).val=v*g+v*v+(pairCode r.1 r.2).val at val
  have charged := (pairCode a.1 a.2).isLt
  omega

def Ticket.resources (t : Ticket v g) : List (Fin (ResourceCount v g)) :=
  [requestCode t.request,arcCode t.edge g,slotCode t.slot]

theorem Ticket.resources_nodup (t : Ticket v g) : t.resources.Nodup := by
  simp [Ticket.resources,request_arc_ne,request_slot_ne,arc_slot_ne]

theorem Ticket.exact_request (t : Ticket v g) (q : Request v g) :
    requestCode q∈t.resources ↔ q=t.request := by
  simp only [Ticket.resources,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h)
    · exact requestCode_inj h
    · exact False.elim (request_arc_ne _ _ h)
    · exact False.elim (request_slot_ne _ _ h)
  · intro h
    exact .inl (congrArg requestCode h)

theorem Ticket.exact_arc (t : Ticket v g) (a : Directed v) :
    arcCode a g∈t.resources ↔ a=t.edge := by
  simp only [Ticket.resources,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h)
    · exact False.elim (request_arc_ne _ _ h.symm)
    · exact arcCode_inj h
    · exact False.elim (arc_slot_ne _ _ h)
  · intro h
    exact .inr (.inl (congrArg (fun a => arcCode a g) h))

theorem Ticket.exact_slot (t : Ticket v g) (r : Fin g×Fin v) :
    slotCode r∈t.resources ↔ r=t.slot := by
  simp only [Ticket.resources,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h)
    · exact False.elim (request_slot_ne _ _ h.symm)
    · exact False.elim (arc_slot_ne _ _ h.symm)
    · exact slotCode_inj h
  · intro h
    exact .inr (.inr (congrArg slotCode h))

def ticketHypergraph (T : List (Ticket v g)) : Nibble.Hypergraph (ResourceCount v g) T.length where
  support := fun e => T[e].resources
  vertexNodup := fun e => T[e].resources_nodup
  present := fun _ => by simp [Ticket.resources]

theorem ticketHypergraph_rank (T : List (Ticket v g)) (e : Fin T.length) :
    ((ticketHypergraph T).support e).length=3 := rfl

/-- A data table of actual allowed tickets gives the exact rank-three
nibble instance and its graph-side projection. There are no ghost tokens
or unmatched mathematical objects behind the Fin enumeration. -/
def ticketEncoding (T : List (Ticket v g)) (Q : List (Request v g)) (A : List (Directed v))
    (allow reserve : Fin g×Fin v→Bool)
    (check : ∀ t∈T,t.request∈Q ∧ t.edge∈A ∧ allow t.slot=true ∧ reserve t.slot=false) :
    Encoding (ticketHypergraph T) Q A allow reserve where
  ticket := fun e => T[e]
  requestToken := requestCode
  arcToken := fun a => arcCode a g
  slotToken := slotCode
  reqIn := fun e => (check T[e] (List.getElem_mem _)).1
  arcIn := fun e => (check T[e] (List.getElem_mem _)).2.1
  legal := fun e => (check T[e] (List.getElem_mem _)).2.2.1
  notReserved := fun e => (check T[e] (List.getElem_mem _)).2.2.2
  reqSupport := fun e => (T[e].exact_request _).mpr rfl
  arcSupport := fun e => (T[e].exact_arc _).mpr rfl
  slotSupport := fun e => (T[e].exact_slot _).mpr rfl

end Codes
end BHPT.Binary
