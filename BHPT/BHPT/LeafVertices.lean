module
public import BHPT.BinaryAssembly

@[expose] public section

namespace BHPT.Leaf

open Binary
variable {m w : Nat} {F : Family m}

/-- Vertices left out of a partial injection have prescribed, already
placed parents. Distinct pending vertices in a guest use distinct parents. -/
structure Frame (T : Tree) (w : Nat) where
  active : Fin T.order → Bool
  pin : Fin T.order → Fin w
  parent : Fin T.order → Fin T.order
  pinInj : ∀ {x y}, active x=true → active y=true → pin x=pin y → x=y
  parentActive : ∀ x, active x=false → active (parent x)=true
  parentInj : ∀ {x y}, active x=false → active y=false → parent x=parent y → x=y

abbrev Frames (F : Family m) (w : Nat) := (i : Fin m) → Frame (F i) w

def request (P : Frames F w) (i : Fin m) (x : Fin (F i).order) : Request w m :=
  ((P i).pin ((P i).parent x),i)

def requests (P : Frames F w) : List (Request w m) :=
  (List.finRange m).flatMap fun i =>
    ((List.finRange (F i).order).filter (fun x => !(P i).active x)).map (request P i)

theorem pending_request (P : Frames F w) {i : Fin m} {x : Fin (F i).order}
    (pending : (P i).active x=false) : request P i x ∈ requests P := by
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr
    ⟨x,List.mem_filter.mpr ⟨List.mem_finRange _,by simp [pending]⟩,rfl⟩⟩

/-- Any accepted residual tip is still unused in its guest's partial image. -/
def Compatible (P : Frames F w) (allowed : Fin m × Fin w → Bool) : Prop :=
  ∀ i x z, (P i).active x=true → allowed (i,z)=true → z ≠ (P i).pin x

theorem find_ticket (P : Frames F w) {A : List (Directed w)} {allow : Fin m × Fin w → Bool}
    (B : CompletePayment (requests P) A allow) {i : Fin m} {x : Fin (F i).order}
    (pending : (P i).active x=false) :
    ∃ t∈B.tickets, t.request = request P i x :=
  List.mem_map.mp (B.requests.symm.subset (pending_request P pending))

noncomputable def ticket (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    {i : Fin m} {x : Fin (F i).order} (pending : (P i).active x=false) : Ticket w m :=
  Classical.choose (find_ticket P B pending)

theorem ticket_mem (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    {i : Fin m} {x : Fin (F i).order} (pending : (P i).active x=false) :
    ticket P B pending ∈ B.tickets :=
  (Classical.choose_spec (find_ticket P B pending)).1

theorem ticket_request (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    {i : Fin m} {x : Fin (F i).order} (pending : (P i).active x=false) :
    (ticket P B pending).request = request P i x :=
  (Classical.choose_spec (find_ticket P B pending)).2

theorem ticket_guest (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    {i : Fin m} {x : Fin (F i).order} (pending : (P i).active x=false) :
    (ticket P B pending).guest = i :=
  congrArg Prod.snd (ticket_request P B pending)

theorem ticket_tail (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    {i : Fin m} {x : Fin (F i).order} (pending : (P i).active x=false) :
    (ticket P B pending).tail = (P i).pin ((P i).parent x) :=
  congrArg Prod.fst (ticket_request P B pending)

noncomputable def final (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    (i : Fin m) (x : Fin (F i).order) : Fin w :=
  if h : (P i).active x=false then (ticket P B h).tip else (P i).pin x

theorem final_pin (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    {i : Fin m} {x : Fin (F i).order} (h : (P i).active x=true) :
    final P B i x = (P i).pin x := by simp [final,h]

theorem final_tip (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    {i : Fin m} {x : Fin (F i).order} (h : (P i).active x=false) :
    final P B i x = (ticket P B h).tip := by
  unfold final
  rw [dite_eq_left h]

theorem pending_not_pin (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    (ok : Compatible P allow) {i : Fin m} {x y : Fin (F i).order}
    (hx : (P i).active x=false) (hy : (P i).active y=true) :
    final P B i x ≠ final P B i y := by
  have hfree := B.legal (ticket P B hx) (ticket_mem P B hx)
  change allow ((ticket P B hx).guest,(ticket P B hx).tip)=true at hfree
  rw [ticket_guest] at hfree
  rw [final_tip P B hx,final_pin P B hy]
  exact ok i y _ hy hfree

theorem vertex_inj (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    (ok : Compatible P allow) (i : Fin m) {x y : Fin (F i).order}
    (eq : final P B i x=final P B i y) : x=y := by
  cases hx : (P i).active x <;> cases hy : (P i).active y
  · have tips : (ticket P B hx).tip = (ticket P B hy).tip := by
      rwa [final_tip P B hx,final_tip P B hy] at eq
    have slots : (ticket P B hx).slot = (ticket P B hy).slot :=
      Prod.ext ((ticket_guest P B hx).trans (ticket_guest P B hy).symm) tips
    have same := eq_of_nodup_key B.tickets Ticket.slot B.distinctSlots
      (ticket_mem P B hx) (ticket_mem P B hy) slots
    have parents := (ticket_tail P B hx).symm.trans
      ((congrArg Ticket.tail same).trans (ticket_tail P B hy))
    exact (P i).parentInj hx hy ((P i).pinInj
      ((P i).parentActive x hx) ((P i).parentActive y hy) parents)
  · exact False.elim (pending_not_pin P B ok hx hy eq)
  · exact False.elim (pending_not_pin P B ok hy hx eq.symm)
  · rw [final_pin P B hx,final_pin P B hy] at eq
    exact (P i).pinInj hx hy eq

noncomputable def embeddings (P : Frames F w) {A : List (Directed w)}
    {allow : Fin m × Fin w → Bool} (B : CompletePayment (requests P) A allow)
    (ok : Compatible P allow) (i : Fin m) : Edge.Embedding (F i).order w :=
  ⟨final P B i,vertex_inj P B ok i⟩

end BHPT.Leaf
