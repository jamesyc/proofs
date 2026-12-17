module
public import BHPT.BinaryCounts

@[expose] public section

namespace BHPT.Binary

structure Ticket (v g : Nat) where
  tail : Fin v
  guest : Fin g
  tip : Fin v
  deriving DecidableEq

namespace Ticket

def request (t : Ticket v g) := (t.tail,t.guest)
def edge (t : Ticket v g) := (t.tail,t.tip)
def slot (t : Ticket v g) := (t.guest,t.tip)

end Ticket

structure Switch (v g : Nat) where
  task : Ticket v g
  witness : Ticket v g

namespace Switch

def first (s : Switch v g) : Ticket v g :=
  ⟨s.task.tail,s.task.guest,s.witness.tip⟩

def second (s : Switch v g) : Ticket v g :=
  ⟨s.witness.tail,s.witness.guest,s.task.tip⟩

def output (s : Switch v g) : List (Ticket v g) := [s.first,s.second]

def slots (s : Switch v g) : List (Fin g × Fin v) := [s.first.slot,s.second.slot]

end Switch

/-- The two disjoint partial ledgers come from the earlier orientation and
matching. A ticket specifies a request, an oriented physical edge, and
the guest-tip slot. The two slot maps are independent resources. -/
structure Instance (v g : Nat) where
  original : List (Ticket v g)
  tasks : List (Ticket v g)
  allowed : Fin g × Fin v → Bool
  reserved : Fin g × Fin v → Bool
  requests : ((original ++ tasks).map Ticket.request).Nodup
  edges : ((original ++ tasks).map Ticket.edge).Nodup
  originalSlots : (original.map Ticket.slot).Nodup
  originalAllowed : ∀ t∈original, allowed t.slot = true
  originalUnreserved : ∀ t∈original, reserved t.slot = false

def switchSupported (allowed reserved : Fin g × Fin v → Bool) (t w : Ticket v g) : Prop :=
  w.tail = t.tail ∧ w.guest ≠ t.guest ∧ w.tip ≠ t.tip ∧
    allowed (t.guest,w.tip) = true ∧ allowed (w.guest,t.tip) = true ∧
    reserved (t.guest,w.tip) = true ∧ reserved (w.guest,t.tip) = true

noncomputable def switchWitnesses (original : List (Ticket v g))
    (allowed reserved : Fin g × Fin v → Bool) (t : Ticket v g) : List (Ticket v g) := by
  classical
  exact original.filter fun w => decide (switchSupported allowed reserved t w)

namespace Instance

def supported (I : Instance v g) (t w : Ticket v g) : Prop :=
  switchSupported I.allowed I.reserved t w

noncomputable def witnesses (I : Instance v g) (t : Ticket v g) : List (Ticket v g) :=
  switchWitnesses I.original I.allowed I.reserved t

theorem mem_witnesses (I : Instance v g) {t w : Ticket v g} :
    w∈ I.witnesses t ↔ w∈I.original ∧ I.supported t w := by
  simp [witnesses,switchWitnesses,supported]

theorem original_requests (I : Instance v g) : (I.original.map Ticket.request).Nodup := by
  have h := I.requests
  rw [List.map_append,List.nodup_append] at h
  exact h.1

theorem original_edges (I : Instance v g) : (I.original.map Ticket.edge).Nodup := by
  have h := I.edges
  rw [List.map_append,List.nodup_append] at h
  exact h.1

theorem original_nodup (I : Instance v g) : I.original.Nodup :=
  List.Pairwise.of_map Ticket.request (fun _ _ h e => h (congrArg Ticket.request e)) I.original_requests

theorem witnesses_nodup (I : Instance v g) (t : Ticket v g) : (I.witnesses t).Nodup :=
  I.original_nodup.filter _

theorem witness_guest_inj (I : Instance v g) {t a b : Ticket v g}
    (ha : a∈I.witnesses t) (hb : b∈I.witnesses t) (eq : a.guest = b.guest) : a = b := by
  have a' := I.mem_witnesses.mp ha
  have b' := I.mem_witnesses.mp hb
  exact eq_of_nodup_key _ _ I.original_requests a'.1 b'.1 (Prod.ext (a'.2.1.trans b'.2.1.symm) eq)

theorem witness_tip_inj (I : Instance v g) {t a b : Ticket v g}
    (ha : a∈I.witnesses t) (hb : b∈I.witnesses t) (eq : a.tip = b.tip) : a = b := by
  have a' := I.mem_witnesses.mp ha
  have b' := I.mem_witnesses.mp hb
  exact eq_of_nodup_key _ _ I.original_edges a'.1 b'.1 (Prod.ext (a'.2.1.trans b'.2.1.symm) eq)

end Instance

/-- Integer version of the deterministic switch budget. The saturation
cap is an actual cardinal bound, not a new sampling assumption. -/
structure Budget (I : Instance v g) where
  forced : Nat
  flexible : Nat
  saturated : Nat
  tailLoad : ∀ x, load I.tasks Ticket.tail x ≤ forced
  guestLoad : ∀ i, load I.tasks Ticket.guest i ≤ forced
  tipLoad : ∀ x, load I.tasks Ticket.tip x ≤ forced
  saturation : 2*I.tasks.length < flexible*(saturated+1)
  many : ∀ t∈I.tasks, 3*forced+2*flexible+2*saturated < (I.witnesses t).length

def slots (R : List (Switch v g)) : List (Fin g × Fin v) :=
  R.flatMap Switch.slots

theorem slots_length (R : List (Switch v g)) : (slots R).length = 2*R.length := by
  induction R with
  | nil => rfl
  | cons s R ih =>
    change (s.slots++slots R).length = 2*(s::R).length
    simp only [List.length_append, List.length_cons, ih]
    change 2+2*R.length = 2*(R.length+1)
    omega

def paidGuests (R : List (Switch v g)) (i : Fin g) := load (slots R) Prod.fst i
def paidTips (R : List (Switch v g)) (x : Fin v) := load (slots R) Prod.snd x
def forcedGuests (R : List (Switch v g)) (i : Fin g) := load (R.map Switch.task) Ticket.guest i
def forcedTips (R : List (Switch v g)) (x : Fin v) := load (R.map Switch.task) Ticket.tip x

structure Good {I : Instance v g} (B : Budget I) (R : List (Switch v g)) : Prop where
  supported : ∀ s∈R, s.witness∈I.witnesses s.task
  retired : (R.map Switch.witness).Nodup
  distinctSlots : (slots R).Nodup
  guestCap : ∀ i, paidGuests R i ≤ B.flexible + forcedGuests R i
  tipCap : ∀ x, paidTips R x ≤ B.flexible + forcedTips R x

structure Available {I : Instance v g} (B : Budget I) (R : List (Switch v g))
    (t w : Ticket v g) : Prop where
  supported : w ∈ I.witnesses t
  unused : w ∉ R.map Switch.witness
  slot1 : (t.guest,w.tip) ∉ slots R
  slot2 : (w.guest,t.tip) ∉ slots R
  flexGuest : paidGuests R w.guest < B.flexible
  flexTip : paidTips R w.tip < B.flexible

namespace Good

theorem empty {I : Instance v g} (B : Budget I) : Good B [] := by
  refine ⟨by simp,by simp,by simp [slots],?_,?_⟩
  · intro i
    exact Nat.zero_le _
  · intro x
    exact Nat.zero_le _

theorem cons {I : Instance v g} {B : Budget I} {R : List (Switch v g)}
    {t w : Ticket v g} (ok : Good B R) (fresh : Available B R t w) : Good B (⟨t,w⟩::R) := by
  have s := I.mem_witnesses.mp fresh.supported |>.2
  have gNe := s.2.1
  have tNe := s.2.2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact fresh.supported
    · exact ok.supported a ha
  · exact List.nodup_cons.mpr ⟨fresh.unused,ok.retired⟩
  · change ((t.guest,w.tip)::(w.guest,t.tip)::slots R).Nodup
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fresh.slot2,ok.distinctSlots⟩⟩
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact gNe.symm (congrArg Prod.fst h)
    · exact fresh.slot1 h
  · intro i
    have hnew :
        paidGuests (⟨t,w⟩::R) i =
          (if t.guest=i then 1 else 0)+(if w.guest=i then 1 else 0)+paidGuests R i := by
      change load ((t.guest,w.tip)::(w.guest,t.tip)::slots R) Prod.fst i = _
      simp only [load_cons,paidGuests]
      omega
    have hforced :
        forcedGuests (⟨t,w⟩::R) i = (if t.guest=i then 1 else 0)+forcedGuests R i := by
      exact load_cons _ _ _ _
    rw [hnew,hforced]
    by_cases e : w.guest=i
    · subst i
      have h := fresh.flexGuest
      simp [gNe.symm]
      omega
    · have h := ok.guestCap i
      simp [e]
      omega
  · intro x
    have hnew :
        paidTips (⟨t,w⟩::R) x =
          (if t.tip=x then 1 else 0)+(if w.tip=x then 1 else 0)+paidTips R x := by
      change load ((t.guest,w.tip)::(w.guest,t.tip)::slots R) Prod.snd x = _
      simp only [load_cons,paidTips]
      omega
    have hforced :
        forcedTips (⟨t,w⟩::R) x = (if t.tip=x then 1 else 0)+forcedTips R x := by
      exact load_cons _ _ _ _
    rw [hnew,hforced]
    by_cases e : w.tip=x
    · subst x
      have h := fresh.flexTip
      simp [tNe.symm]
      omega
    · have h := ok.tipCap x
      simp [e]
      omega

end Good
end BHPT.Binary
