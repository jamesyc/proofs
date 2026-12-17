module
public import BHPT.SmallCoreOrdinaryStep

@[expose] public section

/-! Sequential ordinary installation. The history keeps the original
guest ID and exact physical debit, and its only construction premise
is the next actual geometric setup, not a completed embedding. -/
namespace BHPT.SmallCore
open SlotJoin

namespace OrdinaryDebit
variable {base : Graph w} {zone : List (Fin w)} {K c : Nat}

def reindex (D : OrdinaryDebit base zone K c) (c' : Nat) (eq : c=c') :
    OrdinaryDebit base zone K c' :=
  ⟨D.spent,D.physical,fun y hy => eq ▸ D.charge y hy⟩
end OrdinaryDebit

namespace PartialEmbedding
variable {G : Graph v} {H J : Graph w} {L : List (Fin v)}

def intoSuper (f : PartialEmbedding G H L) (le : H.edges⊆J.edges) : PartialEmbedding G J L where
  image := f.image
  injectiveOn := f.injectiveOn
  adjacent := by
    intro x y hx hy xy
    obtain ⟨e,he,ends⟩ := f.adjacent hx hy xy
    exact ⟨e,le he,ends⟩

theorem intoSuper_payment (f : PartialEmbedding G H L) (le : H.edges⊆J.edges)
    (own : Edge v→Bool) : (f.intoSuper le).payment own=f.payment own := rfl

end PartialEmbedding

namespace OrdinaryReplay

variable {F : Family g} {K p : Nat}
variable (base : Graph w) (zone : List (Fin w))
variable (row : Fin g → List (Edge w))
variable (slots : ∀ i,OrdinarySlots (F i) K (row i).length)
variable (own : (i : Fin g) → Edge (F i).order → Bool)

structure PaidGuest where
  i : Fin g
  embed : PartialEmbedding (F i).graph base ((slots i).outside++vertices (slots i).slots)

def PaidGuest.edges (A : PaidGuest base row slots) : List (Edge w) :=
  A.embed.payment (own A.i)

structure State (s : Nat) where
  debit : OrdinaryDebit base zone K (min s p)
  history : List (PaidGuest base row slots)
  originalOrder : history.map PaidGuest.i=(List.finRange g).take s
  bill : history.flatMap (PaidGuest.edges base row slots own)=debit.spent.edges
  future : ∀ i : Fin g,s≤i.val → row i⊆debit.live.edges

variable {base zone row slots own}

def start (initial : ∀ i,row i⊆base.edges) : State (p:=p) base zone row slots own 0 where
  debit := OrdinaryDebit.empty base zone K
  history := []
  originalOrder := by simp
  bill := rfl
  future := by
    intro i _ e he
    exact mem_debitForest.mpr ⟨initial i he,by simp [OrdinaryDebit.empty]⟩

private theorem take_index {s : Nat} (gi : s<g) :
    (List.finRange g).take (s+1)=(List.finRange g).take s++[(⟨s,gi⟩ : Fin g)] := by
  have h : s<(List.finRange g).length := by simpa using gi
  rw [List.take_succ_eq_append_getElem h]
  congr 2
  apply Fin.ext
  simp [List.finRange]

private theorem next_cycle (s p : Nat) : min s p+(if s<p then 1 else 0)=min (s+1) p := by
  by_cases h : s<p
  · rw [ite_eq_left h,Nat.min_eq_left (Nat.le_of_lt h),Nat.min_eq_left (by omega)]
  · rw [ite_eq_right h,Nat.add_zero,Nat.min_eq_right (by omega),Nat.min_eq_right (by omega)]

/-- Transition by the actual selected installed receipt. Future rows
stay available because every paid edge inside the row zone lies in the
current row and the balanced rows are physically disjoint. -/
noncomputable def advance {s : Nat} (T : State (p:=p) base zone row slots own s)
    (gi : s<g) (extra : p≤s → (row ⟨s,gi⟩).length=0)
    (support : ∀ i,vertices (row i)⊆zone)
    (disjointRows : ∀ i j : Fin g,i≠j → ∀ e∈row i,e∉row j)
    {A : (slots ⟨s,gi⟩).StepSetup T.debit (row ⟨s,gi⟩) p}
    (Z : (slots ⟨s,gi⟩).StepResult T.debit (row ⟨s,gi⟩) A) :
    State (p:=p) base zone row slots own (s+1) := by
  classical
  let i : Fin g := ⟨s,gi⟩
  let B := Z.install.full
  let E := B.paymentGraph (own i)
  let inc : Nat := if s<p then 1 else 0
  have paid : E.edges⊆T.debit.live.edges := B.payment_available (own i)
  have credit : ∀ y∈zone,E.degree y≤K*inc := by
    intro y hy
    have h := Z.install.zone_charge (slots i) Z.outsideOff (own i) y hy
    by_cases q : s<p
    · by_cases empty : (row i).length=0
      · rw [ite_eq_left empty,Nat.mul_zero] at h
        exact Nat.le_trans h (Nat.zero_le _)
      · simpa only [inc,ite_eq_left q,ite_eq_right empty] using h
    · have e : (row i).length=0 := extra (Nat.le_of_not_gt q)
      simpa only [inc,ite_eq_right q,ite_eq_left e] using h
  let debit := (T.debit.push E inc paid credit).reindex _ (next_cycle s p)
  let oldToBase : T.debit.live.edges⊆base.edges := fun _ m => (mem_debitForest.mp m).1
  let guest : PaidGuest base row slots := ⟨i,B.intoSuper oldToBase⟩
  refine ⟨debit,T.history++[guest],?_,?_,?_⟩
  · rw [List.map_append,T.originalOrder,List.map_cons,List.map_nil]
    exact (take_index gi).symm
  · rw [List.flatMap_append,T.bill]
    change T.debit.spent.edges++(guest.edges base row slots own++[]) =
      T.debit.spent.edges++E.edges
    rw [List.append_nil]
    rfl
  · intro j hj e he
    have ne : i≠j := fun eq => by have h := congrArg Fin.val eq; change s=j.val at h; omega
    have live : e∈T.debit.live.edges := T.future j (by omega) he
    have out : e∉E.edges := by
      intro charged
      have elo : e.low∈zone := support j (mem_vertices.mpr ⟨e,he,.inl rfl⟩)
      have ehi : e.high∈zone := support j (mem_vertices.mpr ⟨e,he,.inr rfl⟩)
      exact disjointRows i j ne e (Z.install.internal_zone (slots i) Z.outsideOff (own i)
        charged elo ehi) he
    exact (T.debit.push_live E inc paid credit e).mpr (mem_debitForest.mpr ⟨live,out⟩)

/-- Iterate the physical stage, retaining caller-proved geometric
invariants (e.g. private seed locks and low-vertex degree charge).
Only one-step setups are premises; they contain no successful
forest, slot matching, or row embedding. -/
theorem build (initial : ∀ i,row i⊆base.edges) (K0 : 0<K)
    (rowFit : ∀ i,(row i).length≤p)
    (rowLarge : ∀ i,10^16≤p → (row i).length=0 ∨ p/3<(row i).length)
    (extras : ∀ i : Fin g,p≤i.val → (row i).length=0)
    (distinct : ∀ i,(row i).Nodup) (matched : ∀ i,physicalMatching (row i))
    (support : ∀ i,vertices (row i)⊆zone)
    (apart : ∀ i j : Fin g,i≠j → ∀ e∈row i,e∉row j)
    (I : ∀ s,State (p:=p) base zone row slots own s → Prop)
    (inv0 : I 0 (start initial))
    (prepare : ∀ s (T : State (p:=p) base zone row slots own s), I s T → ∀ gi : s<g,
      ∃ A : (slots ⟨s,gi⟩).StepSetup T.debit (row ⟨s,gi⟩) p,
        ∀ Z : (slots ⟨s,gi⟩).StepResult T.debit (row ⟨s,gi⟩) A,
          I (s+1) (advance T gi (extras ⟨s,gi⟩) support apart Z)) :
    ∃ T : State (p:=p) base zone row slots own g, I g T := by
  have loop (s : Nat) (bound : s≤g) : ∃ T : State (p:=p) base zone row slots own s,I s T := by
    induction s with
    | zero => exact ⟨start initial,inv0⟩
    | succ s ih =>
      have gi : s<g := by omega
      obtain ⟨T,h⟩ := ih (Nat.le_of_lt gi)
      obtain ⟨A,ready⟩ := prepare s T h gi
      let i : Fin g := ⟨s,gi⟩
      obtain ⟨Z⟩ := OrdinarySlots.StepSetup.install (slots i) T.debit (row i) p A K0 (Nat.min_le_right ..)
        (rowFit i) (rowLarge i) rfl (distinct i) (matched i) (T.future i (Nat.le_refl _))
      exact ⟨advance T gi (extras i) support apart Z,ready Z⟩
  exact loop g (Nat.le_refl _)

end OrdinaryReplay
end BHPT.SmallCore
