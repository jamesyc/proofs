module
public import BHPT.AtomBulkFinishDoorPolicy

@[expose] public section

/-! # One payment, including the reserve, on the real sorted templates

Slot and edge costs of the reserve are not assumed small.  Its
support, separation, degree and co-incidence controls are derived
from the second live window at the very same stock. -/

namespace BHPT.AtomPrep.PinMerge
open Coins Nibble Binary BulkPattern Decomp
variable {v g c K w N : Nat} {F : Family g} {D U : AtomDecomposition F K}
    {R : D.Expansion} {i : Fin g} {limit : Fin g → Nat}

namespace BulkBoard
variable (B : BulkBoard R v c)

open PinColor
variable (M : B.Changes) {C h n d b t : Nat} {u η : Rat}

noncomputable def occupation (i : Fin g) (y : Fin v) :=
  ((List.finRange D.jobs.length).map fun a =>
    ((B.policyAt M false).menu a).atSlot B.status B.tape i y).sum

noncomputable def watchMean (W : BulkWatch B.job) :=
  W.mean ((B.policyAt M false).live B.status B.tape)
    ((B.policyAt M false).normalized B.status B.tape)

structure Built (keep : NativePort v g→Bool) (tests : List (BulkWatch B.job))
    (η : Rat) where
  paid : PaidOrdinaryAtoms B.job
  watch : ∀ W∈tests,Box (W.cost paid.choices-B.watchMean M W) (η*(v:Rat))
  slots : ∀ {i y},(i,y)∈paid.choices.flatMap AtomChoice.slots → keep (guestSlotPort i y)=true
  edges : ∀ {e},e∈paid.choices.flatMap AtomChoice.edges → keep (physicalPort e)=true
  no_terminal_slot : ∀ {i y},(i,y)∈paid.choices.flatMap AtomChoice.slots →
    B.paint.color B.status B.tape (guestSlotPort i y)≠some (B.paint.stock (guestSlotPort i y)).terminal
  no_terminal_edge : ∀ {e},e∈paid.choices.flatMap AtomChoice.edges →
    B.paint.color B.status B.tape (physicalPort e)≠some (B.paint.stock (physicalPort e)).terminal
  purchased : ∀ t∈paid.choices,
    t∈(B.policyAt M false).live B.status B.tape ∨
    t∈(B.policyAt M true).live B.status B.tape

structure Ready (C h n d b t : Nat) (u η : Rat) (tests : List (BulkWatch B.job)) : Prop where
  pos : 0<v
  cutoff : bulkPaidCutoff K c d C h B.amp B.floor B.ε B.μ u η≤v
  sizes : BulkSizes v C h B.degree B.edits B.reach n b
  main : B.Current M
  backup : ∀ a,B.bank.Active B.status B.tape ((B.policyAt M true).menu a)
  cap : t*v.log2^3≤v
  guests : g≤2*v
  ports : BulkBoundaryCap (D.native B.label B.slots B.edges) t
  wide : 1≤u
  small : 0<η
  meter : ∀ W∈tests,BulkMeter B.job u W
  many : tests.length≤v^d
  own : B.paint.PrivateInk B.ink

theorem settle {keep : NativePort v g→Bool}
    (bits : ∀ a,(B.status a).protectedBit= !(keep a))
    (tests : List (BulkWatch B.job)) (ready : B.Ready M C h n d b t u η tests)
    (s : ∀ i y,B.occupation M i y≤1)
    (f : ∀ e,B.wholeAt M e≤1) :
    Nonempty (B.Built M keep tests η) := by
  obtain ⟨state,T,k⟩ := PublicBulk.pay ready.cutoff ready.sizes B.window.sample B.window.loss
    B.window.constant B.window.static B.window.min ready.wide ready.small B.window.slack
    (B.policyAt M false) (B.policyAt M true) (policyPalette B.cell M)
    ready.main ready.backup ready.cap ready.guests (R.attached B.label B.slots B.edges)
    (R.boundary B.label B.slots B.edges ready.ports)
    (fun t x => R.reserve_degree B.label B.slots B.edges t.1 t.2 x) s f tests ready.meter ready.many
  have main := policy_inked B.cell M false
  have aux := policy_inked B.cell M true
  exact ⟨⟨T.paid,k,
    fun m => T.guarded_slot ready.own main aux bits m,
    fun m => T.guarded_edge ready.own main aux bits m,
    fun m => T.no_terminal_slot ready.own main aux m,
    fun m => T.no_terminal_edge ready.own main aux m,
    fun _ m => T.from_either m⟩⟩

namespace Built
variable {B} {M : B.Changes} {keep : NativePort v g→Bool}
    {tests : List (BulkWatch B.job)} {η : Rat} (Q : B.Built M keep tests η)

include Q in
theorem mask {t : AtomChoice B.job} (m : t∈Q.paid.choices) :
    ((B.cell t.1).ground.exclusions (B.job t.1)).pass t.2.tuple=true := by
  have pass (aux : Bool) (h : t∈(B.policyAt M aux).live B.status B.tape) :
      ((B.cell t.1).ground.exclusions (B.job t.1)).pass t.2.tuple=true := by
    have p := (B.policyAt M aux).live_pos B.status B.tape h
    rcases ((B.policyAt M aux).menu t.1).realized_eq B.status B.tape t.2.tuple with e|q
    · exact False.elim (Rat.ne_of_gt p e)
    exact (Bool.and_eq_true _ _ |>.mp q.2.1).2
  exact (Q.purchased _ m).elim (pass false) (pass true)

theorem guest_clear {i y} (m : (i,y)∈Q.paid.choices.flatMap AtomChoice.slots) :
    y∉B.ground.banned (.inr i) := by
  obtain ⟨t,mt,m⟩ := List.mem_flatMap.mp m
  obtain ⟨z,n,eq⟩ := List.mem_map.mp m
  have h := Q.mask mt
  rw [B.space,B.sparse.earlier_split B.bank.roster B.reach _ _ (B.cell t.1).root] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact h.1.1 z ((t.2.mem_tuple_iff z).mpr n)

theorem guest_far {i y} (m : (i,y)∈Q.paid.choices.flatMap AtomChoice.slots)
    {k : Nat} (reach : k≤B.reach) :
    ¬Within (hubIncidence (rosterHome B.bank.roster)) k (.inr i) (.inl y) := by
  rintro ⟨L,t,u⟩
  exact Q.guest_clear m (B.ground.inside _ y ⟨L,t,Nat.le_trans u reach⟩)

theorem original_guest_far {i y} (m : (i,y)∈(R.pay Q.paid).choices.flatMap AtomChoice.slots)
    {k : Nat} (reach : k≤B.reach) :
    ¬Within (hubIncidence (rosterHome B.bank.roster)) k (.inr i) (.inl y) :=
  Q.guest_far ((R.rows_slots Q.paid.choices).mem_iff.mp m) reach

end Built
end BulkBoard
end BHPT.AtomPrep.PinMerge
