module
public import BHPT.BinaryVacancies

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m} {α : Type}

def witnessTests (L : List α) (key : α→Fin v) (good : Fin m→Bool) : ProductTest v m :=
  L.map fun a => [witnessFactor (key a) good]

theorem witness_test_sum (S : State G) (L : List α) (key : α→Fin v) (good : Fin m→Bool) :
    actualTest S (witnessTests L key good)=
      (L.map fun a => S.valueAt (witnessFactor (key a) good)).sum := by
  unfold witnessTests actualTest actualProduct
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  change S.valueAt (witnessFactor (key a) good)*1 = _
  rw [Rat.mul_one]

theorem sum_indicators (L : List α) (p : α→Bool) :
    (L.map fun a => indicator (p a)).sum=(count L p:Rat) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons,List.sum_cons,cons_count,Rat.natCast_add,ih]
    cases p a <;> rfl

theorem find_resource [DecidableEq α] (S : State G) (key : α→Fin v) (tag : Fin m→α)
    (exactResource : ∀ a e,key a∈G.support e ↔ a=tag e)
    {e : Fin m} (he : e∈S.matching) :
    (S.matching.find? fun f => decide (key (tag e)∈G.support f))=some e := by
  have nd : (S.matching.map tag).Nodup := Binary.resource_nodup S tag key (fun f => (exactResource (tag f) f).mpr rfl)
  cases h : S.matching.find? (fun f => decide (key (tag e)∈G.support f)) with
  | none =>
    have n := (List.find?_eq_none.mp h) e he
    exact False.elim (n (decide_eq_true ((exactResource (tag e) e).mpr rfl)))
  | some f =>
    have matchf := List.mem_of_find?_eq_some h
    have q : decide (key (tag e)∈G.support f)=true := List.find?_some (p := fun f : Fin m => decide (key (tag e)∈G.support f)) (a := f) h
    have eq := eq_of_nodup_key S.matching tag nd he matchf ((exactResource (tag e) f).mp (of_decide_eq_true q))
    rw [eq]

/-- A supported witness is counted once, on its physical edge token,
after filtering to the wanted tail. Competing tickets on that edge
cannot make duplicate contributions. -/
theorem witness_mask_actual [DecidableEq α] (S : State G) (L : List α) (key : α→Fin v)
    (tag : Fin m→α) (exactResource : ∀ a e,key a∈G.support e ↔ a=tag e)
    (Lnd : L.Nodup) (inRange : ∀ e,tag e∈L) (C : α→Bool) (good : Fin m→Bool) :
    actualTest S (witnessTests (L.filter C) key good) =
      (count S.matching (fun e => C (tag e) && good e):Rat) := by
  let M := S.matching.filter fun e => C (tag e)
  let U := M.map tag
  let P := L.filter C
  have nd : U.Nodup := by
    have h := resource_nodup S tag key (fun f => (exactResource (tag f) f).mpr rfl)
    exact h.sublist ((List.filter_sublist ..).map tag)
  have subset : U⊆P := by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact List.mem_filter.mpr ⟨inRange e,(List.mem_filter.mp he).2⟩
  have pack := complement_partition (Lnd.filter C) nd subset
  let f a := S.valueAt (witnessFactor (key a) good)
  rw [witness_test_sum,←rat_sum_perm pack f,List.map_append,List.sum_append]
  have empty e (he : e∈complement P U) : f e=0 := by
    have h := List.mem_filter.mp he
    have seen : C e=true := (List.mem_filter.mp h.1).2
    have notU : e∉U := by simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using h.2
    have none : (S.matching.find? fun a => decide (key e∈G.support a))=none := by
      apply List.find?_eq_none.mpr
      intro a ha hd
      have yes := (exactResource e a).mp (of_decide_eq_true hd)
      exact notU (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,yes ▸ seen⟩,yes.symm⟩)
    change ((S.matching.find? (fun a => decide (key e∈G.support a))).map
      (fun r => indicator (good r))).getD 0=0
    rw [none]
    rfl
  have emptySum : ((complement P U).map f).sum=0 := by
    rw [List.map_congr_left empty,rat_sum_const,Rat.mul_zero]
  rw [emptySum,Rat.add_zero]
  have rewrite : (U.map f).sum=(M.map fun e => indicator (good e)).sum := by
    unfold U
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    have h := (List.mem_filter.mp he).1
    change ((S.matching.find? (fun a => decide (key (tag e)∈G.support a))).map
      (fun r => indicator (good r))).getD 0=indicator (good e)
    rw [find_resource S key tag exactResource h]
    rfl
  rw [rewrite,sum_indicators]
  unfold count M
  rw [List.filter_filter]
  simp [Bool.and_comm]

end BHPT.Nibble

namespace BHPT.Binary

open Nibble Coins
variable {v g : Nat}
variable {T : List (Ticket v g)} {Q : List (Request v g)} {A : List (Directed v)}
variable {allow reserve : Fin g×Fin v→Bool}

noncomputable def supportedTicket (allow reserve : Fin g×Fin v→Bool) (task w : Ticket v g) : Bool := by
  classical
  exact decide (switchSupported allow reserve task w)

theorem supportedTicket_iff (allow reserve : Fin g×Fin v→Bool) (task w : Ticket v g) :
    supportedTicket allow reserve task w=true ↔ switchSupported allow reserve task w := by
  classical
  simp [supportedTicket]

def incomingMask (x : Fin v) (a : Directed v) : Bool := decide (a.2=x)
def outgoingMask (x : Fin v) (a : Directed v) : Bool := decide (a.1=x)

noncomputable def taskWitnessTest (T : List (Ticket v g)) (A : List (Directed v))
    (allow reserve : Fin g×Fin v→Bool) (task : Ticket v g) :
    ProductTest (ResourceCount v g) T.length :=
  witnessTests (A.filter (outgoingMask task.tail)) (fun a => arcCode a g)
    (fun e => supportedTicket allow reserve task T[e])

/-- The test computed over outgoing physical tokens is exactly the count
of currently paid, legal two-slot switches for the task. -/
theorem task_witness_count (S : Nibble.State (ticketHypergraph T))
    (ok : ∀ t∈T,t.request∈Q ∧ t.edge∈A ∧ allow t.slot=true ∧ reserve t.slot=false)
    (qND : Q.Nodup) (aND : A.Nodup) (out : ∀ y,load Q Prod.fst y=load A Prod.fst y)
    (task : Ticket v g) :
    actualTest S (taskWitnessTest T A allow reserve task)=
      ((switchWitnesses (chosenLedger ok S qND aND out).paid allow reserve task).length:Rat) := by
  classical
  unfold taskWitnessTest
  rw [witness_mask_actual S A (fun a => arcCode a g) (fun e => T[e].edge)
    (fun a e => (T[e]).exact_arc a) aND (fun e => (ok T[e] (List.getElem_mem _)).2.1)]
  unfold switchWitnesses chosenLedger Encoding.payment
  simp only [ticketEncoding,count,List.filter_map,List.length_map,Function.comp_def]
  congr 1
  apply congrArg List.length
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,supportedTicket_iff,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨decide_eq_true h.1,h⟩⟩

end BHPT.Binary
