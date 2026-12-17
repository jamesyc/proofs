module
public import BHPT.BinaryResources
public import BHPT.NibbleInvariant

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m}

def vacancyFactor (x : Fin v) : Factor v m := ⟨x,1,1,fun _ => 0⟩

theorem empty_resource_value (S : State G) (x : Fin v) :
    S.valueAt (vacancyFactor x) =
      indicator (!(S.matching.any fun e => decide (x∈G.support e))) := by
  unfold State.valueAt vacancyFactor
  rw [←List.isSome_find?]
  cases S.matching.find? (fun e => decide (x∈G.support e)) <;> rfl

def vacancyTests (L : List α) (key : α→Fin v) : ProductTest v m :=
  L.map fun a => [vacancyFactor (key a)]

/-- Each single-factor vacancy statistic is an exact cardinality in the
actual returned matching, not a rescaled probability or a witness count. -/
theorem vacancy_actual [DecidableEq α] (S : State G) (L : List α) (res : α→Fin v) (tag : Fin m→α)
    (exactResource : ∀ a e,res a∈G.support e ↔ a=tag e) :
    actualTest S (vacancyTests L res)=((complement L (S.matching.map tag)).length:Rat) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold complement
    rw [List.filter_cons]
    have eq : (S.matching.any fun e => decide (res a∈G.support e)) =
        decide (a∈S.matching.map tag) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true,List.mem_map,decide_eq_true_eq]
      constructor
      · rintro ⟨e,he,hr⟩
        exact ⟨e,he,((exactResource a e).mp hr).symm⟩
      · rintro ⟨e,he,eq⟩
        exact ⟨e,he,(exactResource a e).mpr eq.symm⟩
    have shape :
        actualTest S (vacancyTests (a::L) res)=S.valueAt (vacancyFactor (res a))+actualTest S (vacancyTests L res) := by
      change S.valueAt (vacancyFactor (res a))*1+_ = _
      rw [Rat.mul_one]
      rfl
    rw [shape,empty_resource_value,eq,ih]
    unfold complement
    by_cases h : a∈S.matching.map tag
    · simp [h,indicator,Rat.zero_add]
    · simp [h,indicator,Rat.natCast_add,Rat.add_comm]

theorem vacancy_reference (G : Hypergraph v m) (x : Fin v) (a : Fin m→Rat) :
    originalObservation G a (vacancyFactor x)=1-rowStock (initial G) x a := by
  unfold originalObservation vacancyFactor rowStock
  have eq : (fun e => a e*(0-1))=(fun e => (-(1:Rat))*a e) := by
    funext e
    grind
  rw [eq,rat_sum_map_scale]
  grind

def witnessFactor (x : Fin v) (good : Fin m→Bool) : Factor v m :=
  ⟨x,0,0,fun e => indicator (good e)⟩

theorem witness_reference (G : Hypergraph v m) (x : Fin v) (good : Fin m→Bool) (a : Fin m→Rat) :
    originalObservation G a (witnessFactor x good) =
      rowStock (initial G) x (fun e => a e*indicator (good e)) := by
  simp only [originalObservation,witnessFactor,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero,Rat.zero_add]

end BHPT.Nibble

namespace BHPT.Binary

open Nibble Coins
variable {v g : Nat}
variable {T : List (Ticket v g)} {Q : List (Request v g)} {A : List (Directed v)}
variable {allow reserve : Fin g×Fin v→Bool}

def chosenLedger
    (ok : ∀ t∈T,t.request∈Q ∧ t.edge∈A ∧ allow t.slot=true ∧ reserve t.slot=false)
    (S : Nibble.State (ticketHypergraph T)) (qND : Q.Nodup) (aND : A.Nodup)
    (out : ∀ y, load Q Prod.fst y=load A Prod.fst y) :
    PartialPayment Q A allow reserve :=
  (ticketEncoding T Q A allow reserve ok).payment S qND aND out

theorem vacancy_filtered_list [DecidableEq α] (L U : List α) (C : α→Bool) :
    complement (L.filter C) U=(complement L U).filter C := by
  unfold complement
  rw [List.filter_filter,List.filter_filter]
  apply List.filter_congr
  intro a _
  exact Bool.and_comm ..

/-- Simultaneous vacancy tests covering all pending requests at a given
tail, all pending requests in a guest, and all unused incoming arcs give
precisely the three counts needed by the exact switch repair. The same
theorem handles any further request mask or any further incoming mask. -/
theorem request_vacancy_count (S : Nibble.State (ticketHypergraph T))
    (ok : ∀ t∈T,t.request∈Q ∧ t.edge∈A ∧ allow t.slot=true ∧ reserve t.slot=false)
    (qND : Q.Nodup) (aND : A.Nodup) (out : ∀ y,load Q Prod.fst y=load A Prod.fst y)
    (C : Request v g→Bool) :
    actualTest S (vacancyTests (Q.filter C) requestCode)=
      (count (chosenLedger ok S qND aND out).requestRest C:Rat) := by
  rw [vacancy_actual S (Q.filter C) requestCode (fun e => (T[e]).request)
    (fun a e => (T[e]).exact_request a)]
  rw [vacancy_filtered_list]
  simp [count,PartialPayment.requestRest,chosenLedger,Encoding.payment,ticketEncoding,Function.comp_def]

theorem arc_vacancy_count (S : Nibble.State (ticketHypergraph T))
    (ok : ∀ t∈T,t.request∈Q ∧ t.edge∈A ∧ allow t.slot=true ∧ reserve t.slot=false)
    (qND : Q.Nodup) (aND : A.Nodup) (out : ∀ y,load Q Prod.fst y=load A Prod.fst y)
    (C : Directed v→Bool) :
    actualTest S (vacancyTests (A.filter C) (fun a => arcCode a g))=
      (count (chosenLedger ok S qND aND out).arcRest C:Rat) := by
  rw [vacancy_actual S (A.filter C) (fun a => arcCode a g) (fun e => (T[e]).edge)
    (fun a e => (T[e]).exact_arc a)]
  rw [vacancy_filtered_list]
  simp [count,PartialPayment.arcRest,chosenLedger,Encoding.payment,ticketEncoding,Function.comp_def]

end BHPT.Binary
