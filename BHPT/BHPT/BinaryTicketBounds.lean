module
public import BHPT.BinaryTicketCertificate
public import BHPT.BinaryPairCap

@[expose] public section

namespace BHPT.Binary

open Nibble
variable {v g : Nat}

/-- A binary list with one coordinate fixed has at most as many entries
as the cardinality of its other coordinate. -/
theorem length_fixed_first {u w : Nat} (L : List (Fin u×Fin w))
    (nd : L.Nodup) (x : Fin u) :
    (L.filter fun a => decide (a.1=x)).length≤w := by
  suffices h : (L.filter fun a => decide (a.1=x)).length ≤ (List.finRange w).length by
    simpa only [List.length_finRange] using h
  apply injective_image_le _ (List.finRange w) Prod.snd (nd.filter _)
  · intro a b ha hb h
    have ha' : a.1=x := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' : b.1=x := of_decide_eq_true (List.mem_filter.mp hb).2
    exact Prod.ext (ha'.trans hb'.symm) h
  · intro a _
    exact List.mem_finRange _

theorem length_fixed_second {u w : Nat} (L : List (Fin u×Fin w))
    (nd : L.Nodup) (x : Fin w) :
    (L.filter fun a => decide (a.2=x)).length≤u := by
  suffices h : (L.filter fun a => decide (a.2=x)).length ≤ (List.finRange u).length by
    simpa only [List.length_finRange] using h
  apply injective_image_le _ (List.finRange u) Prod.fst (nd.filter _)
  · intro a b ha hb h
    have ha' : a.2=x := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' : b.2=x := of_decide_eq_true (List.mem_filter.mp hb).2
    exact Prod.ext h (ha'.trans hb'.symm)
  · intro a _
    exact List.mem_finRange _

theorem length_request_budget (Q : List (Request v g)) (qND : Q.Nodup) : Q.length≤v*g := by
  suffices h : Q.length ≤ (List.finRange (v*g)).length by
    simpa only [List.length_finRange] using h
  apply injective_image_le _ (List.finRange (v*g)) (fun q => pairCode q.1 q.2) qND
  · intro x y _ _ h
    exact Prod.ext (pairCode_inj h).1 (pairCode_inj h).2
  · intro q _
    exact List.mem_finRange _

theorem every_label_budget (Q : List (Request v g)) (A : List (Directed v))
    (qND : Q.Nodup) (aND : A.Nodup) :
    (everyLabel Q A).length≤2*v+g+(v*g)*v := by
  have h := flatMap_length_bound Q (fun q => ((A.filter (outgoingMask q.1)).map fun a =>
    TerminalLabel.witness ⟨q.1,q.2,a.2⟩)) v (fun q _ => by
      rw [List.length_map]
      exact length_fixed_first A aND q.1)
  have q := Nat.mul_le_mul_right v (length_request_budget Q qND)
  have H := Nat.le_trans h q
  change (taskLabels Q A).length≤v*g*v at H
  unfold everyLabel
  simp only [List.length_append,List.length_map,List.length_finRange]
  omega

variable (T : List (Ticket v g)) (Q : List (Request v g)) (A : List (Directed v))
variable (allow reserve : Fin g×Fin v→Bool) (a : Fin T.length→Rat)

theorem singletonTest_length (L : List α) (f : α→Factor v g) :
    (testSites (singletonTest L f)).length=(singletonTest L f).length := by
  rw [singletonSites]
  simp [singletonTest]

theorem terminal_test_budget (qND : Q.Nodup) (aND : A.Nodup)
    (balance : ∀ x,load Q Prod.fst x=load A Prod.fst x) (j : TerminalLabel v g) :
    (initializedTicketTest T Q A allow reserve a j).length≤v ∧
    (testSites (initializedTicketTest T Q A allow reserve a j)).length≤v := by
  have size {α : Type} (L : List α) (f : α→Factor (ResourceCount v g) T.length) (h : L.length≤v)
      (eq : ticketTest T Q A allow reserve j=singletonTest L f) :
      (initializedTicketTest T Q A allow reserve a j).length≤v ∧
      (testSites (initializedTicketTest T Q A allow reserve a j)).length≤v := by
    have e : initializedTicketTest T Q A allow reserve a j=
        singletonTest L (fun x => initialiseFactor (ticketHypergraph T) a (f x)) := by
      rw [initializedTicketTest,eq]
      simp only [singletonTest,List.map_map,Function.comp_def,List.map_cons,List.map_nil]
    rw [e,singletonTest_length]
    simpa [singletonTest] using h
  cases j with
  | tail x =>
    have h := length_fixed_first A aND x
    change load A Prod.fst x≤v at h
    rw [←balance x] at h
    exact size _ _ h rfl
  | guest i => exact size _ _ (length_fixed_second Q qND i) rfl
  | tip x => exact size _ _ (length_fixed_second A aND x) rfl
  | witness t => exact size _ _ (length_fixed_first A aND t.tail) rfl

theorem terminal_many_budget (qND : Q.Nodup) (aND : A.Nodup)
    (balance : ∀ x,load Q Prod.fst x=load A Prod.fst x) (gsize : g≤2*v) (v2 : 2≤v)
    (a0 : ∀ e,0≤a e) (cap : ∀ x,rowStock (initial (ticketHypergraph T)) x a≤1) :
    (fractionRows (ticketHypergraph T) a (everyLabel Q A) (initializedTicketTest T Q A allow reserve a)).length
      +2*(everyLabel Q A).length≤v^8 := by
  let L := everyLabel Q A
  let f := initializedTicketTest T Q A allow reserve a
  have aux j : ((f j).flatMap (fun t => t.map (fun p => (p.site,factorWeight a p)))).length≤v := by
    obtain ⟨α,R,k,rfl',_,_,_⟩ := terminal_singleton T Q A allow reserve a qND aND a0 cap j
    have h := (terminal_test_budget T Q A allow reserve a qND aND balance j).1
    change f j=singletonTest R k at rfl'
    change (f j).length≤v at h
    rw [rfl'] at h ⊢
    exact Nat.le_trans (flatMap_length_bound _ _ 1 (fun t ht => by
      rcases List.mem_map.mp ht with ⟨_,_,rfl⟩
      simp)) (by simpa using h)
  have rough := flatMap_length_bound L (fun j => (f j).flatMap (fun t => t.map (fun p =>
    (p.site,factorWeight a p)))) v (fun j _ => aux j)
  have ledger : (fractionRows (ticketHypergraph T) a L f).length+2*L.length
      ≤ResourceCount v g+(v+2)*L.length := by
    simp only [fractionRows,List.length_append,List.length_map,List.length_finRange]
    rw [Nat.add_mul,Nat.mul_comm v L.length]
    omega
  have vSq : 4≤v^2 := by
    have h := Nat.mul_le_mul v2 v2
    simpa [Nat.pow_two] using h
  have vCube : 8≤v^3 := by
    simpa [Nat.pow_succ] using Nat.mul_le_mul vSq v2
  have p (i j : Nat) : v^i*v^j=v^(i+j) := (Nat.pow_add ..).symm
  have one : v≤v^2 := by
    have h := Nat.mul_le_mul_right v (show 1≤v by omega)
    simpa [Nat.pow_two,Nat.mul_comm] using h
  have le24 : 2*v+g≤v^4 := calc
    2*v+g ≤ 4*v := by omega
    _ ≤ v^3 := by
      have h := Nat.mul_le_mul_right v vSq
      simpa [Nat.pow_succ] using h
    _ ≤ v^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have le34 : (v*g)*v≤v^4 := by
    calc
      v*g*v ≤ v*(2*v)*v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ gsize)
      _ = 2*v^3 := by simp [Nat.pow_succ]; ac_rfl
      _ ≤ v^4 := by
        rw [show v^4=v^3*v from Nat.pow_succ ..,Nat.mul_comm 2]
        exact Nat.mul_le_mul_left _ v2
  have label : L.length≤v^5 := calc
    L.length ≤ 2*v+g+v*g*v := every_label_budget Q A qND aND
    _ ≤ 2*v^4 := by omega
    _ ≤ v^5 := by
      rw [show v^5=v^4*v from Nat.pow_succ ..,Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ v2
  have R : ResourceCount v g≤v^5 := by
    have h := Nat.mul_le_mul_left v gsize
    have h' := Nat.mul_le_mul_right v gsize
    calc
      ResourceCount v g ≤ v*(2*v)+v*v+(2*v)*v := Nat.add_le_add (Nat.add_le_add h (Nat.le_refl _)) h'
      _ = 5*v^2 := by rw [Nat.pow_two]; grind
      _ ≤ v^5 := by
        have h := Nat.mul_le_mul_right (v^2) (show 5≤v^3 by omega)
        simpa only [p] using h
  have plus : v+2≤v^2 := by
    have h := Nat.mul_le_mul_right v v2
    have h' : 2*v≤v^2 := by simpa [Nat.pow_two] using h
    omega
  have P : (v+2)*L.length≤v^7 := by
    simpa only [p] using Nat.mul_le_mul plus label
  have small : v^5≤v^7 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ ResourceCount v g+(v+2)*L.length := ledger
    _ ≤ 2*v^7 := by omega
    _ ≤ v^8 := by
      rw [show v^8=v^7*v from Nat.pow_succ ..,Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ v2

end BHPT.Binary
