module
public import BHPT.BinaryFractionalFrame

@[expose] public section

namespace BHPT.Nibble

open Binary Coins
variable {v m : Nat} {G : Hypergraph v m} {α : Type}

theorem singleton_reference (a : Fin m→Rat) (L : List α) (f : α→Factor v m) :
    referenceTest ((singletonTest L f).map (fun t => t.map (initialiseFactor G a)))=
      (L.map (fun x => originalObservation G a (f x))).sum := by
  simp only [singletonTest,referenceTest,List.map_map,Function.comp_def,referenceProduct,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,Rat.mul_one]
  rfl

theorem vacancy_margin (a : Fin m→Rat) (L : List α) (key : α→Fin v) (δ : Rat) (N : Nat)
    (d0 : 0≤δ) (count : L.length≤N) (coverage : ∀ x∈L,1-δ≤rowStock (initial G) (key x) a) :
    referenceTest ((vacancyTests L key).map (fun t => t.map (initialiseFactor G a)))≤δ*(N:Rat) := by
  change referenceTest ((singletonTest L (fun x => vacancyFactor (key x))).map
    (fun t => t.map (initialiseFactor G a)))≤_
  rw [singleton_reference]
  have h := rat_sum_map_le L (fun x => originalObservation G a (vacancyFactor (key x))) (fun _ => δ)
    (fun x hx => by rw [vacancy_reference]; have b := coverage x hx; grind)
  rw [rat_sum_const] at h
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr count) d0
  exact Rat.le_trans h (by simpa only [Rat.mul_comm δ] using b)

end BHPT.Nibble

namespace BHPT.Binary

open Nibble Coins
variable {v g : Nat}

noncomputable def witnessStock (T : List (Ticket v g)) (A : List (Directed v))
    (allow reserve : Fin g×Fin v→Bool) (a : Fin T.length→Rat) (task : Ticket v g) : Rat :=
  ((A.filter (outgoingMask task.tail)).map (fun u =>
    rowStock (initial (ticketHypergraph T)) (arcCode u g)
      (fun e => a e*indicator (supportedTicket allow reserve task T[e])))).sum

theorem terminal_witness_reference (T : List (Ticket v g)) (Q : List (Request v g))
    (A : List (Directed v)) (allow reserve : Fin g×Fin v→Bool)
    (a : Fin T.length→Rat) (task : Ticket v g) :
    referenceTest (initializedTicketTest T Q A allow reserve a (.witness task))=
      witnessStock T A allow reserve a task := by
  unfold initializedTicketTest witnessStock
  change referenceTest ((singletonTest _ (fun u => witnessFactor (arcCode u g)
    (fun e => supportedTicket allow reserve task T[e]))).map
      (fun t => t.map (initialiseFactor (ticketHypergraph T) a)))=_
  rw [singleton_reference]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  exact witness_reference _ _ _ a

theorem terminal_margins_of_coverage (T : List (Ticket v g)) (Q : List (Request v g))
    (A : List (Directed v)) (allow reserve : Fin g×Fin v→Bool)
    (a : Fin T.length→Rat) (H U : Nat) (δ ε ζ : Rat) (d0 : 0≤δ)
    (qND : Q.Nodup) (aND : A.Nodup) (balance : ∀ x,load Q Prod.fst x=load A Prod.fst x)
    (req : ∀ q∈Q,1-δ≤rowStock (initial (ticketHypergraph T)) (requestCode q) a)
    (arc : ∀ e∈A,1-δ≤rowStock (initial (ticketHypergraph T)) (arcCode e g) a)
    (wit : ∀ t : Ticket v g,t.request∈Q → t.edge∈A → ζ*(v:Rat)≤witnessStock T A allow reserve a t)
    (deficit : δ*(v:Rat)+ε*(v:Rat)≤(H:Rat))
    (plenty : ((3*H+2*U+2*(2*(v*H)/U):Nat):Rat)+ε*(v:Rat)<ζ*(v:Rat)) :
    ∀ j∈everyLabel Q A, marginDirection j (ε*(v:Rat))
      (referenceTest (initializedTicketTest T Q A allow reserve a j))
      (testThreshold v H U j) := by
  intro j hj
  cases j with
  | tail x =>
    have h := length_fixed_first A aND x
    change load A Prod.fst x≤v at h
    rw [←balance x] at h
    have b := vacancy_margin (G := ticketHypergraph T) a
      (Q.filter (fun (r : Request v g) => decide (r.1=x))) requestCode δ v d0 h
      (fun q hq => req q (List.mem_filter.mp hq).1)
    change _+ε*(v:Rat)≤(H:Rat)
    exact Rat.le_trans (Rat.add_le_add_right.mpr b) deficit
  | guest i =>
    have b := vacancy_margin (G := ticketHypergraph T) a
      (Q.filter (fun r => decide (r.2=i))) requestCode δ v d0 (length_fixed_second Q qND i)
      (fun q hq => req q (List.mem_filter.mp hq).1)
    change _+ε*(v:Rat)≤(H:Rat)
    exact Rat.le_trans (Rat.add_le_add_right.mpr b) deficit
  | tip x =>
    have b := vacancy_margin (G := ticketHypergraph T) a
      (A.filter (incomingMask x)) (fun e => arcCode e g) δ v d0 (length_fixed_second A aND x)
      (fun e he => arc e (List.mem_filter.mp he).1)
    change _+ε*(v:Rat)≤(H:Rat)
    exact Rat.le_trans (Rat.add_le_add_right.mpr b) deficit
  | witness t =>
    have H' : TerminalLabel.witness t∈taskLabels Q A := by
      unfold everyLabel at hj
      simpa [List.mem_append,List.mem_map] using hj
    obtain ⟨q,hq,e⟩ := List.mem_flatMap.mp H'
    obtain ⟨u,hu,e'⟩ := List.mem_map.mp e
    have htail : u.1=q.1 := of_decide_eq_true (List.mem_filter.mp hu).2
    have eq : (⟨q.1,q.2,u.2⟩ : Ticket v g)=t := TerminalLabel.witness.inj e'
    subst t
    have a' := (List.mem_filter.mp hu).1
    have req' : (⟨q.1,q.2,u.2⟩ : Ticket v g).request=q := Prod.eta _
    have arc' : (⟨q.1,q.2,u.2⟩ : Ticket v g).edge=u := by
      apply Prod.ext
      · exact htail.symm
      · rfl
    have w := wit (⟨q.1,q.2,u.2⟩ : Ticket v g) (by rwa [req']) (by rwa [arc'])
    change ((3*H+2*U+2*(2*(v*H)/U):Nat):Rat)+ε*(v:Rat)<referenceTest _
    rw [terminal_witness_reference]
    apply Classical.byContradiction
    intro no
    exact Rat.not_lt.mpr (Rat.le_trans w (Rat.not_lt.mp no)) plenty

end BHPT.Binary
