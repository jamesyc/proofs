module
public import BHPT.BinaryWitnessTests
public import BHPT.PreparedLeaves

@[expose] public section

namespace BHPT.Binary

theorem sum_all_load (L : List α) (key : α→Fin v) :
    ((List.finRange v).map (load L key)).sum=L.length := by
  induction L with
  | nil =>
    change ((List.finRange v).map fun _ => 0).sum=0
    simp [DegreeLedger.sum_map_const]
  | cons a L ih =>
    have e : load (a::L) key=fun j => (if key a=j then 1 else 0)+load L key j :=
      funext (fun j => load_cons L key j a)
    rw [e,Graph.sum_map_add,ih,List.length_cons]
    have slot : ((List.finRange v).filter (fun j => decide (key a=j))).Perm [key a] :=
      (List.perm_ext_iff_of_nodup ((List.nodup_finRange v).filter _) (by simp)).mpr
        (fun j => by simp [eq_comm])
    have c := DegreeLedger.count_eq_length_filter (List.finRange v) (fun j => decide (key a=j))
    have sz := slot.length_eq
    simp only [List.length_cons,List.length_nil,Nat.zero_add] at sz
    simp only [DegreeLedger.count,decide_eq_true_eq] at c
    omega

theorem length_from_tail_cap {v g : Nat} (L : List (Request v g)) (H : Nat)
    (cap : ∀ x,load L Prod.fst x≤H) : L.length≤v*H := by
  rw [←sum_all_load L Prod.fst]
  have e := DegreeLedger.sum_map_le (List.finRange v) (load L Prod.fst) (fun _ => H) (fun x _ => cap x)
  rw [DegreeLedger.sum_map_const,List.length_finRange] at e
  simpa [Nat.mul_comm] using e

end BHPT.Binary

namespace BHPT.Leaf

open Binary Nibble
variable {m n : Nat} {F : Family m}

def requestTailMask (x : Fin (hostOrder n)) (r : Request (hostOrder n) m) : Bool := decide (r.1=x)
def requestGuestMask (i : Fin m) (r : Request (hostOrder n) m) : Bool := decide (r.2=i)

/-- If one actual rank-three matching satisfies the relevant finite
test statistics, all remaining real leaves can be attached. All three
deficit tests and the witness test are identified *exactly* with what
the combinatorial switch lemma uses. The fractional concentration
and exposure needed to find that matching remain separate obligations. -/
theorem finish_ticket_matching (P : Frames F (hostOrder n))
    (A : List (Directed (hostOrder n))) (A_nd : A.Nodup)
    (allow reserve : Fin m×Fin (hostOrder n)→Bool)
    (T : List (Ticket (hostOrder n) m))
    (okTickets : ∀ t∈T,t.request∈requests P ∧ t.edge∈A ∧ allow t.slot=true ∧ reserve t.slot=false)
    (balance : ∀ x,load (requests P) Prod.fst x=load A Prod.fst x)
    (compatible : Compatible P allow) (leafEdges : LeafEdges P)
    (oldDistinct : (oldNames P).Nodup) (restDistinct : (A.map Orientation.name).Nodup)
    (disjoint : ∀ e∈oldNames P,e∉A.map Orientation.name)
    (H U : Nat) (U0 : 0<U)
    (S : State (ticketHypergraph T))
    (tail : ∀ x,actualTest S (vacancyTests ((requests P).filter (requestTailMask x)) requestCode)≤(H:Rat))
    (guest : ∀ i,actualTest S (vacancyTests ((requests P).filter (requestGuestMask i)) requestCode)≤(H:Rat))
    (tip : ∀ x,actualTest S (vacancyTests (A.filter (incomingMask x)) (fun a => arcCode a m))≤(H:Rat))
    (witness : ∀ t : Ticket (hostOrder n) m,t.request∈requests P → t.edge∈A →
       ((3*H+2*U+2*(2*(hostOrder n*H)/U):Nat):Rat)<actualTest S (taskWitnessTest T A allow reserve t)) :
    Nonempty (Packing n F) := by
  let C := chosenLedger okTickets S (requests_nodup P) A_nd balance
  have tc x : load C.requestRest Prod.fst x≤H := by
    have q := tail x
    rw [request_vacancy_count S okTickets (requests_nodup P) A_nd balance (requestTailMask x)] at q
    exact Rat.natCast_le_natCast.mp q
  have gc i : load C.requestRest Prod.snd i≤H := by
    have q := guest i
    rw [request_vacancy_count S okTickets (requests_nodup P) A_nd balance (requestGuestMask i)] at q
    exact Rat.natCast_le_natCast.mp q
  have pc x : load C.arcRest Prod.snd x≤H := by
    have q := tip x
    rw [arc_vacancy_count S okTickets (requests_nodup P) A_nd balance (incomingMask x)] at q
    exact Rat.natCast_le_natCast.mp q
  apply finish_partial P C compatible leafEdges oldDistinct restDistinct disjoint H U U0 tc gc pc
  intro t rt at'
  have rw' := witness t (List.mem_filter.mp rt).1 (List.mem_filter.mp at').1
  rw [task_witness_count S okTickets (requests_nodup P) A_nd balance t] at rw'
  have r := Rat.natCast_lt_natCast.mp rw'
  change 3*H+2*U+2*(2*(hostOrder n*H)/U)<(switchWitnesses C.paid allow reserve t).length at r
  have cc := length_from_tail_cap C.requestRest H tc
  have de := Nat.div_le_div_right (Nat.mul_le_mul_left 2 cc) (c := U)
  omega

end BHPT.Leaf
