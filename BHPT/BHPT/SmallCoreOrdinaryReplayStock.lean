module
public import BHPT.SmallCoreOrdinaryReplay

@[expose] public section

/-! Derive the global busy-label blacklist cost from the exact original
ordinary edge stock, not a sum of cardinality bounds per guest. -/
namespace BHPT.SmallCore

private theorem nat_sublist_sum {L M : List Nat} (h : L.Sublist M) : L.sum≤M.sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

namespace OrdinaryDebit
variable {base : Graph w} {zone : List (Fin w)} {K cycles : Nat} (D : OrdinaryDebit base zone K cycles)

def busy (threshold : Nat) : List (Fin w) :=
  (List.finRange w).filter fun y => decide (threshold≤D.spent.degree y)

theorem not_busy {threshold : Nat} {y : Fin w} (h : y∉D.busy threshold) : D.spent.degree y<threshold :=
  Nat.lt_of_not_ge (fun q => h (List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true q⟩))

theorem busy_count (threshold : Nat) : threshold*(D.busy threshold).length≤2*D.spent.edges.length := by
  have cnt := DegreeLedger.sum_map_le (D.busy threshold) (fun _ => threshold) D.spent.degree
    (fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2)
  rw [DegreeLedger.sum_map_const] at cnt
  have spent := Graph.degree_sum D.spent (List.finRange w) (List.nodup_finRange w)
    (fun edge _ => ⟨List.mem_finRange edge.low,List.mem_finRange edge.high⟩)
  have bound := nat_sublist_sum (List.Sublist.map D.spent.degree
    (show (D.busy threshold).Sublist (List.finRange w) from List.filter_sublist))
  rw [spent] at bound
  exact Nat.le_trans cnt bound

theorem push_degree (E : Graph w) (inc : Nat) (available : E.edges⊆D.live.edges)
    (charge : ∀ y∈zone,E.degree y≤K*inc) (y : Fin w) :
    (D.push E inc available charge).spent.degree y=D.spent.degree y+E.degree y := by
  change ((D.spent.edges++E.edges).filter (Graph.incident y)).length=_
  rw [List.filter_append,List.length_append]
  rfl

end OrdinaryDebit

namespace OrdinaryReplay
variable {F : Family g} {w K p : Nat} {base : Graph w} {zone : List (Fin w)}
    {row : Fin g→List (Edge w)} {slots : ∀ i,OrdinarySlots (F i) K (row i).length}
    {own : (i : Fin g) → Edge (F i).order→Bool}
    {s : Nat} (T : State (p:=p) base zone row slots own s)

theorem State.spent_stock : T.debit.spent.edges.length≤totalEdges F := by
  have cell (A : PaidGuest base row slots) :
      (A.edges base row slots own).length≤(F A.i).size := by
    change (A.embed.payment (own A.i)).length≤_
    rw [PartialEmbedding.payment_length]
    change (((F A.i).graph.induce _).edges.filter _).length≤(F A.i).graph.edges.length
    exact Nat.le_trans List.filter_sublist.length_le List.filter_sublist.length_le
  have check := DegreeLedger.sum_map_le T.history
    (fun a => (a.edges base row slots own).length) (fun a => (F a.i).size) (fun a _ => cell a)
  rw [← T.bill,List.flatMap_def,List.length_flatten,List.map_map]
  change (T.history.map (fun a => (a.edges base row slots own).length)).sum≤_
  refine Nat.le_trans check ?_
  have cells : (T.history.map (fun a => (F a.i).size)) =
      ((List.finRange g).take s).map (fun i => (F i).size) := by
    rw [← T.originalOrder,List.map_map]
    rfl
  rw [cells]
  have bound := nat_sublist_sum (List.Sublist.map (fun i => (F i).size)
    (List.take_sublist s (List.finRange g)))
  simpa only [List.finRange,List.map_ofFn,Function.comp_def,Series,totalEdges] using bound

/-- The actual host busy-label loss is paid from the total ordinary
family stock, even when many original guests share a host label. -/
theorem State.busy_stock (threshold : Nat) :
    threshold*(T.debit.busy threshold).length≤2*totalEdges F :=
  Nat.le_trans (T.debit.busy_count threshold) (Nat.mul_le_mul_left 2 T.spent_stock)

end OrdinaryReplay
end BHPT.SmallCore
