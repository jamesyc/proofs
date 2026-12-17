module
public import BHPT.SmallCoreOrdinaryPhysical
public import BHPT.SmallCoreForestLoad

@[expose] public section

/-! Actual deducted edges determine the ordinary row blacklists and
the trial's two deterministic contact stock bounds. -/
namespace BHPT.SmallCore
open SlotJoin

private theorem edge_adj {G : Graph w} {x y : Fin w} {ne : x≠y}
    (em : Edge.ofDistinct x y ne∈G.edges) : G.Adj x y := by
  refine ⟨_,em,?_⟩
  unfold Edge.ofDistinct
  split <;> simp [Edge.low,Edge.high]

/-- An adjacency present originally is missing after a debit if and
only if its actual endpoint pair was paid. -/
theorem debit_missing_iff (base spent : Graph w) {x y : Fin w} (old : base.Adj x y) :
    (¬(debitForest base spent.edges).Adj x y) ↔ spent.Adj x y := by
  let ne := base.adj_ne old
  have em := base.mem_edge_of_adj ne old
  constructor
  · intro miss
    by_cases h : Edge.ofDistinct x y ne∈spent.edges
    · exact edge_adj h
    · exact False.elim (miss (edge_adj (mem_debitForest.mpr ⟨em,h⟩)))
  · intro h adj
    exact (mem_debitForest.mp ((debitForest base spent.edges).mem_edge_of_adj ne adj)).2
      (spent.mem_edge_of_adj ne h)

/-- Receipt for previously installed ordinary guests. The cycle-side
credit tracks only those guests that can use a nonempty physical row. -/
structure OrdinaryDebit (base : Graph w) (zone : List (Fin w)) (K cycles : Nat) where
  spent : Graph w
  physical : spent.edges⊆base.edges
  charge : ∀ y∈zone,spent.degree y≤K*cycles

namespace OrdinaryDebit
variable {base : Graph w} {zone : List (Fin w)} {K cycles : Nat} (D : OrdinaryDebit base zone K cycles)

def empty (base : Graph w) (zone : List (Fin w)) (K : Nat) : OrdinaryDebit base zone K 0 :=
  ⟨⟨[], by simp⟩,by simp,by simp [Graph.degree]⟩

abbrev live : Graph w := debitForest base D.spent.edges

/-- Provenance of the live graph is preserved under one actual payment.
Increment is zero for extras, one for a genuine nonempty row. -/
def push (E : Graph w) (inc : Nat) (available : E.edges⊆D.live.edges)
    (charge : ∀ y∈zone,E.degree y≤K*inc) :
    OrdinaryDebit base zone K (cycles+inc) where
  spent := ⟨D.spent.edges++E.edges,List.nodup_append.mpr
    ⟨D.spent.nodup,E.nodup,by
      intro a ha b hb eq
      exact (mem_debitForest.mp (available hb)).2 (eq ▸ ha)⟩⟩
  physical := by
    intro e h
    exact (List.mem_append.mp h).elim (fun g => D.physical g)
      (fun g => (mem_debitForest.mp (available g)).1)
  charge := by
    intro y hy
    change ((D.spent.edges++E.edges).filter (Graph.incident y)).length≤K*(cycles+inc)
    rw [List.filter_append,List.length_append, Nat.mul_add]
    exact Nat.add_le_add (D.charge y hy) (charge y hy)

theorem push_live (E : Graph w) (inc : Nat) (available : E.edges⊆D.live.edges)
    (charge : ∀ y∈zone,E.degree y≤K*inc) (e : Edge w) :
    e∈(D.push E inc available charge).live.edges ↔ e∈(debitForest D.live E.edges).edges := by
  change e∈(debitForest base (D.spent.edges++E.edges)).edges↔_
  simp only [mem_debitForest,List.mem_append]
  grind

theorem missing_card (pool : List (Fin w)) (pn : pool.Nodup)
    (y : Fin w) (hy : y∈zone) (cross : ∀ a∈pool,base.Adj y a) :
    (unavailableIn D.live pool y).length≤K*cycles := by
  let bad := unavailableIn D.live pool y
  have nd : bad.Nodup := pn.filter _
  refine Nat.le_trans (adjacent_label_count D.spent y bad nd ?_) (D.charge y hy)
  intro a ha
  obtain ⟨hp,miss⟩ := mem_unavailableIn.mp ha
  exact (debit_missing_iff base D.spent (cross a hp)).mp miss

private theorem lost_double (pool : List (Fin w)) (row : List (Edge w)) :
    mass pool (fun a => (blockedRowAt D.live row a).length) =
      mass (vertices row) (fun y => (unavailableIn D.live pool y).length) := by
  classical
  exact mass_filter_count pool (vertices row) (fun a y => decide (¬D.live.Adj y a))

theorem blocked_mass (pool : List (Fin w)) (pn : pool.Nodup)
    (row : List (Edge w)) (covered : vertices row⊆zone)
    (cross : ∀ y∈zone,∀ a∈pool,base.Adj y a) :
    mass pool (fun a => (blockedRowAt D.live row a).length)≤2*row.length*(K*cycles) := by
  rw [D.lost_double]
  have bill := DegreeLedger.sum_map_le (vertices row) (fun y => (unavailableIn D.live pool y).length)
    (fun _ => K*cycles) (fun y hy => D.missing_card pool pn y (covered hy) (cross y (covered hy)))
  change mass _ _≤mass (vertices row) (fun (_ : Fin w) => K*cycles) at bill
  rw [mass_const,vertices_length,Nat.mul_comm (K*cycles)] at bill
  exact bill

noncomputable def contactBan (pool : List (Fin w)) (row : List (Edge w)) (j : Nat) : List (Fin w) :=
  pool.filter (fun a => decide (j<(blockedRowAt D.live row a).length))

theorem contactBan_count (pool : List (Fin w)) (pn : pool.Nodup)
    (row : List (Edge w)) (covered : vertices row⊆zone)
    (cross : ∀ y∈zone,∀ a∈pool,base.Adj y a) (j : Nat) :
    (j+1)*(D.contactBan pool row j).length≤2*row.length*(K*cycles) := by
  let f (a : Fin w) := (blockedRowAt D.live row a).length
  have cost := DegreeLedger.sum_map_le (D.contactBan pool row j) (fun _ => j+1) f
    (fun a ha => Nat.succ_le_of_lt (of_decide_eq_true (List.mem_filter.mp ha).2))
  change mass _ (fun (_ : Fin w) => j+1)≤mass _ f at cost
  rw [mass_const] at cost
  have total : mass (D.contactBan pool row j) f≤mass pool f := by
    unfold mass contactBan
    rw [DegreeLedger.sum_filter_as_weight]
    exact DegreeLedger.sum_map_le _ _ _ (fun _ _ => by split <;> omega)
  exact Nat.le_trans cost (Nat.le_trans total (D.blocked_mass pool pn row covered cross))

theorem local_room (pool other : List (Fin w)) (row : List (Edge w)) (j : Nat)
    (a : Fin w) (ha : a∈maskForest pool (other++D.contactBan pool row j)) :
    (blockedRowAt D.live row a).length≤j := by
  obtain ⟨inPool,fresh⟩ := mem_maskForest.mp ha
  exact Nat.le_of_not_gt (fun h => fresh (List.mem_append_right _ (List.mem_filter.mpr ⟨inPool,decide_eq_true h⟩)))

theorem fresh_mask (pool other : List (Fin w)) (row : List (Edge w)) (y : Fin w)
    (hy : y∈vertices row) :
    unavailableIn D.live (maskForest pool (other++D.contactBan pool row 0)) y=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨p,miss⟩ := mem_unavailableIn.mp ha
  have q : y∈blockedRowAt D.live row a := by
    classical
    exact List.mem_filter.mpr ⟨hy,decide_eq_true miss⟩
  have pos := List.length_pos_iff.mpr (List.ne_nil_of_mem q)
  have cap := D.local_room pool other row 0 a p
  omega

end OrdinaryDebit
end BHPT.SmallCore
