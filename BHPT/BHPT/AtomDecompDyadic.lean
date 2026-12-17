module
public import BHPT.GraphPruneLeaves

@[expose] public section

namespace BHPT.AtomPrep.Decomp

def aboveDegree (T : Tree) (L : Nat) : List (Fin T.order) :=
  (List.finRange _).filter fun x => decide (L < T.graph.degree x)

@[simp] theorem mem_aboveDegree {T : Tree} {L : Nat} {x : Fin T.order} :
    x ∈ aboveDegree T L ↔ L < T.graph.degree x := by simp [aboveDegree]

theorem aboveDegree_nodup (T : Tree) (L : Nat) : (aboveDegree T L).Nodup :=
  (List.nodup_finRange _).filter _

private def tax (b d i : Nat) : Nat := if b*2^i < d then b*2^i else 0

private theorem tax_total (d b J : Nat) :
    ((List.range J).map (tax b d)).sum ≤ 2*d ∧
    ((List.range J).map (tax b d)).sum ≤ b*2^J := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      Nat.pow_succ,← Nat.mul_assoc]
    unfold tax at *
    split <;> constructor <;> omega

private theorem degree_tax_total {α : Type} (L : List α) (d : α→Nat) (b J : Nat) :
    ((List.range J).map (fun i => (b*2^i)*(L.filter (fun x => decide (b*2^i < d x))).length)).sum
      ≤ 2*(L.map d).sum := by
  induction L with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons x L ih =>
    let g := fun i => (b*2^i)*(L.filter (fun x => decide (b*2^i < d x))).length
    have eq : (fun i => b*2^i*((x::L).filter (fun a => decide (b*2^i < d a))).length)
        = (fun i => tax b (d x) i + g i) := by
      funext i
      by_cases h : b*2^i < d x
      · simp [h,g,tax,Nat.mul_add,Nat.add_comm]
      · simp [h,g,tax]
    rw [eq,Graph.sum_map_add,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (tax_total (d x) b J).1 ih

private theorem find_min_charge (L : List Nat) (f : Nat→Nat) (ne : L≠[]) :
    ∃ i∈L,L.length * f i ≤ (L.map f).sum := by
  obtain ⟨i,hi,cmp⟩ := ForestRoutes.max_on_nonempty L
    (fun i => (L.map f).sum - f i) ne
  have elem (j : Nat) (hj : j∈L) : f j ≤ (L.map f).sum := by
    obtain ⟨A,B,eq⟩ := List.append_of_mem hj
    rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  have le (j : Nat) (hj : j∈L) : f i ≤ f j := by
    have lo := cmp j hj
    have x := elem i hi
    have y := elem j hj
    omega
  refine ⟨i,hi,?_⟩
  suffices ∀ W : List Nat, (∀ j∈W,f i≤f j)→W.length * f i ≤ (W.map f).sum from this L le
  intro W
  induction W with
  | nil => simp
  | cons j W ih =>
    intro h
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    have a := h j (List.mem_cons_self ..)
    have b := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    omega

/-- A dyadic degree threshold on the actual original guest. The
integer version works for either the large-hub or ordinary cutoff. -/
theorem dyadic_degree_threshold (T : Tree) (b J : Nat) (pos : 0<J) :
    ∃ i<J,J*((b*2^i)*(aboveDegree T (b*2^i)).length) ≤ 4*T.size := by
  have ne : List.range J ≠ [] := fun h => by
    have q := congrArg List.length h
    simp at q
    omega
  obtain ⟨i,hi,h⟩ := find_min_charge (List.range J)
    (fun i => (b*2^i)*(aboveDegree T (b*2^i)).length) ne
  rw [List.length_range] at h
  have bound := degree_tax_total (List.finRange _) T.graph.degree b J
  rw [T.graph.degree_sum _ (List.nodup_finRange _) (fun e _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)]
    at bound
  refine ⟨i,List.mem_range.mp hi,Nat.le_trans h (Nat.le_trans bound ?_)⟩
  unfold Tree.size
  omega

end BHPT.AtomPrep.Decomp
