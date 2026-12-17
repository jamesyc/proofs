module
public import BHPT.GraphLemmas
public import BHPT.Stock

@[expose] public section

namespace BHPT

namespace Graph.Path

variable {v : Nat} {G : Graph v} {x y : Fin v}

theorem vertices_le (p : G.Path x y) : p.tail.length+1 ≤ v := by
  have h := p.distinct.length_le_of_subset
    (l₂ := List.finRange v) (fun {z} _ => List.mem_finRange z)
  simpa only [List.length_cons, List.length_finRange] using h

theorem short_path_tail {G : Graph v} {x y : Fin v} (p : G.Path x y) (hv : v ≤ 2) :
    p.tail = if x = y then [] else [y] := by
  have h := vertices_le p
  cases e : p.tail with
  | nil =>
    have hxy : x = y := by simpa [e] using p.endpoint
    simp [hxy]
  | cons z zs =>
    have hz : zs.length = 0 := by
      rw [e, List.length_cons] at h
      omega
    have hnil := List.eq_nil_of_length_eq_zero hz
    subst zs
    have hzy : z = y := by simpa [e] using p.endpoint
    have hn : x ≠ z := by simpa [e] using p.distinct
    subst z
    simp [hn]

end Graph.Path

/-- A new guest consisting of one edge, used only to reach an exact
edge budget before invoking an exact-packing branch. -/
def unitTree : Tree where
  order := 2
  nonempty := by decide
  graph := Edge.graphComplete 2
  connected := by
    intro x y
    by_cases eq : x = y
    · subst y
      exact ⟨⟨[], trivial, rfl, by simp⟩⟩
    · exact ⟨⟨[y], ⟨Graph.adj_complete.mpr eq, trivial⟩, rfl, by simp [eq]⟩⟩
  acyclic := by
    intro x y p q
    exact (p.short_path_tail (by decide)).trans (q.short_path_tail (by decide)).symm

@[simp] theorem unitTree_size : unitTree.size = 1 := rfl

namespace Family

def append (F : Family m) (G : Family k) : Family (m+k) := Fin.addCases F G

def takeLeft (F : Family (m+k)) : Family m := fun i => F (i.castAdd k)

theorem left_append (F : Family m) (G : Family k) : takeLeft (append F G) = F := by
  funext i
  simp [takeLeft, append]

theorem total_append (F : Family m) (G : Family k) :
    totalEdges (append F G) = totalEdges F + totalEdges G := by
  unfold totalEdges Series
  rw [List.ofFn_add, List.sum_append]
  change (List.ofFn fun i => (append F G (i.castAdd k)).size).sum +
    (List.ofFn fun i => (append F G (i.natAdd m)).size).sum = _
  simp [append, Fin.addCases_right]

end Family

namespace Packing

/-- Restrictions are made on the original guest indices, not by changing a
physical edge or replacing an embedding. -/
def takeLeft {F : Family (m+k)} (P : Packing n F) : Packing n (Family.takeLeft F) where
  embeddings i := P.embeddings (i.castAdd k)
  disjoint := by
    have h := P.disjoint
    unfold paidEdges at h ⊢
    rw [List.ofFn_add, List.flatten_append, List.nodup_append] at h
    exact h.1

end Packing

theorem total_units (k : Nat) : totalEdges (fun _ : Fin k => unitTree) = k := by
  change Series (fun _ : Fin k => 1) = k
  induction k with
  | zero => exact series_zero _
  | succ k ih => rw [series_succ, ih]; omega

def ExactBHPTAt (n : Nat) : Prop :=
  ∀ {m} (F : Family m), Fits n F → totalEdges F = hostBudget n → Nonempty (Packing n F)

/-- Padding needs no assumption that guests can be merged into n-edge bins. -/
theorem of_exact (hn : 1 ≤ n) (exactPacking : ExactBHPTAt n) : BHPTAt n := by
  intro m F fits
  let k := hostBudget n - totalEdges F
  let G : Family k := fun _ => unitTree
  have htotal : totalEdges (Family.append F G) = hostBudget n := by
    rw [Family.total_append]
    change totalEdges F + totalEdges (fun _ : Fin k => unitTree) = hostBudget n
    rw [total_units]
    exact Nat.add_sub_of_le fits.2
  have hfit : Fits n (Family.append F G) := by
    refine ⟨?_, Nat.le_of_eq htotal⟩
    intro i
    induction i using Fin.addCases with
    | left i => simpa [Family.append] using fits.1 i
    | right i => simpa [Family.append, Fin.addCases_right, G] using hn
  obtain ⟨P⟩ := exactPacking _ hfit htotal
  exact ⟨Family.left_append F G ▸ P.takeLeft⟩

end BHPT
