module
public import BHPT.PathChestFibre
public import BHPT.SmallCoreLayers

@[expose] public section

/-! From integral cut inequalities to a spread-out menu of legal full
fibre steps. A diamond is offered at most once across the entire menu. -/
namespace BHPT.PathCase
open SmallCore

variable {b j n p : Nat} {C : Chest b j} {L : List (Triangle b)}
    {D : List (Diamond b j)} {z : Fin b}

theorem perm_range_of_bucket {α : Type} (A : List α) (f : α → Fin n)
    (h : ∀ x, (bucket A f x).length = 1) :
    (A.map f).Perm (List.finRange n) := by
  apply List.perm_iff_count.mpr
  intro x
  rw [(List.nodup_finRange n).count_of_mem (List.mem_finRange x)]
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  have eq : ((· == x) ∘ f) = (fun a => decide (f a = x)) := by
    funext a
    exact Bool.eq_iff_iff.mpr (by simp)
  rw [eq]
  exact h x

theorem complete_index {α : Type} (A : List α) :
    (List.finRange A.length).map A.get = A := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- The integral cut criterion yields disjoint full matchings on the
original edge IDs. The physical triangle repair can reuse this API. -/
theorem matching_layers (G : BipartiteCopies n n p) (d : Nat)
    (cut : ∀ X Y, X.Nodup → Y.Nodup →
      d * (X.length - Y.length) ≤ (G.crossing X Y).length) :
    ∃ M : List (List (Fin p)), M.length = d ∧ M.flatten.Nodup ∧
      ∀ A ∈ M, (A.map G.left).Perm (List.finRange n) ∧
               (A.map G.right).Perm (List.finRange n) := by
  obtain ⟨f⟩ := G.regular_factor d cut
  let K := G.restrict f.copies
  have a : ∀ x, K.leftDegree x = d := fun x =>
    (G.restrict_left f.copies x).trans (f.leftExact x)
  have c : ∀ y, K.rightDegree y = d := fun y =>
    (G.restrict_right f.copies y).trans (f.rightExact y)
  obtain ⟨P⟩ := K.regular_layers d a c
  refine ⟨P.matching.map (List.map f.copies.get), by simp [P.number], ?_, ?_⟩
  · rw [← List.map_flatten]
    have perm := P.partitions.map f.copies.get
    rw [complete_index] at perm
    exact perm.symm.nodup f.unique
  · intro A ha
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp ha
    rw [List.map_map,List.map_map]
    exact ⟨perm_range_of_bucket Q K.left (P.leftOnce _ hQ),
           perm_range_of_bucket Q K.right (P.rightOnce _ hQ)⟩

/-- An indexed list of distinct available links of one fibre.
It need not enumerate all available links; it must pay all cuts.
The full previous history D is a parameter. -/
structure Chest.Net (C : Chest b j) (L : List (Triangle b)) (z : Fin b)
    (D : List (Diamond b j)) (n p : Nat) where
  graph : BipartiteCopies n n p
  row : Fin n → Triangle b
  col : Fin n → Fin j × Fin b
  rows : ((List.finRange n).map row).Perm (fibre L z)
  cols : ((List.finRange n).map col).Perm (C.jobs z)
  link : Fin p → Diamond b j
  left : ∀ e, (link e).physical = row (graph.left e)
  right : ∀ e, (link e).req = col (graph.right e)
  openLink : ∀ e, C.openSlot D (link e).physical (link e).req
  unique : ∀ e f, link e = link f → e = f

/-- Every outcome qualifies as an exact step. Nodup on the flattened
list gives a marginal bound before any choice. -/
structure Chest.Menu (C : Chest b j) (L : List (Triangle b)) (z : Fin b)
    (D : List (Diamond b j)) (d : Nat) where
  outcomes : List (List (Diamond b j))
  size : outcomes.length = d
  steps : ∀ E ∈ outcomes, C.Step L z D E
  spread : outcomes.flatten.Nodup

namespace Chest.Net
variable (A : C.Net L z D n p)

def Cuts (d : Nat) : Prop :=
  ∀ X Y, X.Nodup → Y.Nodup →
    d * (X.length - Y.length) ≤ (A.graph.crossing X Y).length

theorem menu {d : Nat} (cut : A.Cuts d) : Nonempty (C.Menu L z D d) := by
  obtain ⟨M,sz,nd,good⟩ := matching_layers A.graph d cut
  refine ⟨⟨M.map (List.map A.link),by simp [sz],?_,?_⟩⟩
  · intro E he
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp he
    obtain ⟨a,b⟩ := good Q hQ
    constructor
    · have left : Diamond.physical ∘ A.link = A.row ∘ A.graph.left := funext A.left
      rw [List.map_map,left,← List.map_map]
      exact (a.map A.row).trans A.rows
    · have right : Diamond.req ∘ A.link = A.col ∘ A.graph.right := funext A.right
      rw [List.map_map,right,← List.map_map]
      exact (b.map A.col).trans A.cols
    · intro x hx
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
      exact A.openLink e
  · rw [← List.map_flatten]
    exact nodup_key nd fun e _ f _ h => A.unique e f h

end Chest.Net

end BHPT.PathCase
