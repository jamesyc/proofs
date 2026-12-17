module
public import BHPT.AtomAnchorPayment

@[expose] public section

namespace BHPT.AtomPrep.PinMerge

open Coins Nibble
variable {v g : Nat}

def readAdjacent (h : Fin v) (e : Edge v) : Option (Fin v) :=
  if h=e.low then some e.high else if h=e.high then some e.low else none

theorem read_adjacent_sorted (h x y : Fin v) (n : x≠y) :
    readAdjacent h (Edge.ofDistinct x y n)=(if h=x then some y else if h=y then some x else none) := by
  unfold readAdjacent Edge.ofDistinct
  split
  · rfl
  · simp only [Edge.low,Edge.high]
    by_cases a : h=x
    · subst h
      simp [n]
    · by_cases b : h=y
      · subst h
        simp [n.symm]
      · simp [a,b]

theorem anchor_neighbors_exact (L : List (Fin v)) (x y : Fin v) (neq : ∀ z∈L,z≠y) :
    oldNeighbors (edgesAtAnchor L y neq) x=
      L.filterMap (fun z => if x=z then some y else if x=y then some z else none) := by
  change (L.attach.map (fun z => Edge.ofDistinct z.val y (neq z.val z.property))).filterMap (readAdjacent x)=_
  rw [List.filterMap_map]
  have eq : readAdjacent x ∘ (fun z : {z : Fin v // z∈L} => Edge.ofDistinct z.val y (neq z.val z.property)) =
      (fun z : Fin v => if x=z then some y else if x=y then some z else none) ∘ Subtype.val := by
    funext z
    exact read_adjacent_sorted x z.val y (neq z.val z.property)
  rw [eq,←List.filterMap_map,List.attach_map_subtype_val]

theorem label_mult_neighbors_append (A B : List (Edge v)) (x y : Fin v) :
    labelMultiplicity (oldNeighbors (A++B) x) y=
      labelMultiplicity (oldNeighbors A x) y+labelMultiplicity (oldNeighbors B x) y := by
  simp only [oldNeighbors,List.filterMap_append,labelMultiplicity,List.countP_append]

theorem label_mult_neighbors_symm (L : List (Edge v)) (x y : Fin v) :
    labelMultiplicity (oldNeighbors L x) y=labelMultiplicity (oldNeighbors L y) x := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    change labelMultiplicity (oldNeighbors ([e]++L) x) y=labelMultiplicity (oldNeighbors ([e]++L) y) x
    rw [label_mult_neighbors_append,label_mult_neighbors_append,ih]
    congr 1
    have nd := e.low_ne_high
    unfold oldNeighbors
    by_cases ax : x=e.low
    · subst x
      by_cases ay : y=e.high
      · subst y
        simp [labelMultiplicity,nd.symm]
      · by_cases lo : y=e.low
        · subst y
          simp [labelMultiplicity,nd.symm]
        · simp [labelMultiplicity,ay,lo,Ne.symm ay]
    · by_cases bx : x=e.high
      · subst x
        by_cases ay : y=e.low
        · subst y
          simp [labelMultiplicity,nd.symm]
        · by_cases hi : y=e.high
          · subst y
            simp [labelMultiplicity,nd.symm]
          · simp [labelMultiplicity,ay,hi,Ne.symm ay,nd.symm]
      · by_cases ay : y=e.low
        · subst y
          simp [labelMultiplicity,ax,bx,Ne.symm bx]
        · by_cases byy : y=e.high
          · subst y
            simp [labelMultiplicity,ax,bx,nd.symm,Ne.symm ax]
          · simp [labelMultiplicity,ax,bx,ay,byy]

private theorem filterMap_keep (L : List α) (p : α→Bool) :
    L.filterMap (fun x => if p x then some x else none)=L.filter p := by
  induction L with
  | nil => rfl
  | cons x L ih => cases hx : p x <;> simp [hx,ih]

private theorem mult_at_most_one (L : List (Fin v)) (y : Fin v) (nd : L.Nodup) :
    labelMultiplicity L y≤1 := by
  rw [labelMultiplicity,List.countP_eq_length_filter]
  have sub : (L.filter fun z => decide (z=y)) ⊆ [y] := fun z t =>
    List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp t).2)
  exact List.Nodup.length_le_of_subset (nd.filter _) sub

theorem new_link_mult_center (L : List (Fin v)) (u y : Fin v)
    (neq : ∀ x∈L,x≠u) :
    labelMultiplicity (oldNeighbors (edgesAtAnchor L u neq) u) y=labelMultiplicity L y := by
  rw [anchor_neighbors_exact]
  congr 1
  have e : (fun z : Fin v => if u=z then some u else some z)=(fun z => some z) := by
    funext z
    by_cases same : u=z
    · subst z
      simp
    · simp [same]
  simp only [ite_true,e,List.filterMap_some]

theorem new_link_mult_off_center (L : List (Fin v)) (u x y : Fin v)
    (neq : ∀ z∈L,z≠u) (xu : x≠u) (yu : y≠u) :
    labelMultiplicity (oldNeighbors (edgesAtAnchor L u neq) x) y=0 := by
  rw [anchor_neighbors_exact]
  unfold labelMultiplicity
  induction L with
  | nil => rfl
  | cons z L ih =>
    by_cases xz : x=z
    · simpa [xu,xz,yu.symm] using ih (fun a m => neq a (List.mem_cons_of_mem _ m))
    · simpa [xu,xz] using ih (fun a m => neq a (List.mem_cons_of_mem _ m))

/-- The actual repeated-pair condition survives a new payment.
Every added link shares the new center, and distinct original
predecessor slots give at most one increase at each pair.
No change is made to the count of any nonincident pair. -/
theorem AnchorGuardStock.pair_cap_preserved (S : AnchorGuardStock v g)
    (i : Fin g) (u : Fin v) (near L direct : List (Fin v))
    (allowed : S.allowed i near L direct u=true) (nd : L.Nodup)
    (neq : ∀ x∈L,x≠u)
    (prev : ∀ x y,labelMultiplicity (oldNeighbors S.allLinks x) y≤S.pairCap) :
    ∀ x y,labelMultiplicity (oldNeighbors (S.allLinks++edgesAtAnchor L u neq) x) y≤S.pairCap := by
  have ok := (AnchorGuardStock.rules allowed).2.2.2.1
  intro x y
  by_cases h : x=u
  · subst x
    rw [label_mult_neighbors_append,new_link_mult_center]
    by_cases inL : y∈L
    · rw [label_mult_neighbors_symm S.allLinks u y]
      have a := ok y inL
      have b := mult_at_most_one L y nd
      omega
    · have zero : labelMultiplicity L y=0 := by
        unfold labelMultiplicity
        have a : L.filter (fun z => decide (z=y))=[] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro z zm
          obtain ⟨h₁,h₂⟩ := List.mem_filter.mp zm
          exact inL (of_decide_eq_true h₂ ▸ h₁)
        rw [List.countP_eq_length_filter,a,List.length_nil]
      rw [zero,Nat.add_zero]
      exact prev u y
  · by_cases hy : y=u
    · subst y
      rw [label_mult_neighbors_symm _ x u,label_mult_neighbors_append,new_link_mult_center,
        label_mult_neighbors_symm S.allLinks u x]
      by_cases inL : x∈L
      · have a := ok x inL
        have b := mult_at_most_one L x nd
        omega
      · have zero : labelMultiplicity L x=0 := by
          unfold labelMultiplicity
          have a : L.filter (fun z => decide (z=x))=[] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro z zm
            obtain ⟨h₁,h₂⟩ := List.mem_filter.mp zm
            exact inL (of_decide_eq_true h₂ ▸ h₁)
          rw [List.countP_eq_length_filter,a,List.length_nil]
        rw [zero,Nat.add_zero]
        exact prev x u
    · rw [label_mult_neighbors_append,new_link_mult_off_center L u x y neq h hy,Nat.add_zero]
      exact prev x y

end BHPT.AtomPrep.PinMerge
