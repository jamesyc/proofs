module
public import BHPT.PathCaseHall
public import BHPT.PathCaseActive

@[expose] public section

/-! Real Stage-B leaf identities and the first (odd-head) pass. This
keeps the literal edge chosen for every covered head. The quantitative
orientation pretests and the second common-head sweep are separate. -/

namespace BHPT.PathCase

open BHPT.SmallCore

structure LeafRoster (v g : Nat) where
  count : Nat
  guest : Fin count → Fin g
  parent : Fin count → Fin v
  allowed : Fin g → Fin v → Bool

def orientedHead (orient : Edge v → Bool) (e : Edge v) : Fin v :=
  if orient e then e.high else e.low

def orientedTail (orient : Edge v → Bool) (e : Edge v) : Fin v :=
  if orient e then e.low else e.high

namespace LeafRoster

variable {v g : Nat} (L : LeafRoster v g)

def parentCount (x : Fin v) : Nat :=
  (List.finRange L.count).countP fun a => L.parent a == x

def needsOdd (H : Graph v) (P : List (Fin v × Fin v)) (x : Fin v) : Bool :=
  (H.degree x + endIncidence x P + L.parentCount x) % 2 == 1

def oddTargets (H : Graph v) (P : List (Fin v × Fin v)) : List (Fin v) :=
  (List.finRange v).filter (L.needsOdd H P)

theorem oddTargets_nodup (H : Graph v) (P : List (Fin v × Fin v)) :
    (L.oddTargets H P).Nodup := (List.nodup_finRange _).filter _

def permissible (H : Graph v) (orient : Edge v → Bool) (x : Fin v) (a : Fin L.count) : Prop :=
  L.allowed (L.guest a) x = true ∧
    ∃ e ∈ H.edges, orientedTail orient e = L.parent a ∧ orientedHead orient e = x

noncomputable instance (H : Graph v) (orient : Edge v → Bool) :
    DecidableRel (L.permissible H orient) :=
  fun _ _ => Classical.propDecidable _

abbrev TargetSelection (H : Graph v) (orient : Edge v → Bool) :=
  Hall.Selection (L.permissible H orient) (List.finRange v) (List.finRange L.count)

theorem choose_all_targets (H : Graph v) (orient : Edge v → Bool) (q : Nat)
    (room : v ≤ L.count)
    (small : ∀ x : Fin v,
      q ≤ (Hall.neighbors (L.permissible H orient) [x] (List.finRange L.count)).length)
    (spread : ∀ W : List (Fin L.count), W.Nodup → L.count-v ≤ W.length →
      v < q + (Hall.neighbors (fun a x => L.permissible H orient x a) W
        (List.finRange v)).length) : Nonempty (L.TargetSelection H orient) := by
  apply ParityHall.selectTargets (List.nodup_finRange _) (List.nodup_finRange _) q
  · simpa only [List.length_finRange] using room
  · exact fun x _ => small x
  · intro W nd _ h
    simp only [List.length_finRange] at h ⊢
    exact spread W nd h

variable {L} {H : Graph v} {orient : Edge v → Bool}

def chooseLeaf (S : L.TargetSelection H orient) (x : Fin v) : Fin L.count :=
  S.pick ⟨x, List.mem_finRange x⟩

theorem chooseLeaf_inj (S : L.TargetSelection H orient) {x y : Fin v}
    (e : chooseLeaf S x = chooseLeaf S y) : x = y :=
  congrArg Subtype.val (S.injective e)

theorem choice_legal (S : L.TargetSelection H orient) (x : Fin v) :
    L.permissible H orient x (chooseLeaf S x) :=
  (S.legal ⟨x, List.mem_finRange x⟩).2

noncomputable def chooseEdge (S : L.TargetSelection H orient) (x : Fin v) : Edge v :=
  Classical.choose (choice_legal S x).2

theorem chooseEdge_legal (S : L.TargetSelection H orient) (x : Fin v) :
    chooseEdge S x ∈ H.edges ∧
    orientedTail orient (chooseEdge S x) = L.parent (chooseLeaf S x) ∧
    orientedHead orient (chooseEdge S x) = x :=
  Classical.choose_spec (choice_legal S x).2

theorem chooseEdge_inj (S : L.TargetSelection H orient) {x y : Fin v}
    (e : chooseEdge S x = chooseEdge S y) : x = y := by
  have h := congrArg (orientedHead orient) e
  rw [(chooseEdge_legal S x).2.2, (chooseEdge_legal S y).2.2] at h
  exact h

def firstLeaves (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    List (Fin L.count) := (L.oddTargets H P).map (chooseLeaf S)

noncomputable def firstEdges (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    List (Edge v) := (L.oddTargets H P).map (chooseEdge S)

theorem firstLeaves_nodup (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    (firstLeaves S P).Nodup :=
  List.pairwise_map.mpr ((L.oddTargets_nodup H P).imp fun h e => h (chooseLeaf_inj S e))

theorem firstEdges_nodup (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    (firstEdges S P).Nodup :=
  List.pairwise_map.mpr ((L.oddTargets_nodup H P).imp fun h e => h (chooseEdge_inj S e))

theorem firstEdges_sub (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    firstEdges S P ⊆ H.edges := by
  intro e he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
  exact (chooseEdge_legal S x).1

theorem firstEdges_head_stock (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    (firstEdges S P).map (orientedHead orient) = L.oddTargets H P := by
  unfold firstEdges
  rw [List.map_map]
  simpa only [Function.comp_def, List.map_id_fun, id_eq] using
    (List.map_congr_left (l := L.oddTargets H P) (g := id)
      (fun x _ => (chooseEdge_legal S x).2.2))

def unassigned (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    List (Fin L.count) := Hall.without (List.finRange L.count) (firstLeaves S P)

private theorem sum_points (x : Fin v) :
    (Series fun y => point y x) = 1 := by
  have q := series_count_fibres id [x]
  have e : (fun y => ([x] : List (Fin v)).countP (fun z => id z == y)) =
      (fun y => point y x) := by
    funext y
    by_cases b : y = x
    · subst y
      simp [point]
    · simp [point,b, Ne.symm b]
  rw [e] at q
  exact q

private theorem sum_pending (P : List (Fin v × Fin v)) :
    (Series fun x => endIncidence x P) = 2*P.length := by
  induction P with
  | nil =>
    change (Series fun _ : Fin v => 0) = 0
    induction v with
    | zero => exact series_zero _
    | succ v ih => rw [series_succ, ih]
  | cons p P ih =>
    have he : (fun x => endIncidence x (p :: P)) =
      (fun x => (point x p.1 + point x p.2) + endIncidence x P) := rfl
    rw [he, series_add, series_add, sum_points, sum_points, ih, List.length_cons]
    omega

private theorem sum_mod_two (f : Fin n → Nat) :
    (Series fun x => (f x) % 2) % 2 = (Series f) % 2 := by
  induction n with
  | zero => rw [series_zero, series_zero]
  | succ n ih =>
    rw [series_succ, series_succ]
    have h := ih (fun x => f x.succ)
    omega

private theorem count_if_sum (p : α → Bool) (X : List α) :
    (X.filter p).length = (X.map fun x => if p x then 1 else 0).sum := by
  induction X with
  | nil => rfl
  | cons x X ih => by_cases h : p x <;> simp [h,ih,Nat.add_comm]

/-- Without any distribution assumption on the edge orientations,
the unassigned leaf count is even, because each real pending path
contributes two endpoints and the real residual degree sum is even. -/
theorem unassigned_even (S : L.TargetSelection H orient) (P : List (Fin v × Fin v)) :
    (unassigned S P).length % 2 = 0 := by
  let f : Fin v → Nat := fun x => H.degree x + endIncidence x P + L.parentCount x
  have pointwise (x : Fin v) : (if L.needsOdd H P x then 1 else 0) = f x % 2 := by
    have h := Nat.mod_lt (f x) (by decide : 0 < 2)
    change (if (f x % 2 == 1) then 1 else 0) = f x % 2
    by_cases p : f x % 2 = 1
    · simp [p]
    · have z : f x % 2 = 0 := by omega
      simp [z]
  have len : (L.oddTargets H P).length = Series fun x => f x % 2 := by
    unfold oddTargets Series
    rw [count_if_sum]
    simp only [List.finRange, List.map_ofFn, Function.comp_def, pointwise]
  have hp : (Series fun x => L.parentCount x) = L.count := by
    unfold parentCount
    rw [series_count_fibres, List.length_finRange]
  have fs : (Series f) = 2*H.edges.length + 2*P.length + L.count := by
    unfold f
    rw [series_add, series_add, series_degree, sum_pending, hp]
  have all := Hall.length_without (List.nodup_finRange L.count) (firstLeaves_nodup S P)
    (fun {_} _ => List.mem_finRange _)
  change (firstLeaves S P).length + (unassigned S P).length =
    (List.finRange L.count).length at all
  simp only [firstLeaves, List.length_map, List.length_finRange] at all
  have res := sum_mod_two f
  rw [← len, fs] at res
  omega

end LeafRoster
end BHPT.PathCase
