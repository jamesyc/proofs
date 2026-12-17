module
public import BHPT.PathCaseCrop

@[expose] public section

/-! Physical parity of real leaves and of fixed-end path pieces.
The converse conditions are explicit; these lemmas do not assert
the existence of a legal assignment of the parity heads. -/

namespace BHPT.PathCase

def edgeIncidence (x : Fin v) (E : List (Edge v)) : Nat :=
  (E.filter (Graph.incident x)).length

def point (x y : Fin v) : Nat := if x = y then 1 else 0

def endIncidence (x : Fin v) (P : List (Fin v × Fin v)) : Nat :=
  (P.map fun p => point x p.1 + point x p.2).sum

@[simp] theorem edgeIncidence_append (x : Fin v) (A B : List (Edge v)) :
    edgeIncidence x (A ++ B) = edgeIncidence x A + edgeIncidence x B := by
  simp [edgeIncidence]

theorem edgeIncidence_perm (x : Fin v) {A B : List (Edge v)} (h : A.Perm B) :
    edgeIncidence x A = edgeIncidence x B :=
  (h.filter _).length_eq

theorem edgeIncidence_eq_sum (x : Fin v) (E : List (Edge v)) :
    edgeIncidence x E = (E.map fun e => point x e.low + point x e.high).sum := by
  induction E with
  | nil => rfl
  | cons e E h =>
    by_cases a : x = e.low
    · subst x
      simp [edgeIncidence, Graph.incident, point, e.low_ne_high] at h ⊢
      omega
    by_cases b : x = e.high
    · subst x
      simp [edgeIncidence, Graph.incident, point, e.low_ne_high.symm] at h ⊢
      omega
    · simp [edgeIncidence, Graph.incident, point, a, b] at h ⊢
      omega

private theorem adjacent_series_mod_two (k : Nat) (f : Fin (k+1) → Nat) :
    (Series fun a : Fin k => f a.castSucc + f a.succ) % 2 =
       (f 0 + f (Fin.last k)) % 2 := by
  induction k with
  | zero =>
    rw [series_zero]
    have h : Fin.last 0 = (0 : Fin 1) := Fin.ext rfl
    rw [h]
    omega
  | succ k ih =>
    rw [series_succ]
    let q : Fin (k+1) → Nat := fun a => f a.succ
    have h := ih q
    change (f 0 + f (0 : Fin (k+1)).succ +
      (Series fun a : Fin k => q a.castSucc + q a.succ)) % 2 =
        (f 0 + f (Fin.last (k+1))) % 2
    change (Series fun a : Fin k => q a.castSucc + q a.succ) % 2 =
      (f (0 : Fin (k+1)).succ + f (Fin.last (k+1))) % 2 at h
    omega

theorem run_parity {G : Graph v} (R : Run G k) (x : Fin v) :
    edgeIncidence x R.edges % 2 =
      (point x (R.site 0) + point x (R.site (Fin.last k))) % 2 := by
  rw [edgeIncidence_eq_sum]
  have H : ∀ a : Fin k,
      point x (R.edge a).low + point x (R.edge a).high =
        point x (R.site a.castSucc) + point x (R.site a.succ) := by
    intro a
    rcases R.edge_ends a with E | E
    · rw [E.1, E.2]
    · rw [E.1, E.2, Nat.add_comm]
  unfold Run.edges
  rw [List.map_map]
  have e : ((List.finRange k).map (fun a : Fin k =>
      point x (R.edge a).low + point x (R.edge a).high)) =
    ((List.finRange k).map (fun a : Fin k =>
      point x (R.site a.castSucc) + point x (R.site a.succ))) := by
    apply List.map_congr_left
    exact fun a _ => H a
  simp only [Function.comp_def, e]
  rw [List.finRange, List.map_ofFn]
  change (Series fun a : Fin k => point x (R.site a.castSucc) + point x (R.site a.succ)) % 2 = _
  exact adjacent_series_mod_two k (fun a => point x (R.site a))

def LedgerParity (G : Graph v) (P : List (Fin v × Fin v)) : Prop :=
  ∀ x, edgeIncidence x G.edges % 2 = endIncidence x P % 2

/-- Completing one original request removes exactly its two endpoint
contributions modulo two. It does not change any other request. -/
theorem pay_complete_path {G G' : Graph v} {k : Nat}
    (R : Run G k) (P : List (Fin v × Fin v))
    (paid : G.edges.Perm (G'.edges ++ R.edges))
    (h : LedgerParity G ((R.site 0, R.site (Fin.last k)) :: P)) :
    LedgerParity G' P := by
  intro x
  have xh := h x
  have eq := edgeIncidence_perm x paid
  rw [edgeIncidence_append] at eq
  have rr := run_parity R x
  change edgeIncidence x G.edges % 2 =
    (point x (R.site 0) + point x (R.site (Fin.last k)) + endIncidence x P) % 2 at xh
  omega

/-- Paying only one outer piece moves an outstanding endpoint from
the old fixed label to the new one, preserving exact parity. -/
theorem pay_outer_piece {G G' : Graph v} {k : Nat}
    (R : Run G k) (other : Fin v) (P : List (Fin v × Fin v))
    (paid : G.edges.Perm (G'.edges ++ R.edges))
    (h : LedgerParity G ((R.site 0, other) :: P)) :
    LedgerParity G' ((R.site (Fin.last k), other) :: P) := by
  intro x
  have xh := h x
  have eq := edgeIncidence_perm x paid
  rw [edgeIncidence_append] at eq
  have rr := run_parity R x
  change edgeIncidence x G.edges % 2 =
    (point x (R.site 0) + point x other + endIncidence x P) % 2 at xh
  change edgeIncidence x G'.edges % 2 =
    (point x (R.site (Fin.last k)) + point x other + endIncidence x P) % 2
  omega

structure RealLeafEdge (v : Nat) where
  parent : Fin v
  tip : Fin v
  ne : parent ≠ tip

def RealLeafEdge.image (p : RealLeafEdge v) : Edge v :=
  Edge.ofDistinct p.parent p.tip p.ne

def parentIncidence (x : Fin v) (W : List (RealLeafEdge v)) : Nat :=
  (W.map fun p => point x p.parent).sum

def tipIncidence (x : Fin v) (W : List (RealLeafEdge v)) : Nat :=
  (W.map fun p => point x p.tip).sum

theorem leaf_image_incidence (x : Fin v) (W : List (RealLeafEdge v)) :
    edgeIncidence x (W.map RealLeafEdge.image) = parentIncidence x W + tipIncidence x W := by
  induction W with
  | nil => rfl
  | cons p W ih =>
    rw [edgeIncidence_eq_sum] at ih ⊢
    simp only [List.map_cons, List.sum_cons, parentIncidence, tipIncidence] at ih ⊢
    have q : point x p.image.low + point x p.image.high = point x p.parent + point x p.tip := by
      unfold RealLeafEdge.image Edge.ofDistinct
      split <;> simp [Edge.low, Edge.high, Nat.add_comm]
    omega

/-- Stage B parity is exactly the required parity of the selected
real head multiplicities. There is no distinct-parent hypothesis. -/
theorem real_leaf_payment_iff {G G' : Graph v}
    (P : List (Fin v × Fin v)) (W : List (RealLeafEdge v))
    (paid : G.edges.Perm (G'.edges ++ W.map RealLeafEdge.image)) :
    LedgerParity G' P ↔
      ∀ x, tipIncidence x W % 2 =
          (edgeIncidence x G.edges + endIncidence x P + parentIncidence x W) % 2 := by
  have eq (x : Fin v) := edgeIncidence_perm x paid
  simp only [edgeIncidence_append, leaf_image_incidence] at eq
  constructor
  · intro h x
    have hh := h x
    have ee := eq x
    omega
  · intro h x
    have hh := h x
    have ee := eq x
    omega

end BHPT.PathCase
