module
public import BHPT.PathCaseActive
public import BHPT.SmallCoreHall

@[expose] public section

/-! Exact mixed-test stability across ordinary payment, mask trimming,
and removal of the unused odd host. Lists of vertices/guests are
literal; mixed tests do not identify correlation with a product of
marginals. -/

namespace BHPT.PathCase

open BHPT.SmallCore

variable {α : Type}

def condition {α : Type} (T : List (α → Bool)) (x : α) : Bool :=
  T.all fun f => f x

def edits (W : List α) (f g : α → Bool) : Nat :=
  W.countP fun x => f x != g x

theorem countP_compare (W : List α) (f g : α → Bool) :
    W.countP f ≤ W.countP g + edits W f g := by
  induction W with
  | nil => simp [edits]
  | cons a W ih =>
    cases F : f a <;> cases G : g a <;> simp [edits,F,G] at ih ⊢ <;> omega

theorem edits_comm (W : List α) (f g : α → Bool) : edits W f g = edits W g f := by
  apply congrArg (fun p : α → Bool => W.countP p)
  funext x
  cases f x <;> cases g x <;> rfl

private theorem edits_and (W : List α) (f g h k : α → Bool) :
    edits W (fun x => f x && h x) (fun x => g x && k x)
      ≤ edits W f g + edits W h k := by
  induction W with
  | nil => simp [edits]
  | cons a W ih =>
    cases hf : f a <;> cases hg : g a <;> cases hh : h a <;> cases hk : k a <;>
      simp [edits,hf,hg,hh,hk] at ih ⊢ <;> omega

theorem edits_not (W : List α) (f g : α → Bool) :
    edits W (fun x => !f x) (fun x => !g x) = edits W f g := by
  change W.countP _ = W.countP _
  apply congrArg (fun p : α → Bool => W.countP p)
  funext x
  cases hf : f x <;> cases hg : g x <;> simp [hf,hg]

theorem edits_condition (W : List α) (T : List ((α → Bool) × (α → Bool))) :
    edits W (condition (T.map Prod.fst)) (condition (T.map Prod.snd))
      ≤ (T.map fun t => edits W t.1 t.2).sum := by
  induction T with
  | nil =>
    change edits W (fun _ => true) (fun _ => true) ≤ 0
    simp [edits]
  | cons t T ih =>
    simp only [List.map_cons,List.sum_cons]
    have e := edits_and W t.1 t.2 (condition (T.map Prod.fst)) (condition (T.map Prod.snd))
    exact Nat.le_trans e (Nat.add_le_add_left ih _)

/-- Each changed condition is billed once, regardless of whether the
other conditions overlap or are correlated. -/
theorem pattern_change (W : List α) (T : List ((α → Bool) × (α → Bool))) :
    let A := W.countP (condition (T.map Prod.fst))
    let B := W.countP (condition (T.map Prod.snd))
    let D := (T.map fun t => edits W t.1 t.2).sum
    A ≤ B+D ∧ B ≤ A+D := by
  dsimp only
  have d := edits_condition W T
  refine ⟨?_,?_⟩
  · exact Nat.le_trans (countP_compare W _ _) (Nat.add_le_add_left d _)
  · have q := countP_compare W (condition (T.map Prod.snd)) (condition (T.map Prod.fst))
    rw [edits_comm] at q
    exact Nat.le_trans q (Nat.add_le_add_left d _)

noncomputable def AdjBit (G : Graph v) (x y : Fin v) : Bool := by
  classical
  exact decide (G.Adj x y)

theorem adjBit_true (G : Graph v) (x y : Fin v) : AdjBit G x y = true ↔ G.Adj x y := by
  classical
  simp [AdjBit]

/-- A true simple-graph subtraction. In particular the host-side
neighbourhood edits never exceed paid edge incidences, even when both
endpoints appear among a test's fixed labels. -/
def GraphRemainder (G : Graph v) (R : List (Edge v)) : Graph v :=
  ⟨Hall.without G.edges R,Hall.without_nodup G.nodup⟩

private theorem new_adj_old (G : Graph v) (R : List (Edge v)) {x y : Fin v}
    (h : (GraphRemainder G R).Adj x y) : G.Adj x y := by
  obtain ⟨e,he,es⟩ := h
  exact ⟨e,(Hall.mem_without.mp he).1,es⟩

def others (x : Fin v) (R : List (Edge v)) : List (Fin v) :=
  R.filterMap fun e => if x = e.low then some e.high else if x = e.high then some e.low else none

theorem others_length (x : Fin v) (R : List (Edge v)) : (others x R).length = edgeIncidence x R := by
  unfold others edgeIncidence
  rw [List.length_filterMap_eq_countP,←List.countP_eq_length_filter]
  apply congrArg (fun f : Edge v → Bool => R.countP f)
  funext e
  by_cases a : x = e.low <;> by_cases b : x = e.high <;> simp [Graph.incident,a,b,e.low_ne_high.symm]

private theorem different_neighbor (G : Graph v) (R : List (Edge v)) {x y : Fin v}
    (h : AdjBit G x y ≠ AdjBit (GraphRemainder G R) x y) : y ∈ others x R := by
  have adj : G.Adj x y := by
    by_cases gg : G.Adj x y
    · exact gg
    · exfalso
      have rr : ¬(GraphRemainder G R).Adj x y := fun he => gg (new_adj_old G R he)
      classical
      exact h (by simp [AdjBit,gg,rr])
  obtain ⟨e,m,e'⟩ := adj
  have mem : e ∈ R := by
    by_cases r : e ∈ R
    · exact r
    · exfalso
      have a : (GraphRemainder G R).Adj x y := ⟨e,Hall.mem_without.mpr ⟨m,r⟩,e'⟩
      exact h ((adjBit_true G x y).mpr ⟨e,m,e'⟩ |>.trans ((adjBit_true _ x y).mpr a).symm)
  refine List.mem_filterMap.mpr ⟨e,mem,?_⟩
  rcases e' with a | a
  · simp [a.1,a.2]
  · simp [a.1,a.2,e.low_ne_high.symm]

theorem degree_edits (G : Graph v) (R : List (Edge v)) (x : Fin v)
    (W : List (Fin v)) (nd : W.Nodup) :
    edits W (AdjBit G x) (AdjBit (GraphRemainder G R) x) ≤ edgeIncidence x R := by
  rw [edits,List.countP_eq_length_filter,←others_length]
  let f := fun y => AdjBit G x y != AdjBit (GraphRemainder G R) x y
  have d : (W.filter f).Nodup := nd.filter _
  apply d.length_le_of_subset
  intro y m
  have e := (List.mem_filter.mp m).2
  exact different_neighbor G R (by simpa [f] using e)

end BHPT.PathCase
