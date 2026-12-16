module
public import Pivot.Basic

/-!
# Rooted forests in a finite graph

A rooted forest is recorded by its parent map; root vertices are fixed.
`Route` certifies eventual arrival at a root without a bound on the number
of steps.  The tree representation theorem identifies these maps with
minimal connected spanning edge relations when there is one root.
-/

@[expose] public section
namespace Pivot

/-- A symmetric, irreflexive graph on a finite vertex set. -/
structure Graph (n : Nat) where
  adj : Fin n → Fin n → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬ adj x x

/-- The deterministic trajectory from `x` reaches the root `z`. -/
inductive Route {α : Type} (R : α → Prop) (f : α → α) : α → α → Prop where
  | stop {z} : R z → Route R f z z
  | step {x z} : ¬ R x → Route R f (f x) z → Route R f x z

namespace Route

variable {α : Type} {R S : α → Prop} {f g : α → α} {x y z : α}

theorem terminal (h : Route R f x z) : R z := by
  induction h with
  | stop hz => exact hz
  | step _ _ ih => exact ih

theorem unique (h : Route R f x y) (k : Route R f x z) : y = z := by
  induction h with
  | stop hy =>
    cases k with
    | stop => rfl
    | step h _ => exact (h hy).elim
  | step hn _ ih =>
    cases k with
    | stop h => exact (hn h).elim
    | step _ k => exact ih k

theorem next (h : Route R f x z) (hn : ¬ R x) : Route R f (f x) z := by
  cases h with
  | stop hr => exact (hn hr).elim
  | step _ k => exact k

theorem shorten (h : Route R f x z) (sub : ∀ u, R u → S u)
    (eq : ∀ u, ¬ S u → g u = f u) : ∃ y, Route S g x y := by
  induction h with
  | stop hr => exact ⟨_, .stop (sub _ hr)⟩
  | @step t _ _ _ ih =>
    by_cases root : S t
    · exact ⟨t, .stop root⟩
    · obtain ⟨y, hy⟩ := ih
      exact ⟨y, .step root (by rw [eq t root]; exact hy)⟩

theorem prepend (h : Route S g x z) (sub : ∀ u, R u → S u)
    (eq : ∀ u, ¬ S u → g u = f u) (tail : ∃ w, Route R f z w) :
    ∃ w, Route R f x w := by
  induction h with
  | stop => exact tail
  | @step t _ nt _ ih =>
    obtain ⟨w, hw⟩ := ih tail
    exact ⟨w, .step (fun hr => nt (sub t hr)) (by rw [← eq t nt]; exact hw)⟩

theorem noBack (h : Route R f x z) (nx : ¬ R x) (ny : ¬ R (f x)) :
    f (f x) ≠ x := by
  induction h with
  | stop hr => exact (nx hr).elim
  | step _ _ ih =>
    intro bad
    exact ih ny (by rwa [bad]) (by rw [bad])

end Route

namespace Graph

variable {n : Nat} (G : Graph n)

/-- A parent representation of a spanning forest with prescribed roots. -/
structure Forest (R : Fin n → Prop) (f : Fin n → Fin n) : Prop where
  fixed : ∀ x, R x → f x = x
  edge : ∀ x, ¬ R x → G.adj x (f x)
  terminates : ∀ x, ∃ z, Route R f x z

/-- A listing exists, with no preselected starting or ending tree. -/
def Codes (R : Fin n → Prop) : Prop := ∃ f g, Hamilton (G.Forest R) Flip f g

/-- Iterate a parent map exactly `i` times. -/
def walk (f : Fin n → Fin n) (x : Fin n) : Nat → Fin n
  | 0 => x
  | i+1 => f (walk f x i)

variable {G} {R : Fin n → Prop} {f : Fin n → Fin n} {x z : Fin n}

theorem walk_advance (f : Fin n → Fin n) (x : Fin n) (i : Nat) :
    walk f (f x) i = walk f x (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg f ih

theorem walk_add (f : Fin n → Fin n) (x : Fin n) (i j : Nat) :
    walk f (walk f x i) j = walk f x (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

theorem walk_end (h : Route R f x z) :
    ∃ m, walk f x m = z ∧ ∀ i, i < m → ¬ R (walk f x i) := by
  induction h with
  | stop => exact ⟨0, rfl, fun _ h => by omega⟩
  | @step t _ ht _ ih =>
    obtain ⟨m, hm, h⟩ := ih
    refine ⟨m+1, (walk_advance f t m).symm.trans hm, ?_⟩
    intro i hi
    cases i with
    | zero => exact ht
    | succ i => rw [← walk_advance]; exact h i (by omega)

theorem walk_distinct {m i j : Nat} (term : R (walk f x m))
    (fresh : ∀ t, t < m → ¬ R (walk f x t)) (lt : i < j) (le : j ≤ m) :
    walk f x i ≠ walk f x j := by
  intro he
  have h := congrArg (fun w => walk f w (m-j)) he
  rw [walk_add, walk_add, show j + (m-j) = m by omega] at h
  exact fresh _ (by omega : i + (m-j) < m) (h.symm ▸ term)

theorem near_root (h : Route R f x z) (fresh : ¬ R x) :
    ∃ y, ¬ R y ∧ R (f y) := by
  induction h with
  | stop hr => exact (fresh hr).elim
  | @step t _ ht _ ih =>
    by_cases root : R (f t)
    · exact ⟨t, ht, root⟩
    · exact ih root


/-- Forget parent directions. -/
def Edges (f : Fin n → Fin n) (x y : Fin n) : Prop :=
  x ≠ y ∧ (f x = y ∨ f y = x)

/-- Reach a prescribed vertex in exactly `d` edges. -/
def WalkTo (E : Fin n → Fin n → Prop) (r : Fin n) : Nat → Fin n → Prop
  | 0, u => u = r
  | d+1, u => ∃ v, E u v ∧ WalkTo E r d v

/-- Every ordered pair of vertices is joined by a finite walk. -/
def Connected (E : Fin n → Fin n → Prop) : Prop :=
  ∀ x y, ∃ d, WalkTo E y d x

/-- The standard minimal-connected-spanning-subgraph characterization of a tree. -/
structure SpanningTree (G : Graph n) (E : Fin n → Fin n → Prop) : Prop where
  sub : ∀ x y, E x y → G.adj x y
  symm : ∀ {x y}, E x y → E y x
  connected : Connected E
  minimal : ∀ D, (∀ x y, D x y → E x y) → (∀ {x y}, D x y → D y x) →
    Connected D → ∀ x y, E x y → D x y

/-- The two orientations of one undirected edge. -/
def EdgeEq (u v x y : Fin n) : Prop := x = u ∧ y = v ∨ x = v ∧ y = u

/-- Exactly one edge is removed and exactly one edge at the same
vertex is inserted. -/
def Exchange (E D : Fin n → Fin n → Prop) : Prop :=
  ∃ u v w, v ≠ w ∧ (∀ x y, E x y ∧ ¬ D x y ↔ EdgeEq u v x y) ∧
    (∀ x y, D x y ∧ ¬ E x y ↔ EdgeEq u w x y)

theorem edges_symm {x y : Fin n} (h : Edges f x y) : Edges f y x :=
  ⟨Ne.symm h.1, h.2.symm⟩

theorem Forest.nonfixed (hf : G.Forest R f) (hn : ¬ R x) : f x ≠ x := by
  intro e
  exact G.loopless x (by simpa [e] using hf.edge x hn)

theorem Forest.noBack (hf : G.Forest R f) (hn : ¬ R x) : f (f x) ≠ x := by
  by_cases root : R (f x)
  · rw [hf.fixed _ root]
    exact hf.nonfixed hn
  · obtain ⟨z, hz⟩ := hf.terminates x
    exact hz.noBack hn root

theorem Forest.edges (hf : G.Forest R f) (hn : ¬ R x) : Edges f x (f x) :=
  ⟨Ne.symm (hf.nonfixed hn), .inl rfl⟩

theorem Forest.sub (hf : G.Forest R f) (x y : Fin n) (h : Edges f x y) : G.adj x y := by
  obtain ⟨ne, he | he⟩ := h
  · subst y
    exact hf.edge x (fun hr => ne (hf.fixed x hr).symm)
  · subst x
    exact G.symm (hf.edge y (fun hr => ne (hf.fixed y hr)))

theorem Forest.rigid {g : Fin n → Fin n} (hf : G.Forest R f) (hg : G.Forest R g)
    (sub : ∀ x y, Edges f x y → Edges g x y) : f = g := by
  funext x
  obtain ⟨z, hz⟩ := hf.terminates x
  induction hz with
  | @stop t hr => exact (hf.fixed t hr).trans (hg.fixed t hr).symm
  | @step t _ ht _ ih =>
    rcases (sub _ _ (hf.edges ht)).2 with h | h
    · exact h.symm
    · exact (hf.noBack ht (ih.trans h)).elim

theorem Forest.lost {g : Fin n → Fin n} {u : Fin n} (hf : G.Forest R f)
    (hg : G.Forest R g) (ne : f u ≠ g u) (eq : ∀ x, x ≠ u → f x = g x)
    (x y : Fin n) : Edges f x y ∧ ¬ Edges g x y ↔ EdgeEq u (f u) x y := by
  constructor
  · rintro ⟨⟨h, e | e⟩, notg⟩
    · by_cases xu : x = u
      · exact .inl ⟨xu, by rw [← xu, e]⟩
      · exact (notg ⟨h, .inl ((eq x xu).symm.trans e)⟩).elim
    · by_cases yu : y = u
      · exact .inr ⟨by rw [← yu, e], yu⟩
      · exact (notg ⟨h, .inr ((eq y yu).symm.trans e)⟩).elim
  · have hn : ¬ R u := fun hr => ne ((hf.fixed _ hr).trans (hg.fixed _ hr).symm)
    have lost : ¬ Edges g u (f u) := by
      intro h
      rcases h.2 with e | e
      · exact ne e.symm
      · exact hf.noBack hn ((eq _ (hf.nonfixed hn)).trans e)
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hf.edges hn, lost⟩
    · exact ⟨edges_symm (hf.edges hn), fun h => lost (edges_symm h)⟩

theorem Forest.exchange {g : Fin n → Fin n} (hf : G.Forest R f)
    (hg : G.Forest R g) (flip : Flip f g) : Exchange (Edges f) (Edges g) := by
  obtain ⟨u, ne, eq⟩ := flip
  exact ⟨u, f u, g u, ne, hf.lost hg ne eq, hg.lost hf ne.symm (fun x hx => (eq x hx).symm)⟩

theorem WalkTo.trans {E : Fin n → Fin n → Prop} {x y z : Fin n} {a b : Nat}
    (h : WalkTo E y a x) (k : WalkTo E z b y) : WalkTo E z (b+a) x := by
  induction a generalizing x with
  | zero => change x = y at h; subst x; exact k
  | succ a ih =>
    obtain ⟨v, e, w⟩ := h
    exact ⟨v, e, ih w⟩

theorem WalkTo.symm {E : Fin n → Fin n → Prop} {x y : Fin n} {a : Nat}
    (h : WalkTo E y a x) (hs : ∀ {x y}, E x y → E y x) : WalkTo E x a y := by
  induction a generalizing x with
  | zero => exact Eq.symm h
  | succ a ih =>
    obtain ⟨v, e, w⟩ := h
    have one : WalkTo E x 1 v := ⟨x, hs e, rfl⟩
    exact Nat.add_comm 1 a ▸ (ih w).trans one

theorem Forest.reaches {r : Fin n} (hf : G.Forest (· = r) f) (x : Fin n) :
    ∃ d, WalkTo (Edges f) r d x := by
  obtain ⟨z, hz⟩ := hf.terminates x
  induction hz with
  | stop hr => exact ⟨0, hr⟩
  | step hn _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨d+1, _, hf.edges hn, h⟩

theorem Forest.connected {r : Fin n} (hf : G.Forest (· = r) f) :
    Connected (Edges f) := by
  intro x y
  obtain ⟨a, h⟩ := hf.reaches x
  obtain ⟨b, k⟩ := hf.reaches y
  exact ⟨b+a, h.trans (k.symm edges_symm)⟩

private theorem least_witness {P : Nat → Prop} (h : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i, hi⟩ := h
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ P j
    · obtain ⟨j, hj, hp⟩ := h
      exact ih j hj hp
    · exact ⟨i, hi, fun j hj => Nat.le_of_not_gt (fun lt => h ⟨j, lt, hj⟩)⟩

theorem connectedForest (r : Fin n) (h : Connected G.adj) :
    ∃ f, G.Forest (· = r) f := by
  let good (x : Fin n) (d : Nat) := WalkTo G.adj r d x ∧
    ∀ a, WalkTo G.adj r a x → d ≤ a
  have exists_dist : ∀ x, ∃ d, good x d := fun x => least_witness (h x r)
  let dist x := Classical.choose (exists_dist x)
  have hd : ∀ x, good x (dist x) := fun x => Classical.choose_spec (exists_dist x)
  have choices : ∀ x, ∃ y, (x = r → y = x) ∧
      (x ≠ r → G.adj x y ∧ dist y < dist x) := by
    intro x
    by_cases hx : x = r
    · exact ⟨x, fun _ => rfl, fun bad => (bad hx).elim⟩
    · have walk := (hd x).1
      cases eq : dist x with
      | zero =>
        rw [eq] at walk
        exact (hx walk).elim
      | succ d =>
        rw [eq] at walk
        obtain ⟨y, edge, hy⟩ := walk
        exact ⟨y, fun e => (hx e).elim, fun _ => ⟨edge, Nat.lt_succ_of_le ((hd y).2 d hy)⟩⟩
  let f x := Classical.choose (choices x)
  have hf : ∀ x, (x = r → f x = x) ∧ (x ≠ r → G.adj x (f x) ∧ dist (f x) < dist x) :=
    fun x => Classical.choose_spec (choices x)
  refine ⟨f, fun x => (hf x).1, fun x hx => ((hf x).2 hx).1, ?_⟩
  have done : ∀ d, ∀ x, dist x = d → ∃ z, Route (· = r) f x z := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro x hx
      by_cases root : x = r
      · exact ⟨x, .stop root⟩
      · obtain ⟨z, hz⟩ := ih _ (hx ▸ ((hf x).2 root).2) (f x) rfl
        exact ⟨z, .step root hz⟩
  exact fun x => done _ x rfl

theorem minimalForest {r : Fin n} (hf : G.Forest (· = r) f) :
    G.SpanningTree (Edges f) := by
  refine ⟨hf.sub, edges_symm, hf.connected, ?_⟩
  intro D sub symm conn
  let K : Graph n := ⟨D, symm, fun x hx => (sub x x hx).1 rfl⟩
  obtain ⟨g, hg⟩ := connectedForest (G := K) r conn
  have hg' : G.Forest (· = r) g :=
    ⟨hg.fixed, fun x hx => hf.sub _ _ (sub _ _ (hg.edge x hx)), hg.terminates⟩
  have eq := hg'.rigid hf (fun x y e => sub x y (hg.sub _ _ e))
  subst g
  exact hg.sub

theorem represents (r' : Fin n) {T : Fin n → Fin n → Prop}
    (ht : G.SpanningTree T) : ∃ f, G.Forest (· = r') f ∧ Edges f = T := by
  let K : Graph n := ⟨T, ht.symm, fun x hx => G.loopless x (ht.sub x x hx)⟩
  obtain ⟨g, hg⟩ := connectedForest (G := K) r' ht.connected
  have hg' : G.Forest (· = r') g :=
    ⟨hg.fixed, fun x hx => ht.sub _ _ (hg.edge x hx), hg.terminates⟩
  refine ⟨g, hg', ?_⟩
  have rev := ht.minimal _ hg.sub edges_symm hg.connected
  funext x y
  exact propext ⟨hg.sub _ _, rev _ _⟩

theorem fromCodes {r : Fin n} (codes : G.Codes (· = r)) :
    ∃ T U, Hamilton G.SpanningTree Exchange T U := by
  obtain ⟨f, g, h⟩ := codes
  refine ⟨Edges f, Edges g, h.map Edges ?_ ?_ ?_⟩
  · intro u hu v hv e
    exact hu.rigid hv (by rw [e]; exact fun _ _ he => he)
  · exact fun _ hu _ hv => hu.exchange hv
  · intro T
    constructor
    · exact represents r
    · rintro ⟨p, hp, rfl⟩
      exact minimalForest hp

end Graph
end Pivot
