module
public import Pivot.Graph
public import Pivot.Chain
public import Pivot.Snake

/-!
# Promotable paths

If a vertex adjacent to a root can choose a second parent, follow
such an assignment until its first visit to a root.  This produces
a promotable path, even in graphs with cut vertices.  The two end
roots of the path need not be different.
-/
@[expose] public section
namespace Pivot.Graph
variable {n m : Nat} {G : Graph n} {R : Fin n → Prop}

def At (R : Fin n → Prop) (v : Fin m → Fin n) (x : Fin n) : Option (Fin m) → Prop
  | none => R x
  | some i => x = v i

structure Segment (G : Graph n) (R : Fin n → Prop) (m : Nat) where
  v : Fin m → Fin n
  l : Fin m → Fin n
  r : Fin m → Fin n
  inj : ∀ i j, v i = v j → i = j
  fresh : ∀ i, ¬ R (v i)
  edgeL : ∀ i, G.adj (v i) (l i)
  edgeR : ∀ i, G.adj (v i) (r i)
  diff : ∀ i, l i ≠ r i
  atL : ∀ i, At R v (l i) (leftHead i)
  atR : ∀ i, At R v (r i) (rightHead i)

theorem exists_segment {f : Fin n → Fin n} {x y : Fin n}
    (hf : G.Forest R f) (hx : ¬ R x) (hy : R y)
    (e : G.adj x y) (different : f x ≠ y) :
    ∃ m, ∃ P : Segment G R m, ∃ i, P.v i = x := by
  obtain ⟨z, hz⟩ := hf.terminates x
  obtain ⟨m, hm, fresh⟩ := walk_end hz
  have term : R (walk f x m) := hm.symm ▸ hz.terminal
  have pos : 0 < m := by
    cases m with
    | zero => exact (hx term).elim
    | succ => omega
  let v (i : Fin m) := walk f x i.val
  let l (i : Fin m) := if i.val = 0 then y else walk f x (i.val-1)
  let r (i : Fin m) := f (v i)
  have inj : ∀ i j, v i = v j → i = j := by
    intro i j h
    by_cases lt : i.val < j.val
    · exact (walk_distinct term fresh lt (by omega) h).elim
    by_cases gt : j.val < i.val
    · exact (walk_distinct term fresh gt (by omega) h.symm).elim
    exact Fin.ext (by omega)
  have edgeL : ∀ i, G.adj (v i) (l i) := by
    intro i
    unfold l v
    split
    · next eq => rw [eq]; exact e
    · have b := hf.edge _ (fresh (i.val-1) (by omega))
      apply G.symm
      rw [show f (walk f x (i.val-1)) = walk f x i.val from by
        rw [← show (i.val-1)+1 = i.val by omega]; simp [walk]] at b
      exact b
  have diff : ∀ i, l i ≠ r i := by
    intro i
    unfold l r v
    split
    · next eq => rw [eq]; exact different.symm
    · exact walk_distinct term fresh (by omega : i.val-1 < i.val+1) (by omega)
  have atL : ∀ i, At R v (l i) (leftHead i) := by
    intro i
    by_cases eq : i.val = 0
    · simpa [leftHead, l, eq, At] using hy
    · simp [leftHead, l, v, At, eq, show 0 < i.val by omega]
  have atR : ∀ i, At R v (r i) (rightHead i) := by
    intro i
    by_cases lt : i.val+1 < m
    · simp [rightHead, r, v, At, lt, walk]
    · have k : i.val+1 = m := by omega
      simp only [rightHead, dite_eq_right lt, At]
      change R (walk f x (i.val+1))
      rwa [k]
  exact ⟨m, ⟨v, l, r, inj, fun i => fresh _ i.isLt, edgeL,
    fun i => hf.edge _ (fresh i.val i.isLt), diff, atL, atR⟩, ⟨0, pos⟩, rfl⟩


open scoped Classical
noncomputable section

/-- Enlarge the set of roots by deleting the indicated parents. -/
def erase (S : Fin n → Prop) (f : Fin n → Fin n) : Fin n → Fin n :=
  fun x => if S x then x else f x

theorem Forest.erase {f : Fin n → Fin n} (h : G.Forest R f) {S : Fin n → Prop}
    (sub : ∀ x, R x → S x) : G.Forest S (Graph.erase S f) := by
  refine ⟨fun x hx => by simp [Graph.erase, hx], ?_, ?_⟩
  · intro x notS
    simpa [Graph.erase, notS] using h.edge x (fun hr => notS (sub _ hr))
  · intro x
    obtain ⟨z, hz⟩ := h.terminates x
    exact hz.shorten sub (fun _ h => by simp [Graph.erase, h])

/-- The terminal vertex; for an invalid parent map the fallback value is unused. -/
def endpoint (S : Fin n → Prop) (q : Fin n → Fin n) (x : Fin n) : Fin n :=
  if h : ∃ z, Route S q x z then Classical.choose h else x

theorem endpoint_of_route {q : Fin n → Fin n} {x z : Fin n} (h : Route R q x z) :
    endpoint R q x = z := by
  have some : ∃ y, Route R q x y := ⟨z, h⟩
  unfold endpoint
  rw [dite_eq_left some]
  exact (Classical.choose_spec some).unique h

theorem Forest.route {q : Fin n → Fin n} (h : G.Forest R q) (x : Fin n) :
    Route R q x (endpoint R q x) := by
  obtain ⟨z, hz⟩ := h.terminates x
  rw [endpoint_of_route hz]
  exact hz

theorem Forest.endpoint_step {q : Fin n → Fin n} (h : G.Forest R q)
    {x : Fin n} (hx : ¬ R x) : endpoint R q x = endpoint R q (q x) :=
  endpoint_of_route (.step hx (h.route _))

def neighbors (G : Graph n) (x : Fin n) : List Nat :=
  ((List.finRange n).filter (fun y => decide (G.adj x y))).map Fin.val

theorem mem_neighbors {x : Fin n} {k : Nat} :
    k ∈ G.neighbors x ↔ ∃ y, G.adj x y ∧ y.val = k := by
  simp [neighbors, List.mem_finRange]

/-- The default `x` applies only to labels outside the vertex range. -/
def decode (x : Fin n) (k : Nat) : Fin n :=
  if h : k < n then ⟨k, h⟩ else x

@[simp] theorem decode_val (x y : Fin n) : decode x y.val = y := by
  simp [decode, y.isLt]

namespace Segment

variable (P : Segment G R m)

def roots (x : Fin n) : Prop := R x ∨ ∃ i, P.v i = x

theorem old (x : Fin n) (h : R x) : P.roots x := .inl h

theorem new (i : Fin m) : P.roots (P.v i) := .inr ⟨i, rfl⟩

def idx (x : Fin n) : Option (Fin m) :=
  if h : ∃ i, P.v i = x then some (Classical.choose h) else none

@[simp] theorem idx_v (i : Fin m) : P.idx (P.v i) = some i := by
  have h : ∃ j, P.v j = P.v i := ⟨i, rfl⟩
  unfold idx
  rw [dite_eq_left h, P.inj _ i (Classical.choose_spec h)]

theorem idx_some {x : Fin n} {i : Fin m} (h : P.idx x = some i) : P.v i = x := by
  unfold idx at h
  split at h
  · next hx =>
    have e := Option.some.inj h
    rw [← e]
    exact Classical.choose_spec hx
  · contradiction

theorem idx_none {x : Fin n} (h : R x) : P.idx x = none := by
  have no : ¬ ∃ i, P.v i = x := by
    rintro ⟨i, rfl⟩
    exact P.fresh i h
  simp [idx, no]

theorem idx_outside {x : Fin n} (h : ¬ P.roots x) : P.idx x = none := by
  have no : ¬ ∃ i, P.v i = x := fun h' => h (.inr h')
  simp [idx, no]

theorem root_none {x : Fin n} (h : P.roots x) (k : P.idx x = none) : R x := by
  rcases h with h | ⟨i, rfl⟩
  · exact h
  · simp at k

def project (q : Fin n → Fin n) (x : Fin n) := P.idx (endpoint P.roots q x)

theorem project_at (q : Fin n → Fin n) {x : Fin n} {i : Option (Fin m)}
    (h : At R P.v x i) : P.project q x = i := by
  unfold project
  cases i with
  | none =>
    have hx : R x := h
    rw [endpoint_of_route (Route.stop (f := q) (P.old x hx))]
    exact P.idx_none hx
  | some j =>
    have hx : x = P.v j := h
    rw [hx, endpoint_of_route (Route.stop (f := q) (P.new j)), P.idx_v]

/-- Retain actual neighbor labels while contracting the outside trajectories. -/
def chain (q : Fin n → Fin n) : Chain m where
  labels i := G.neighbors (P.v i)
  head i k := P.project q (decode (P.v i) k)
  left i := (P.l i).val
  right i := (P.r i).val
  left_mem i := mem_neighbors.mpr ⟨_, P.edgeL i, rfl⟩
  right_mem i := mem_neighbors.mpr ⟨_, P.edgeR i, rfl⟩
  diff i := fun h => P.diff i (Fin.ext h)
  head_left i := by rw [decode_val]; exact P.project_at q (P.atL i)
  head_right i := by rw [decode_val]; exact P.project_at q (P.atR i)

def read (f : Fin n → Fin n) : Fin m → Nat := fun i => (f (P.v i)).val

def put (q : Fin n → Fin n) (p : Fin m → Nat) : Fin n → Fin n :=
  fun x => match P.idx x with
  | none => q x
  | some i => decode (P.v i) (p i)

@[simp] theorem put_at (q : Fin n → Fin n) (p : Fin m → Nat) (i : Fin m) :
    P.put q p (P.v i) = decode (P.v i) (p i) := by simp [put]

theorem put_else (q : Fin n → Fin n) (p : Fin m → Nat) {x : Fin n}
    (hx : P.idx x = none) : P.put q p x = q x := by simp [put, hx]


variable {q f g : Fin n → Fin n} {p p' : Fin m → Nat}

/-- Contraction of an outside forest cannot lose a valid assignment. -/
theorem read_valid (hf : G.Forest R f) :
    (P.chain (erase P.roots f)).Valid (P.read f) := by
  let u := erase P.roots f
  have hu : G.Forest P.roots u := hf.erase P.old
  have trace : ∀ x z, Route R f x z → ∀ i, P.project u x = some i →
      Escapes ((P.chain u).parent (P.read f)) i := by
    intro x z route
    induction route with
    | @stop t ht =>
      intro i hi
      have eq : P.project u t = none := P.project_at u ht
      rw [eq] at hi
      contradiction
    | @step t _ _ _ ih =>
      intro i hi
      by_cases root : P.roots t
      · unfold project at hi
        rw [endpoint_of_route (.stop root)] at hi
        have at_i := P.idx_some hi
        have head : (P.chain u).parent (P.read f) i = P.project u (f t) := by
          change P.project u (decode _ (f (P.v i)).val) = _
          rw [decode_val, at_i]
        cases next : P.project u (f t) with
        | none => exact .exit (head.trans next)
        | some j => exact .step (head.trans next) (ih j next)
      · apply ih i
        have eq : u t = f t := by simp [u, erase, root]
        unfold project at *
        rwa [hu.endpoint_step root, eq] at hi
  refine ⟨fun i => mem_neighbors.mpr ⟨_, hf.edge _ (P.fresh i), rfl⟩, ?_⟩
  intro i
  obtain ⟨z, hz⟩ := hf.terminates (P.v i)
  exact trace _ _ hz i (P.project_at u (x := P.v i) (i := some i) rfl)

theorem put_read (hf : G.Forest R f) : P.put (erase P.roots f) (P.read f) = f := by
  funext x
  cases h : P.idx x with
  | some i =>
    have eq := P.idx_some h
    rw [← eq, put_at]
    exact decode_val _ _
  | none =>
    rw [put_else _ _ _ h]
    by_cases hx : P.roots x
    · simp [erase, hx, hf.fixed x (P.root_none hx h)]
    · simp [erase, hx]

theorem read_put (hp : (P.chain q).Valid p) : P.read (P.put q p) = p := by
  funext i
  obtain ⟨y, _, hy⟩ := mem_neighbors.mp (hp.1 i)
  simp [read, ← hy]

theorem erase_put (hq : G.Forest P.roots q) (p : Fin m → Nat) :
    erase P.roots (P.put q p) = q := by
  funext x
  by_cases hx : P.roots x
  · simp [erase, hx, hq.fixed x hx]
  · simp [erase, hx, P.put_else q p (P.idx_outside hx)]

/-- Extending the outside forest: a trajectory is finite whenever it
is finite after suppressing its excursions through outside vertices. -/
theorem put_valid (hq : G.Forest P.roots q) (hp : (P.chain q).Valid p) :
    G.Forest R (P.put q p) := by
  let done (x : Fin n) := ∃ z, Route R (P.put q p) x z
  have through : ∀ x, (∀ i, P.project q x = some i → done (P.v i)) → done x := by
    intro x rest
    have endpoint_root := (hq.route x).terminal
    apply (hq.route x).prepend P.old (fun y hy => (P.put_else q p (P.idx_outside hy)).symm)
    cases h : P.idx (endpoint P.roots q x) with
    | none => exact ⟨_, .stop (P.root_none endpoint_root h)⟩
    | some i => exact (P.idx_some h) ▸ rest i h
  have core : ∀ i, done (P.v i) := by
    intro i
    have reach := hp.2 i
    induction reach with
    | @exit i h =>
      have endhere : done (decode (P.v i) (p i)) := by
        apply through
        intro j hj
        change P.project q (decode (P.v i) (p i)) = none at h
        rw [h] at hj
        contradiction
      obtain ⟨z, hz⟩ := endhere
      exact ⟨z, .step (P.fresh i) (by rw [put_at]; exact hz)⟩
    | @step i j h _ ih =>
      have endhere : done (decode (P.v i) (p i)) := by
        apply through
        intro k hk
        have eq : j = k := Option.some.inj (h.symm.trans hk)
        exact eq ▸ ih
      obtain ⟨z, hz⟩ := endhere
      exact ⟨z, .step (P.fresh i) (by rw [put_at]; exact hz)⟩
  refine ⟨?_, ?_, fun x => through x (fun i _ => core i)⟩
  · intro x hx
    exact (P.put_else q p (P.idx_none hx)).trans (hq.fixed _ (P.old _ hx))
  · intro x hx
    cases h : P.idx x with
    | none =>
      rw [put_else _ _ _ h]
      exact hq.edge x (fun he => hx (P.root_none he h))
    | some i =>
      rw [← P.idx_some h, put_at]
      obtain ⟨z, he, hz⟩ := mem_neighbors.mp (hp.1 i)
      rw [← hz, decode_val]
      exact he

theorem put_inj (hp : (P.chain q).Valid p) (hp' : (P.chain q).Valid p')
    (same : P.put q p = P.put q p') : p = p' := by
  exact (P.read_put hp).symm.trans ((congrArg P.read same).trans (P.read_put hp'))

theorem flip_inside (hp : (P.chain q).Valid p) (hp' : (P.chain q).Valid p')
    (flip : Flip p p') : Flip (P.put q p) (P.put q p') := by
  obtain ⟨i, ne, agree⟩ := flip
  refine ⟨P.v i, ?_, ?_⟩
  · intro eq
    exact ne ((congrFun (P.read_put hp) i).symm.trans
      ((congrArg Fin.val eq).trans (congrFun (P.read_put hp') i)))
  · intro x hx
    cases h : P.idx x with
    | none => rw [P.put_else q p h, P.put_else q p' h]
    | some j =>
      have ji : j ≠ i := by
        intro eq
        subst j
        exact hx (P.idx_some h).symm
      rw [← P.idx_some h, put_at, put_at, agree j ji]

theorem flip_outside (hf : G.Forest P.roots f) (hg : G.Forest P.roots g)
    (flip : Flip f g) (p : Fin m → Nat) : Flip (P.put f p) (P.put g p) := by
  obtain ⟨x, ne, agree⟩ := flip
  have h : P.idx x = none :=
    P.idx_outside (fun hx => ne ((hf.fixed _ hx).trans (hg.fixed _ hx).symm))
  refine ⟨x, ?_, ?_⟩
  · rwa [P.put_else f p h, P.put_else g p h]
  · intro y hy
    cases e : P.idx y with
    | none => rw [P.put_else f p e, P.put_else g p e, agree y hy]
    | some i => rw [← P.idx_some e, put_at, put_at]


/-- A fixed outside forest supplies an arbitrary augmentation of the line. -/
theorem fiber (line : H m) (hq : G.Forest P.roots q) :
    Hamilton (fun f => G.Forest R f ∧ erase P.roots f = q) Flip
      (P.put q (P.chain q).left) (P.put q (P.chain q).right) := by
  refine (line (P.chain q)).map (P.put q) (fun _ hp _ hp' => P.put_inj hp hp')
    (fun _ hp _ hp' => P.flip_inside hp hp') ?_
  intro f
  constructor
  · rintro ⟨hf, rfl⟩
    exact ⟨_, P.read_valid hf, P.put_read hf⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨P.put_valid hq hp, P.erase_put hq p⟩

/-- Promote a path whose two boundary choices are actual graph edges.
Even the joins of successive fibers preserve oriented parent flips. -/
theorem promote (line : H m) (outside : G.Codes P.roots) : G.Codes R := by
  obtain ⟨u, v, h⟩ := outside
  let left q := P.put q (P.chain q).left
  let right q := P.put q (P.chain q).right
  refine ⟨left u, h.snake Flip.symm (erase P.roots) left right
    (fun _ hf => hf.erase P.old) (fun _ hq => P.fiber line hq) ?_⟩
  intro f hf g hg flip
  exact ⟨P.flip_outside hf hg flip (P.chain f).left,
    P.flip_outside hf hg flip (P.chain f).right⟩

end Segment
end
end Pivot.Graph
