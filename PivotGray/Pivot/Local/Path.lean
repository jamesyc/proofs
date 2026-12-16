module
public import Pivot.Basic

/-!
# Cutting and splicing Hamilton paths

A marked path is represented by the two oriented pieces at its mark.
In particular, a detour need not be consecutive in the order in which
the original pieces were constructed.
-/

@[expose] public section
namespace Pivot

variable {α : Type} {S T U : α → Prop} {R : α → α → Prop}
    {a b c d p q : α}

/-- Concatenation of two chains with an explicit crossing edge. -/
theorem Steps.join {xs ys : List α} (hx : Steps R xs) (hy : Steps R ys)
    (last : xs.getLast? = some b) (first : ys.head? = some c)
    (seam : R b c) : Steps R (xs ++ ys) := by
  induction xs with
  | nil => simp at last
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp at first
      | cons y ys =>
        simp at last first
        subst x; subst y
        exact ⟨seam, hy⟩
    | cons y ys =>
      exact ⟨hx.1, ih hx.2 (by simpa using last)⟩

private theorem nodupJoin {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (disj : ∀ x, x ∈ xs → x ∈ ys → False) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hx
    apply List.nodup_cons.mpr
    refine ⟨fun h => ?_, ih hn (fun z hz => disj z (by simp [hz]))⟩
    rcases List.mem_append.mp h with h | h
    · exact hx h
    · exact disj x (by simp) h

private theorem lastJoin (xs ys : List α) (ht : ys.getLast? = some d) :
    (xs ++ ys).getLast? = some d := by
  cases ys with
  | nil => simp at ht
  | cons y ys =>
    induction xs with
    | nil => exact ht
    | cons x xs ih =>
      cases xs with
      | nil => simpa using ht
      | cons z zs => simpa using ih

/-- Cover two disjoint sets once, crossing the given seam. -/
theorem Hamilton.join (h : Hamilton S R a b) (k : Hamilton T R c d)
    (disjoint : ∀ x, S x → T x → False) (seam : R b c) :
    Hamilton (fun x => S x ∨ T x) R a d := by
  obtain ⟨xs, nx, ex, sx, fx, lx⟩ := h
  obtain ⟨ys, ny, ey, sy, fy, ly⟩ := k
  refine ⟨xs ++ ys, nodupJoin nx ny (fun x h1 h2 =>
    disjoint x ((ex x).mp h1) ((ey x).mp h2)), ?_, sx.join sy lx fy seam,
    ?_, lastJoin xs ys ly⟩
  · intro x
    rw [List.mem_append, ex, ey]
  · cases xs with
    | nil => simp at fx
    | cons x xs => exact fx

/-- A path admitting the distinguished oriented transition p → q. -/
def Marked (S : α → Prop) (R : α → α → Prop) (a b p q : α) : Prop :=
  ∃ L U : α → Prop,
    Hamilton L R a p ∧ Hamilton U R q b ∧
    (∀ x, L x → U x → False) ∧ (∀ x, L x ∨ U x ↔ S x) ∧ R p q

/-- Forget a marked transition. -/
theorem Marked.path (h : Marked S R a b p q) : Hamilton S R a b := by
  obtain ⟨_, _, l, r, d, e, edge⟩ := h
  exact (l.join r d edge).congr e

/-- Cut the mark and insert a path on disjoint vertices. -/
theorem Marked.splice (h : Marked S R a b p q) (k : Hamilton T R c d)
    (disjoint : ∀ x, S x → T x → False) (enter : R p c) (leave : R d q) :
    Hamilton (fun x => S x ∨ T x) R a b := by
  obtain ⟨L, U, l, r, ds, e, _⟩ := h
  have h1 := l.join k (fun x hl => disjoint x ((e x).mp (.inl hl))) enter
  have h2 := h1.join r (by
    intro x hlt hu
    rcases hlt with hl | ht
    · exact ds x hl hu
    · exact disjoint x ((e x).mp (.inr hu)) ht) leave
  apply h2.congr
  intro x
  change (L x ∨ T x) ∨ U x ↔ S x ∨ T x
  rw [← e, or_assoc, or_assoc, @or_comm (T x) (U x)]

/-- Nested insertion: preserve a marked transition inside a detour. -/
theorem Marked.spliceMarked {i j : α} (h : Marked S R a b p q)
    (k : Marked T R c d i j) (disjoint : ∀ x, S x → T x → False)
    (enter : R p c) (leave : R d q) :
    Marked (fun x => S x ∨ T x) R a b i j := by
  obtain ⟨L, U, l, r, ds, e, _⟩ := h
  obtain ⟨M, N, m, n, dt, f, edge⟩ := k
  have d₁ : ∀ x, L x → M x → False :=
    fun x hl hm => disjoint x ((e x).mp (.inl hl)) ((f x).mp (.inl hm))
  have d₂ : ∀ x, N x → U x → False :=
    fun x hn hu => disjoint x ((e x).mp (.inr hu)) ((f x).mp (.inr hn))
  refine ⟨_, _, l.join m d₁ enter, n.join r d₂ leave, ?_, ?_, edge⟩
  · intro x h1 h2
    rcases h1 with hl | hm <;> rcases h2 with hn | hu
    · exact disjoint x ((e x).mp (.inl hl)) ((f x).mp (.inr hn))
    · exact ds x hl hu
    · exact dt x hm hn
    · exact disjoint x ((e x).mp (.inr hu)) ((f x).mp (.inl hm))
  · intro x
    change (L x ∨ M x) ∨ (N x ∨ U x) ↔ S x ∨ T x
    rw [← e, ← f]
    simp only [or_left_comm, or_comm]

/-- The mark can be chosen to be the edge joining the two pieces. -/
theorem Hamilton.markJoin (h : Hamilton S R a b) (k : Hamilton T R c d)
    (disjoint : ∀ x, S x → T x → False) (seam : R b c) :
    Marked (fun x => S x ∨ T x) R a d b c :=
  ⟨S, T, h, k, disjoint, fun _ => Iff.rfl, seam⟩

theorem Steps.monoOn {xs : List α} {Q : α → α → Prop} (h : Steps R xs)
    (f : ∀ x, x ∈ xs → ∀ y, y ∈ xs → R x y → Q x y) : Steps Q xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      exact ⟨f x (by simp) y (by simp) h.1,
        ih h.2 (fun i hi j hj => f i (List.mem_cons_of_mem _ hi)
          j (List.mem_cons_of_mem _ hj))⟩

/-- Use the same path on an extension of its edge relation. -/
theorem Hamilton.monoEdges {Q : α → α → Prop} (h : Hamilton S R a b)
    (f : ∀ x, S x → ∀ y, S y → R x y → Q x y) : Hamilton S Q a b := by
  obtain ⟨xs, nd, em, hs, h1, h2⟩ := h
  exact ⟨xs, nd, em, hs.monoOn (fun x hx y hy =>
    f x ((em x).mp hx) y ((em y).mp hy)), h1, h2⟩

end Pivot
