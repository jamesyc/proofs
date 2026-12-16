module
public import Pivot.Local.Path

/-!
# Strips of complete rows joined by equal-label edges

Only the row order is fixed. A label set of cardinality at least three
allows independent prescriptions at the extreme rows. The one-end lemma
has no cardinality restriction.
-/

@[expose] public section
namespace Pivot

variable {α β : Type} {S : α → Prop} {R : α → α → Prop}
    {u v : α} {i j : β}

def StripAdj (R : α → α → Prop) (x y : α × β) : Prop :=
  (R x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)

/-- Enumerate a subfamily without assuming decidable equality. -/
theorem nodupSelect (X : List β) (P : β → Prop) :
    ∃ ys : List β, ys.Nodup ∧ ∀ z, z ∈ ys ↔ z ∈ X ∧ P z := by
  induction X with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, nd, mem⟩ := ih
    by_cases hx : P x ∧ x ∉ ys
    · refine ⟨x :: ys, List.nodup_cons.mpr ⟨hx.2, nd⟩, fun z => ?_⟩
      simp only [List.mem_cons, mem]
      constructor
      · rintro (rfl | ⟨h, hp⟩)
        · exact ⟨.inl rfl, hx.1⟩
        · exact ⟨.inr h, hp⟩
      · rintro ⟨h | h, hp⟩
        · exact .inl h
        · exact .inr ⟨h, hp⟩
    · refine ⟨ys, nd, fun z => ?_⟩
      constructor
      · intro h
        exact ⟨List.mem_cons_of_mem _ ((mem z).mp h).1, ((mem z).mp h).2⟩
      · rintro ⟨h, hp⟩
        rcases List.mem_cons.mp h with h | h
        · subst z
          exact Classical.byContradiction (fun hn => hx ⟨hp, hn⟩)
        · exact (mem z).mpr ⟨h, hp⟩

theorem steps_ne_of_nodup {xs : List β} (nd : xs.Nodup) :
    Steps (fun x y => x ≠ y) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨nm, nn⟩ := List.nodup_cons.mp nd
    cases xs with
    | nil => trivial
    | cons y ys =>
      exact ⟨fun h => nm (List.mem_cons.mpr (.inl h)), ih nn⟩

/-- A complete graph admits any two distinct specified ends. -/
theorem clique (X : List β) (hi : i ∈ X) (hj : j ∈ X) (diff : i ≠ j) :
    Hamilton (fun x => x ∈ X) (fun x y => x ≠ y) i j := by
  obtain ⟨ys, nd, mem⟩ := nodupSelect X (fun x => x ≠ i ∧ x ≠ j)
  have nd' : (i :: ys ++ [j]).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, List.nodup_append.mpr ⟨nd, by simp, ?_⟩⟩
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact ((mem i).mp hm).2.1 rfl
      · exact diff (by simpa using hm)
    · intro x hx y hy
      have e : y = j := by simpa using hy
      subst y
      exact ((mem x).mp hx).2.2
  refine ⟨_, nd', ?_, steps_ne_of_nodup nd', rfl, List.getLast?_eq_some_iff.mpr ⟨i :: ys, rfl⟩⟩
  intro x
  simp only [List.cons_append, List.mem_cons, List.mem_append, mem]
  by_cases e : x = i
  · simp [e, hi]
  by_cases f : x = j
  · simp [f, hj]
  simp [e, f]

private theorem stripRow (R : α → α → Prop) (x : α) (X : List β)
    (hi : i ∈ X) (hj : j ∈ X) (diff : i ≠ j ∨ ∀ k ∈ X, k = i) :
    Hamilton (fun z : α × β => z.1 = x ∧ z.2 ∈ X) (StripAdj R) (x,i) (x,j) := by
  have base : Hamilton (fun y => y ∈ X) (fun y z => y ≠ z) i j := by
    rcases diff with diff | hall
    · exact clique X hi hj diff
    · have e := hall j hj
      subst j
      apply (Hamilton.singleton i _).congr
      intro y
      exact ⟨fun eq => eq.symm ▸ hi, hall y⟩
  apply base.map (fun z => (x,z))
  · intro a _ b _ he
    exact congrArg Prod.snd he
  · intro a _ b _ ne
    exact .inr ⟨rfl, ne⟩
  · rintro ⟨a,b⟩
    exact ⟨fun h => ⟨b, h.2, Prod.ext h.1.symm rfl⟩,
      by rintro ⟨y, hy, he⟩; cases he; exact ⟨rfl, hy⟩⟩

private theorem stripJoin {x y : α} {ys : List α} (nm : x ∉ ys) (link : R x y)
    (X : List β) {k : β}
    (h : Hamilton (fun z : α × β => z.1 = x ∧ z.2 ∈ X) (StripAdj R) (x,i) (x,k))
    (g : Hamilton (fun z : α × β => z.1 ∈ ys ∧ z.2 ∈ X) (StripAdj R) (y,k) (v,j)) :
    Hamilton (fun z : α × β => z.1 ∈ x :: ys ∧ z.2 ∈ X) (StripAdj R) (x,i) (v,j) := by
  have dj : ∀ z : α × β, z.1 = x ∧ z.2 ∈ X → z.1 ∈ ys ∧ z.2 ∈ X → False :=
    fun z hz hz' => nm (hz.1 ▸ hz'.1)
  apply (h.join g dj (.inl ⟨link, rfl⟩)).congr
  intro z
  simp only [List.mem_cons, or_and_right]

private theorem stripFromAux (R : α → α → Prop) (X : List β) (hi : i ∈ X)
    (xs : List α) (nd : xs.Nodup) (chain : Steps R xs)
    (hd : xs.head? = some u) (hl : xs.getLast? = some v) :
    ∃ j, j ∈ X ∧ Hamilton (fun z : α × β => z.1 ∈ xs ∧ z.2 ∈ X)
      (StripAdj R) (u,i) (v,j) := by
  induction xs generalizing i u with
  | nil => simp at hd
  | cons x xs ih =>
    have eq : x = u := by simpa using hd
    subst u
    obtain ⟨k, hk, permit⟩ : ∃ k, k ∈ X ∧ (i ≠ k ∨ ∀ z ∈ X, z = i) := by
      by_cases eq : ∀ z ∈ X, z = i
      · exact ⟨i, hi, .inr eq⟩
      · exact Classical.byContradiction (fun bad => eq (fun z hz =>
          Classical.byContradiction (fun ne => bad ⟨z, hz, .inl (Ne.symm ne)⟩)))
    have hx := stripRow R x X hi hk permit
    cases xs with
    | nil =>
      have e : x = v := by simpa using hl
      subst v
      exact ⟨k, hk, hx.congr (by simp)⟩
    | cons y ys =>
      obtain ⟨nm, nn⟩ := List.nodup_cons.mp nd
      obtain ⟨j, hj, g⟩ := ih hk nn chain.2 (u := y) rfl (by simpa using hl)
      exact ⟨j, hj, stripJoin nm chain.1 X hx g⟩

theorem Hamilton.strip_from (h : Hamilton S R u v) (X : List β) (hin : i ∈ X) :
    ∃ j, j ∈ X ∧ Hamilton (fun z : α × β => S z.1 ∧ z.2 ∈ X)
      (StripAdj R) (u,i) (v,j) := by
  obtain ⟨xs, nd, em, s, hd, hl⟩ := h
  obtain ⟨j, hj, path⟩ := stripFromAux R X hin xs nd s hd hl
  exact ⟨j, hj, path.congr (fun z => by simp only [em])⟩

theorem thirdLabel {X : List β}
    (many : ∃ p q r, p ∈ X ∧ q ∈ X ∧ r ∈ X ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r)
    (i j : β) : ∃ k, k ∈ X ∧ i ≠ k ∧ k ≠ j := by
  obtain ⟨p, q, r, hp, hq, hr, pq, pr, qr⟩ := many
  by_cases pi : i = p
  · subst i
    by_cases qj : q = j
    · subst j
      exact ⟨r, hr, pr, Ne.symm qr⟩
    · exact ⟨q, hq, pq, qj⟩
  by_cases pj : p = j
  · subst j
    by_cases iq : i = q
    · subst i
      exact ⟨r, hr, qr, Ne.symm pr⟩
    · exact ⟨q, hq, iq, Ne.symm pq⟩
  exact ⟨p, hp, pi, pj⟩

private theorem stripAux (R : α → α → Prop) (X : List β) (hin : i ∈ X) (hout : j ∈ X)
    (many : ∃ p q r, p ∈ X ∧ q ∈ X ∧ r ∈ X ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r)
    (xs : List α) (nd : xs.Nodup) (chain : Steps R xs)
    (hd : xs.head? = some u) (hl : xs.getLast? = some v) (ok : u = v → i ≠ j) :
    Hamilton (fun z : α × β => z.1 ∈ xs ∧ z.2 ∈ X) (StripAdj R) (u,i) (v,j) := by
  induction xs generalizing i u with
  | nil => simp at hd
  | cons x xs ih =>
    have e : x = u := by simpa using hd
    subst u
    cases xs with
    | nil =>
      have e : x = v := by simpa using hl
      subst v
      exact (stripRow R x X hin hout (.inl (ok rfl))).congr (by simp)
    | cons y ys =>
      obtain ⟨k, hk, hik, hkj⟩ := thirdLabel many i j
      have hx := stripRow R x X hin hk (.inl hik)
      obtain ⟨nm, nn⟩ := List.nodup_cons.mp nd
      have g := ih hk nn chain.2 (u := y) rfl (by simpa using hl) (fun _ => hkj)
      exact stripJoin nm chain.1 X hx g

theorem Hamilton.strip (h : Hamilton S R u v) (X : List β) (hin : i ∈ X) (hout : j ∈ X)
    (many : ∃ p q r, p ∈ X ∧ q ∈ X ∧ r ∈ X ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r)
    (hne : u ≠ v) : Hamilton (fun z : α × β => S z.1 ∧ z.2 ∈ X)
      (StripAdj R) (u,i) (v,j) := by
  obtain ⟨xs, nd, em, s, hd, hl⟩ := h
  exact (stripAux R X hin hout many xs nd s hd hl (fun e => (hne e).elim)).congr
    (fun z => by simp only [em])

end Pivot
