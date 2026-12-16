module
public import Pivot.Local.Ladder

/-!
# Optional labels in a two-rail strip

The base graph has a Hamilton path from `u` to `v`. Two labels `a,b` are
always present, and each other available label can be transported, while
keeping that label fixed, to the last row `v`. The enlarged graph can be
listed from `(u,a)` to `(u,b)`. No order condition is imposed on the rows
visited by an optional-label path.
-/

@[expose] public section
namespace Pivot
variable {α β : Type} {S T : α → Prop} {R : α → α → Prop}
  {u v w : α} {i j : β}

theorem StripAdj.symmOf (sym : ∀ {x y}, R x y → R y x)
    {x y : α × β} (h : StripAdj R x y) : StripAdj R y x := by
  rcases h with ⟨h, e⟩ | ⟨h, e⟩
  · exact .inl ⟨sym h, e.symm⟩
  · exact .inr ⟨h.symm, Ne.symm e⟩

theorem Hamilton.ends (h : Hamilton S R u v) : S u ∧ S v := by
  obtain ⟨xs, _, mem, _, hd, hl⟩ := h
  obtain ⟨ys, es⟩ := List.head?_eq_some_iff.mp hd
  obtain ⟨zs, ez⟩ := List.getLast?_eq_some_iff.mp hl
  exact ⟨(mem _).mp (by rw [es]; simp), (mem _).mp (by rw [ez]; simp)⟩

/-- Retain the part from a prescribed vertex to the old last vertex. -/
theorem Hamilton.tailFrom (h : Hamilton S R u v) (hw : S w) :
    ∃ T : α → Prop, (∀ x, T x → S x) ∧ Hamilton T R w v := by
  obtain ⟨xs, nd, em, hs, _, hl⟩ := h
  obtain ⟨ys, zs, ex⟩ := List.mem_iff_append.mp ((em w).mpr hw)
  subst xs
  refine ⟨fun x => x ∈ w :: zs, fun x hx => (em x).mp (List.mem_append_right ys hx),
    w :: zs, (List.nodup_append.mp nd).2.1, fun _ => Iff.rfl, hs.split.2, rfl, ?_⟩
  rw [List.getLast?_append, List.getLast?_cons] at hl
  simpa [List.getLast?_cons] using hl

/-- Erase loops from a finite walk. -/
theorem simpleOfWalk {xs : List α} (hs : Steps R xs) (hd : xs.head? = some u)
    (hl : xs.getLast? = some v) (sub : ∀ x ∈ xs, S x) :
    ∃ W : α → Prop, (∀ x, W x → S x) ∧ Hamilton W R u v := by
  induction xs generalizing u with
  | nil => simp at hd
  | cons x xs ih =>
    have e : x = u := by simpa using hd
    subst u
    have hx := sub x (by simp)
    cases xs with
    | nil =>
      have e : x = v := by simpa using hl
      subst v
      exact ⟨fun z => z = x, fun _ h => h.symm ▸ hx, Hamilton.singleton x R⟩
    | cons y ys =>
      obtain ⟨W, sw, p⟩ := ih hs.2 (u := y) rfl (by simpa using hl)
        (fun z hz => sub z (List.mem_cons_of_mem _ hz))
      by_cases seen : W x
      · obtain ⟨T, st, q⟩ := p.tailFrom seen
        exact ⟨T, fun z hz => sw z (st z hz), q⟩
      · have q := (Hamilton.singleton x R).join p
          (fun _ e hw => seen (e ▸ hw)) hs.1
        exact ⟨_, fun z h => h.elim (fun e => e.symm ▸ hx) (sw z), q⟩

/-- Arbitrary terminal label within a single nonempty clique. -/
theorem cliqueFrom (X : List β) (hi : i ∈ X) :
    ∃ j, j ∈ X ∧ Hamilton (fun k => k ∈ X) (fun x y => x ≠ y) i j := by
  by_cases all : ∀ j ∈ X, j = i
  · exact ⟨i, hi, (Hamilton.singleton i _).congr
      (fun x => ⟨fun e => e.symm ▸ hi, all x⟩)⟩
  exact Classical.byContradiction (fun bad => all (fun j hj =>
    Classical.byContradiction (fun ne => bad ⟨j, hj, clique X hi hj (Ne.symm ne)⟩)))

theorem Hamilton.atPosition (h : Hamilton T (fun x y => x ≠ y) u v)
    (x : β) (Q : β → β → Prop) :
    Hamilton (fun z : β × α => z.1 = x ∧ T z.2) (StripAdj Q) (x,u) (x,v) := by
  apply h.map (fun k => (x,k))
  · intro a _ b _ he; exact congrArg Prod.snd he
  · intro a _ b _ ne; exact .inr ⟨rfl, ne⟩
  · rintro ⟨a,b⟩
    exact ⟨fun h => ⟨b, h.2, Prod.ext h.1.symm rfl⟩,
      by rintro ⟨y, hy, he⟩; cases he; exact ⟨rfl, hy⟩⟩

private theorem flexibleSnakeAux (X : α → List β) (xs : List α)
    (nd : xs.Nodup) (s : Steps R xs)
    (hd : xs.head? = some u) (hl : xs.getLast? = some v)
    (ne : i ≠ j) (both : ∀ x ∈ xs, i ∈ X x ∧ j ∈ X x) :
    ∃ k, (k = i ∨ k = j) ∧ Hamilton (fun z : α × β => z.1 ∈ xs ∧ z.2 ∈ X z.1)
      (StripAdj R) (u,i) (v,k) := by
  induction xs generalizing u i j with
  | nil => simp at hd
  | cons x xs ih =>
    have e : x = u := by simpa using hd
    subst u
    obtain ⟨hi, hj⟩ := both x (by simp)
    have p := (clique _ hi hj ne).atPosition x R
    cases xs with
    | nil =>
      have ev : x = v := by simpa using hl
      subst v
      refine ⟨j, .inr rfl, p.congr ?_⟩
      intro z
      simp only [List.mem_singleton]
      exact and_congr_right (fun e => by rw [e])
    | cons y ys =>
      obtain ⟨nm, nn⟩ := List.nodup_cons.mp nd
      obtain ⟨k, hkj, q⟩ := ih nn s.2 (u := y) rfl (by simpa using hl)
        (Ne.symm ne) (fun w hw => (both w (List.mem_cons_of_mem _ hw)).symm)
      have path := p.join q (fun _ h1 h2 => nm (h1.1 ▸ h2.1)) (.inl ⟨s.1, rfl⟩)
      refine ⟨k, hkj.symm, path.congr ?_⟩
      rintro ⟨w,b⟩
      simp only [List.mem_cons, or_and_right]
      exact or_congr (and_congr_right (fun e => by rw [e])) Iff.rfl

/-- Sweep a strip with arbitrary extra labels. All rows retain the two rails. -/
theorem Hamilton.flexibleSnake (h : Hamilton S R u v) (X : α → List β)
    (ne : i ≠ j) (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x) :
    ∃ k, (k = i ∨ k = j) ∧ Hamilton (fun z : α × β => S z.1 ∧ z.2 ∈ X z.1)
      (StripAdj R) (u,i) (v,k) := by
  obtain ⟨xs, nd, mem, s, hd, hl⟩ := h
  obtain ⟨k, ek, p⟩ := flexibleSnakeAux X xs nd s hd hl ne
    (fun x hx => both x ((mem _).mp hx))
  exact ⟨k, ek, p.congr (fun z => by simp only [mem])⟩

/-- The case where the first and last rows carry a common option.
The interior rows of its path need not occur consecutively or monotonically
in the outer path. -/
private theorem activeEnds (X : α → List β) {ys : List α} {x y : α}
    (nm : x ∉ y :: ys) (link : R x y) (sym : ∀ {x y}, R x y → R y x)
    (tail : Hamilton (fun w => w ∈ y :: ys) R y v)
    (ne : i ≠ j) (both : ∀ w ∈ x :: y :: ys, i ∈ X w ∧ j ∈ X w)
    {k : β} (_hk : k ∈ X x) (ki : k ≠ i) (kj : k ≠ j)
    {W : α → Prop} (sub : ∀ w, W w → w ∈ x :: y :: ys ∧ k ∈ X w)
    (opt : Hamilton W R x v) :
    Hamilton (fun z : α × β => z.1 ∈ x :: y :: ys ∧ z.2 ∈ X z.1)
      (StripAdj R) (x,i) (x,j) := by
  classical
  let F (w : α) := (X w).filter (fun l => decide (¬(W w ∧ l = k)))
  have em : ∀ w l, l ∈ F w ↔ l ∈ X w ∧ ¬(W w ∧ l = k) :=
    fun _ _ => by simp only [F, List.mem_filter, decide_eq_true_eq]
  have rails : ∀ w ∈ y :: ys, j ∈ F w ∧ i ∈ F w := by
    intro w hw
    obtain ⟨hi, hj⟩ := both w (List.mem_cons_of_mem _ hw)
    exact ⟨(em _ _).mpr ⟨hj, fun h => kj h.2.symm⟩,
      (em _ _).mpr ⟨hi, fun h => ki h.2.symm⟩⟩
  obtain ⟨z, hz, q⟩ := tail.flexibleSnake F (Ne.symm ne) rails
  have zj : z ≠ k := by
    rcases hz with rfl | rfl
    · exact Ne.symm kj
    · exact Ne.symm ki
  have rem := (Hamilton.singleton (x,j) (StripAdj R)).join q
    (fun w e hw => nm (by simpa [e] using hw.1)) (.inl ⟨link, rfl⟩)
  obtain ⟨D, _, memD⟩ := nodupSelect (X x) (fun l => l ≠ j ∧ l ≠ k)
  have hdi : i ∈ D := (memD i).mpr ⟨(both x (by simp)).1, ne, Ne.symm ki⟩
  obtain ⟨e, he, start⟩ := cliqueFrom D hdi
  have st := start.atPosition x R
  have mid := opt.rail k
  have p := st.join mid
    (fun w hw hw' => ((memD _).mp hw.2).2.2 hw'.2)
    (.inr ⟨rfl, ((memD _).mp he).2.2⟩)
  have dis : ∀ w : α × β, (w.1 = x ∧ w.2 ∈ D) ∨ (W w.1 ∧ w.2 = k) →
      w = (x,j) ∨ w.1 ∈ y :: ys ∧ w.2 ∈ F w.1 → False := by
    intro w hw hw'
    rcases hw with h | h <;> rcases hw' with e | t
    · subst w
      exact ((memD _).mp h.2).2.1 rfl
    · exact nm (h.1 ▸ t.1)
    · subst w; exact kj h.2.symm
    · exact ((em _ _).mp t.2).2 h
  apply (p.join (rem.rev (StripAdj.symmOf sym)) dis (.inr ⟨rfl, Ne.symm zj⟩)).congr
  rintro ⟨w,l⟩
  simp only [Prod.mk.injEq, List.mem_cons, memD, em]
  have wx := opt.ends.1
  have wi := both x (by simp)
  have ww := sub w
  simp only [List.mem_cons] at nm ww
  grind

private theorem optionalAux (X : α → List β) (xs : List α) (nd : xs.Nodup)
    (s : Steps R xs) (hd : xs.head? = some u) (hl : xs.getLast? = some v)
    (sym : ∀ {x y}, R x y → R y x) (ne : i ≠ j)
    (both : ∀ x ∈ xs, i ∈ X x ∧ j ∈ X x)
    (reach : ∀ x ∈ xs, ∀ k ∈ X x, k ≠ i → k ≠ j →
      ∃ W : α → Prop, (∀ y, W y → y ∈ xs ∧ k ∈ X y) ∧ Hamilton W R x v) :
    Hamilton (fun z : α × β => z.1 ∈ xs ∧ z.2 ∈ X z.1) (StripAdj R) (u,i) (u,j) := by
  induction xs generalizing u with
  | nil => simp at hd
  | cons x xs ih =>
    have e : x = u := by simpa using hd
    subst u
    obtain ⟨hi,hj⟩ := both x (by simp)
    cases xs with
    | nil =>
      apply ((clique _ hi hj ne).atPosition x R).congr
      intro z
      simp only [List.mem_singleton]
      exact and_congr_right (fun e => by rw [e])
    | cons y ys =>
      obtain ⟨nm,nn⟩ := List.nodup_cons.mp nd
      have last : (y :: ys).getLast? = some v := by simpa using hl
      by_cases extra : ∃ k ∈ X x, k ≠ i ∧ k ≠ j
      · obtain ⟨k,hk,ki,kj⟩ := extra
        obtain ⟨W,sub,opt⟩ := reach x (by simp) k hk ki kj
        have t : Hamilton (fun w => w ∈ y :: ys) R y v :=
          ⟨_, nn, fun _ => Iff.rfl, s.2, rfl, last⟩
        exact activeEnds X nm s.1 sym t ne both hk ki kj sub opt
      have p := ih nn s.2 (u := y) rfl last
        (fun w hw => both w (List.mem_cons_of_mem _ hw)) (by
          intro w hw k hk ki kj
          obtain ⟨W,sub,opt⟩ := reach w (List.mem_cons_of_mem _ hw) k hk ki kj
          refine ⟨W, ?_, opt⟩
          intro z hz
          obtain ⟨hm, hmem⟩ := sub z hz
          refine ⟨(List.mem_cons.mp hm).resolve_left ?_, hmem⟩
          intro eq; subst z; exact extra ⟨k,hmem,ki,kj⟩)
      have q := (Hamilton.singleton (x,i) (StripAdj R)).join p
        (fun w e hw => nm (by simpa [e] using hw.1)) (.inl ⟨s.1,rfl⟩)
      have z := q.join (Hamilton.singleton (x,j) (StripAdj R)) (by
        intro w hw eq; subst w
        rcases hw with h | h
        · exact ne (congrArg Prod.snd h.symm)
        · exact nm h.1) (.inl ⟨sym s.1,rfl⟩)
      apply z.congr
      rintro ⟨w,k⟩
      simp only [Prod.mk.injEq, List.mem_cons]
      by_cases e : w = x
      · subst w; simp only [List.mem_cons] at nm; grind
      · simp [e]

/-- Anchor all option transports at the last row of a base path. -/
theorem Hamilton.optionalRails (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (X : α → List β) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (reach : ∀ x, S x → ∀ k ∈ X x, k ≠ i → k ≠ j →
      ∃ W : α → Prop, (∀ y, W y → S y ∧ k ∈ X y) ∧ Hamilton W R x v) :
    Hamilton (fun z : α × β => S z.1 ∧ z.2 ∈ X z.1)
      (StripAdj R) (u,i) (u,j) := by
  obtain ⟨xs,nd,em,hs,hd,hl⟩ := h
  have p := optionalAux X xs nd hs hd hl sym ne
    (fun x hx => both x ((em _).mp hx)) (by
      intro x hx k hk ki kj
      obtain ⟨W, sub, opt⟩ := reach x ((em _).mp hx) k hk ki kj
      exact ⟨W, fun y hy => ⟨(em _).mpr (sub y hy).1, (sub y hy).2⟩, opt⟩)
  exact p.congr (fun z => by simp only [em])

/-- It is enough to supply a walk, possibly with repeated intermediate rows. -/
theorem Hamilton.optionalRailsWalk (h : Hamilton S R u v)
    (sym : ∀ {x y}, R x y → R y x) (X : α → List β) (ne : i ≠ j)
    (both : ∀ x, S x → i ∈ X x ∧ j ∈ X x)
    (reach : ∀ x, S x → ∀ k ∈ X x, k ≠ i → k ≠ j →
      ∃ ys, Steps R ys ∧ ys.head? = some x ∧ ys.getLast? = some v ∧
        ∀ y ∈ ys, S y ∧ k ∈ X y) :
    Hamilton (fun z : α × β => S z.1 ∧ z.2 ∈ X z.1)
      (StripAdj R) (u,i) (u,j) := by
  apply h.optionalRails sym X ne both
  intro x hx k hk ki kj
  obtain ⟨ys, hs, hd, hl, sub⟩ := reach x hx k hk ki kj
  exact simpleOfWalk hs hd hl sub

end Pivot
